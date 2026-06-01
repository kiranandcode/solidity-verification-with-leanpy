"""Level 2 property generation: translation-validated EVM game proofs.

Generates Lean proof obligations that:
1. Validate the IR→SolStmt translation via native_decide
2. Prove game-theoretic properties via native_decide on concrete values

The full proof chain:
  IRFunc (serialized) → compileIR validates → SolStmt → deriveReturnGame → game predicate
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from eth_verif.lean_bridge import Obligation, Property
from eth_verif.storage_layout import StorageLayout

if TYPE_CHECKING:
    from eth_verif.annotations import (
        ActionAnnotation,
        CheckAnnotation,
        GameAnnotations,
        PlayerAnnotation,
    )


def _action_to_bool(action_name: str, strategy_map: dict[str, bool]) -> str:
    """Convert action name to Lean Bool for the game model.

    In the contract: false=cooperate, true=defect.
    In EVMGame: true/false map directly to storage booleans.
    """
    val = strategy_map.get(action_name)
    if val is None:
        raise ValueError(f"Unknown action: {action_name}")
    return "true" if val else "false"


def generate_translation_validation(
    ir_func_lean: str,
    stmt_lean: str,
    contract_name: str,
) -> Property:
    """Generate a translation validation proof obligation.

    Proves: compileIR <ir_func> = some <stmt>
    """
    # Inline both terms in the goal — no let bindings (native_decide needs Decidable)
    goal = (
        f"(CompileIR.compileIR ({ir_func_lean}) == "
        f"some ({stmt_lean})) = true"
    )
    ob = Obligation(
        name=f"{contract_name}_translation_valid",
        goal=goal,
        tactic="native_decide",
    )
    return Property(
        id="translation_validation",
        description="Translation validation: compileIR matches emitted SolStmt",
        obligations=[ob],
    )


def generate_game_property(
    check: CheckAnnotation,
    stmt_lean: str,
    slot1: int,
    slot2: int,
    param_name: str,
    player_addrs: dict[str, int],  # player_name -> concrete address
    contract_addr: int,
    init_state_lean: str,
    strategy_map: dict[str, bool],
    players: list[str],
    fuel: int = 1000,
) -> Property:
    """Generate a game-theoretic property using deriveReturnGame.

    Uses concrete values and native_decide for the initial implementation.
    """
    p1_addr = player_addrs[players[0]]
    p2_addr = player_addrs[players[1]]

    game_term = (
        f"(EVMGame.deriveReturnGame ({stmt_lean}) "
        f"(BitVec.ofNat 256 {slot1}) (BitVec.ofNat 256 {slot2}) "
        f'"{param_name}" '
        f"(BitVec.ofNat 160 {p1_addr}) (BitVec.ofNat 160 {p2_addr}) "
        f"(BitVec.ofNat 160 {contract_addr}) "
        f"({init_state_lean}) "
        f"{fuel})"
    )

    prop_name = check.property_name
    args = check.args

    if prop_name == "strict_dominance":
        action_name, player_name = args[0], args[1]
        action_bool = _action_to_bool(action_name, strategy_map)
        if player_name == players[0]:
            pred = f"EVMGame.strictDomP1Bool {game_term} {action_bool}"
        else:
            pred = f"EVMGame.strictDomP2Bool {game_term} {action_bool}"
        desc = f"Strict dominance of {action_name} for {player_name}"

    elif prop_name == "nash":
        a1_bool = _action_to_bool(args[0], strategy_map)
        a2_bool = _action_to_bool(args[1], strategy_map)
        pred = f"EVMGame.isNashAtBool {game_term} {a1_bool} {a2_bool}"
        desc = f"Nash equilibrium at ({args[0]}, {args[1]})"

    elif prop_name == "pareto":
        a1_bool = _action_to_bool(args[0], strategy_map)
        a2_bool = _action_to_bool(args[1], strategy_map)
        pred = f"EVMGame.paretoAtBool {game_term} {a1_bool} {a2_bool}"
        desc = f"Pareto optimal at ({args[0]}, {args[1]})"

    elif prop_name == "not_pareto":
        a1_bool = _action_to_bool(args[0], strategy_map)
        a2_bool = _action_to_bool(args[1], strategy_map)
        pred = f"EVMGame.notParetoAtBool {game_term} {a1_bool} {a2_bool}"
        desc = f"Not Pareto optimal at ({args[0]}, {args[1]})"

    elif prop_name == "max_welfare":
        a1_bool = _action_to_bool(args[0], strategy_map)
        a2_bool = _action_to_bool(args[1], strategy_map)
        pred = f"EVMGame.maxWelfareAtBool {game_term} {a1_bool} {a2_bool}"
        desc = f"Maximum welfare at ({args[0]}, {args[1]})"

    else:
        raise ValueError(f"Unknown game property: {prop_name}")

    # Bool-valued predicates: use native_decide on `pred = true`
    tactic = check.tactic or "native_decide"

    goal = f"({pred}) = true"
    ob = Obligation(name=f"evm_{prop_name}_{'_'.join(args)}", goal=goal, tactic=tactic)

    return Property(id=f"evm_{prop_name}", description=desc, obligations=[ob])


def build_init_state(
    layout: StorageLayout,
    param_values: dict[str, int],  # param_symbol -> concrete value
    player_addrs: dict[str, int],  # player_name -> concrete address
    player_vars: dict[str, str],   # player_name -> state_var_name
    contract_addr: int,
) -> str:
    """Build a Lean initState term with concrete values.

    Sets up storage slots according to the layout:
    - Immutable vars (players, params) get their values
    - Other vars get 0
    """
    contract = f"(BitVec.ofNat 160 {contract_addr})"

    # Start with default state
    parts = [f"SolState.setSlot"]
    # Build up setSlot chain
    slots: list[tuple[int, int]] = []

    # Set immutable player addresses
    for player_name, state_var in player_vars.items():
        info = layout.get_slot(state_var)
        if info and info.slot >= 0:
            addr = player_addrs.get(player_name, 0)
            slots.append((info.slot, addr))

    # Set immutable params
    for symbol, var_name_or_slot in param_values.items():
        # param_values maps symbol → concrete value
        # We need to find the slot from the layout
        info = layout.get_slot(symbol)
        if info and info.slot >= 0:
            slots.append((info.slot, var_name_or_slot))

    if not slots:
        return "default"

    # Build nested setSlot calls
    result = "default"
    for slot_num, value in slots:
        result = (
            f"(SolState.setSlot {result} {contract} "
            f"(BitVec.ofNat 256 {slot_num}) "
            f"(BitVec.ofNat 256 {value}))"
        )

    return result


def resolve_evm_checks(
    annots: GameAnnotations,
    func,  # Slither Function
    layout: StorageLayout,
    ir_func_lean: str,
    stmt_lean: str,
) -> list[Property]:
    """Generate all Level 2 EVM proof obligations from annotations.

    Returns a list of Property objects for the LeanBridge.
    """
    props: list[Property] = []

    # 1. Translation validation
    contract_name = func.contract.name if hasattr(func, "contract") else "contract"
    props.append(generate_translation_validation(ir_func_lean, stmt_lean, contract_name))

    # 2. Game properties
    if not annots.checks:
        return props

    # Gather game info from annotations
    strategy_map = {}
    action_slots: list[int] = []
    for action in annots.actions:
        strategy_map.update(action.strategy_map)
        info = layout.get_slot(action.var_name)
        if info:
            action_slots.append(info.slot)

    if len(action_slots) < 2:
        return props

    players = [p.name for p in annots.players]
    player_vars = {p.name: p.state_var for p in annots.players}

    # Use concrete addresses
    player_addrs = {}
    for i, p in enumerate(annots.players):
        player_addrs[p.name] = i + 1  # address 1, 2, ...
    contract_addr = len(annots.players) + 1  # address 3

    # Determine concrete param values
    param_values: dict[str, int] = {}
    for param in annots.params:
        # Find the state var and its layout slot
        info = layout.get_slot(param.var_name)
        if info and info.slot >= 0:
            # Use a default concrete value that satisfies constraints
            # For now, use a hard-coded reasonable value
            param_values[param.var_name] = _pick_concrete_param_value(
                param.symbol, annots
            )

    # Validate concrete values against constraints
    _validate_param_values(param_values, annots)

    # Build init state
    init_state = build_init_state(
        layout, param_values, player_addrs, player_vars, contract_addr
    )

    # Compute total deposit for solvency check
    total_deposit = 0
    for param in annots.params:
        val = param_values.get(param.var_name)
        if val is not None:
            total_deposit += val
    # Default: 2 * stake if we can identify a stake param
    stake_val = param_values.get("_stakeWei")
    if stake_val is not None:
        total_deposit = 2 * stake_val

    # Payoff function parameter name (e.g., "who" for _entitlement)
    param_name = func.parameters[0].name if func.parameters else "who"

    # Generate property for each check
    for check in annots.checks:
        try:
            prop = generate_game_property(
                check=check,
                stmt_lean=stmt_lean,
                slot1=action_slots[0],
                slot2=action_slots[1],
                param_name=param_name,
                player_addrs=player_addrs,
                contract_addr=contract_addr,
                init_state_lean=init_state,
                strategy_map=strategy_map,
                players=players,
            )
            props.append(prop)
        except (ValueError, IndexError) as e:
            import warnings
            warnings.warn(f"Skipping EVM check {check.property_name}: {e}")

    # Solvency check: total entitlements <= total deposit
    if total_deposit > 0:
        game_term = (
            f"(EVMGame.deriveReturnGame ({stmt_lean}) "
            f"(BitVec.ofNat 256 {action_slots[0]}) (BitVec.ofNat 256 {action_slots[1]}) "
            f'"{param_name}" '
            f"(BitVec.ofNat 160 {player_addrs[players[0]]}) "
            f"(BitVec.ofNat 160 {player_addrs[players[1]]}) "
            f"(BitVec.ofNat 160 {contract_addr}) "
            f"({init_state}) "
            f"1000)"
        )
        pred = f"EVMGame.solvencyBool {game_term} {total_deposit}"
        goal = f"({pred}) = true"
        ob = Obligation(name="evm_solvency", goal=goal, tactic="native_decide")
        props.append(Property(
            id="evm_solvency",
            description=f"Solvency: total entitlements <= {total_deposit}",
            obligations=[ob],
        ))

    return props


def _validate_param_values(
    param_values: dict[str, int], annots: GameAnnotations
) -> None:
    """Validate that concrete parameter values satisfy annotation constraints.

    Raises ValueError if any constraint is violated.
    """
    import re

    # Build symbol -> value mapping (symbol names, not var names)
    sym_vals: dict[str, int] = {}
    for param in annots.params:
        val = param_values.get(param.var_name)
        if val is not None:
            sym_vals[param.symbol] = val

    _OPS = {
        ">=": lambda a, b: a >= b,
        "<=": lambda a, b: a <= b,
        ">": lambda a, b: a > b,
        "<": lambda a, b: a < b,
        "==": lambda a, b: a == b,
        "!=": lambda a, b: a != b,
    }

    for c in annots.constraints:
        expr = c.expr.strip()
        for op_str, op_fn in _OPS.items():
            m = re.match(rf"^(\w+)\s*{re.escape(op_str)}\s*(\w+)$", expr)
            if m:
                lhs_tok, rhs_tok = m.group(1), m.group(2)
                lhs = sym_vals.get(lhs_tok)
                rhs = sym_vals.get(rhs_tok)
                if lhs is None:
                    try:
                        lhs = int(lhs_tok)
                    except ValueError:
                        break
                if rhs is None:
                    try:
                        rhs = int(rhs_tok)
                    except ValueError:
                        break
                if not op_fn(lhs, rhs):
                    raise ValueError(
                        f"Concrete parameter values violate constraint '{expr}': "
                        f"{lhs_tok}={lhs}, {rhs_tok}={rhs}"
                    )
                break


def resolve_evm_user_properties(
    annots: GameAnnotations,
    game_term: str,
    strategy_map: dict[str, bool],
    players: list[str],
) -> list[Property]:
    """Generate Property objects for @verif property annotations via EVMGame.

    Translates payoff()-based formulas to Bool-valued EVMGame predicates
    verified with native_decide.
    """
    import re

    props: list[Property] = []
    _PAYOFF_RE = re.compile(r"payoff\(([^)]+)\)")
    _FORALL_RE = re.compile(r"^forall\s+([\w\s]+?)\s*,\s*")

    for prop_annot in annots.properties:
        formula = prop_annot.proposition

        # Check for known built-in property patterns
        name = prop_annot.name

        # sym: forall a1 a2, payoff(p1, a1, a2) = payoff(p2, a2, a1)
        if name == "sym" or "symmetry" in name.lower():
            pred = f"EVMGame.symmetryBool {game_term}"
            goal = f"({pred}) = true"
            ob = Obligation(name=f"evm_{name}", goal=goal, tactic="native_decide")
            props.append(Property(
                id=f"evm_{name}",
                description=f"{name}: {formula}",
                obligations=[ob],
            ))
            continue

        # solvency: already handled in resolve_evm_checks
        if name == "solvency":
            continue

        # coop_recovers / payoffAtLeast: payoff(player, a1, a2) >= threshold
        payoff_match = _PAYOFF_RE.search(formula)
        if payoff_match and ">=" in formula:
            args = [a.strip() for a in payoff_match.group(1).split(",")]
            if len(args) == 3:
                player_name = args[0]
                try:
                    player_idx = players.index(player_name)
                except ValueError:
                    import warnings
                    warnings.warn(f"Unknown player '{player_name}' in property {name}")
                    continue

                a1_str = args[1]
                a2_str = args[2]

                # Convert action names to bools
                if a1_str in strategy_map:
                    a1_bool = "true" if strategy_map[a1_str] else "false"
                else:
                    a1_bool = a1_str
                if a2_str in strategy_map:
                    a2_bool = "true" if strategy_map[a2_str] else "false"
                else:
                    a2_bool = a2_str

                # Extract threshold from formula
                ge_match = re.search(r">=\s*(\w+)", formula)
                if ge_match:
                    threshold_tok = ge_match.group(1)
                    # Try to resolve threshold as a param value
                    threshold = None
                    for param in annots.params:
                        if param.symbol == threshold_tok:
                            threshold = _pick_concrete_param_value(param.symbol, annots)
                            break
                    if threshold is None:
                        try:
                            threshold = int(threshold_tok)
                        except ValueError:
                            import warnings
                            warnings.warn(f"Cannot resolve threshold '{threshold_tok}' in {name}")
                            continue

                    pred = (
                        f"EVMGame.payoffAtLeastBool {game_term} "
                        f"{player_idx} {a1_bool} {a2_bool} {threshold}"
                    )
                    goal = f"({pred}) = true"
                    ob = Obligation(name=f"evm_{name}", goal=goal, tactic="native_decide")
                    props.append(Property(
                        id=f"evm_{name}",
                        description=f"{name}: {formula}",
                        obligations=[ob],
                    ))
                    continue

        # Generic fallback: try to enumerate all 4 profiles if forall
        import warnings
        warnings.warn(
            f"Cannot translate @verif property '{name}' to EVMGame predicate. "
            f"Skipping."
        )

    return props


def _pick_concrete_param_value(symbol: str, annots) -> int:
    """Pick a concrete value for a parameter that satisfies constraints.

    For s > 0, b > 0, b < s: use s=100, b=11 (or similar).
    This is a simple heuristic for the initial implementation.
    """
    # Very simple: map known param symbols to reasonable values
    # For inmemory.sol: s=_stakeWei, b=_BURN_UNILATERAL_WEI (constant, not a param)
    # Default: large enough to avoid trivial edge cases
    if symbol == "s":
        return 1000000000000000000  # 1 ether (10^18)
    elif symbol == "b":
        return 11000000000000000  # 0.011 ether
    else:
        return 1000  # generic default
