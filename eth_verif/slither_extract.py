"""Extract game-theoretic payoff matrices from annotated Solidity contracts.

Uses ``/// @verif`` annotations to identify game structure (params, actions,
players, constraints, payoff function). Slither is used only for the symbolic
CFG walk — the part that actually needs static analysis.
"""

from __future__ import annotations

import itertools
import re
import warnings
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from slither.slither import Slither
from slither.core.cfg.node import NodeType
from slither.core.declarations.contract import Contract
from slither.core.declarations.function import Function
from slither.core.variables.state_variable import StateVariable
from slither.slithir.operations import (
    Assignment,
    HighLevelCall,
    InternalCall,
    LowLevelCall,
    Return,
    Send,
    Transfer,
)
from slither.slithir.variables import Constant

from eth_verif.annotations import (
    AnnotationError,
    GameAnnotations,
    parse_annotations,
    validate_annotations,
)
from eth_verif.errors import UnsupportedContractError
from eth_verif.cond_expr import (
    CondExprData,
    GameConfigData,
    PayoffExprData,
    expr_to_cond,
    serialize_cond_expr,
    serialize_payoff_expr,
)
from eth_verif.ir_env import BIN_OP_STR, build_ir_env, update_env_for_node
from eth_verif.payoff_matrix import ExtractedConstraints, ExtractedGame
from eth_verif.structural_extract import (
    ExecPathData,
    FuncReprData,
    serialize_func_repr,
)


_CONTINUOUS_PARAM = "a"  # symbolic name for continuous (competitive) parameter

# ---------------------------------------------------------------------------
# Contract lookup
# ---------------------------------------------------------------------------


def _find_main_contract(sl: Slither) -> Contract:
    candidates = [
        c
        for c in sl.contracts
        if not c.is_interface and not c.is_library and not c.is_abstract
    ]
    if not candidates:
        raise ValueError("No concrete contract found")
    if len(candidates) > 1:
        import warnings

        names = [c.name for c in candidates]
        warnings.warn(
            f"Multiple concrete contracts found: {names}. "
            f"Using '{names[-1]}' (last defined). If this is wrong, "
            f"isolate the target contract in its own file.",
            stacklevel=2,
        )
    return candidates[-1]


def _find_function(contract: Contract, name: str) -> Function | None:
    """Find a function by name, preferring concrete implementations over interface stubs."""
    for func in contract.functions_declared:
        if func.name == name and func.nodes:
            return func
    # Fallback: any function with that name that has nodes
    for func in contract.functions:
        if func.name == name and func.nodes:
            return func
    return None


# ---------------------------------------------------------------------------
# Symbolic expression tracking
# ---------------------------------------------------------------------------


@dataclass
class SymExpr:
    text: str

    def __repr__(self) -> str:
        return self.text


def _symbolize(var: Any, env: dict[str, SymExpr], state_map: dict[str, str]) -> SymExpr:
    if isinstance(var, Constant):
        return SymExpr(str(var.value))
    name = getattr(var, "name", None) or str(var)
    if name in state_map:
        return SymExpr(state_map[name])
    if name in env:
        return env[name]
    return SymExpr(name)


def _build_expr_env(func: Function, state_map: dict[str, str]) -> dict[str, SymExpr]:
    """Build mapping from IR variable names to symbolic expressions."""
    return {k: SymExpr(v) for k, v in build_ir_env(func, state_map=state_map).items()}


def _update_sym_env_for_node(
    node: Any, env: dict[str, SymExpr], state_map: dict[str, str]
) -> dict[str, SymExpr]:
    """Process a single node's IRs and return updated SymExpr env (lazy copy).

    Converts to/from the string env used by ``update_env_for_node`` so the
    IR-handling logic is not duplicated.
    """
    str_env = {k: v.text for k, v in env.items()}
    updated_str = update_env_for_node(node, str_env, state_map)
    if updated_str is str_env:
        return env  # no changes — return same object
    return {k: SymExpr(v) for k, v in updated_str.items()}


def _update_payoff_env_for_node(
    node: Any,
    env: dict[str, PayoffExprData],
    param_indices: dict[str, int],
) -> dict[str, PayoffExprData]:
    """Process a single node's IRs and return updated PayoffExprData env (lazy copy)."""
    from slither.slithir.operations import Binary, TypeConversion

    _init_payoff_op_map()
    updated: dict[str, PayoffExprData] | None = None
    for ir in node.irs:
        lname = getattr(getattr(ir, "lvalue", None), "name", None)
        if lname is None:
            continue
        e = updated if updated is not None else env
        if isinstance(ir, Binary) and ir.type in _PAYOFF_OP_MAP:
            if updated is None:
                updated = dict(env)
                e = updated
            left = _resolve_to_payoff(ir.variable_left, e, param_indices)
            right = _resolve_to_payoff(ir.variable_right, e, param_indices)
            op = _PAYOFF_OP_MAP[ir.type]
            updated[lname] = PayoffExprData(op, (left, right))
        elif isinstance(ir, Assignment):
            if updated is None:
                updated = dict(env)
                e = updated
            updated[lname] = _resolve_to_payoff(ir.rvalue, e, param_indices)
        elif isinstance(ir, TypeConversion):
            if updated is None:
                updated = dict(env)
                e = updated
            updated[lname] = _resolve_to_payoff(ir.variable, e, param_indices)
    return updated if updated is not None else env


# ---------------------------------------------------------------------------
# PayoffExpr building from Slither IR
# ---------------------------------------------------------------------------

_PAYOFF_OP_MAP: dict[Any, str] = {}
_PAYOFF_OP_MAP_INITIALIZED = False


def _init_payoff_op_map() -> None:
    global _PAYOFF_OP_MAP_INITIALIZED
    if _PAYOFF_OP_MAP_INITIALIZED:
        return
    from slither.slithir.operations import BinaryType
    _PAYOFF_OP_MAP.update({
        BinaryType.ADDITION: "add",
        BinaryType.SUBTRACTION: "sub",
        BinaryType.MULTIPLICATION: "mul",
        BinaryType.DIVISION: "div",
    })
    _PAYOFF_OP_MAP_INITIALIZED = True


def _resolve_to_payoff(
    var: Any, payoff_env: dict[str, PayoffExprData], param_indices: dict[str, int]
) -> PayoffExprData:
    """Resolve an IR variable to a PayoffExprData."""
    if isinstance(var, Constant):
        return PayoffExprData("lit", (int(var.value),))
    name = getattr(var, "name", None) or str(var)
    if name in payoff_env:
        return payoff_env[name]
    if name in param_indices:
        return PayoffExprData("param", (param_indices[name],))
    raise ValueError(
        f"Unresolved payoff variable '{name}': not a constant, parameter, or "
        f"previously computed expression. This may be caused by an unsupported "
        f"IR operation (e.g. struct field access, internal call return) in the "
        f"payoff function. The payoff function must use only arithmetic on "
        f"parameters and literals."
    )


def _build_payoff_env(
    func: Function,
    param_indices: dict[str, int],
    condition_var_names: set[str] | None = None,
) -> dict[str, PayoffExprData]:
    """Build mapping from IR temp names to PayoffExprData trees."""
    _init_payoff_op_map()
    from slither.slithir.operations import Binary, BinaryType, TypeConversion

    env: dict[str, PayoffExprData] = {}
    # Pre-populate with param state vars
    for var_name, idx in param_indices.items():
        env[var_name] = PayoffExprData("param", (idx,))
    # Pre-populate condition-only variables (action vars, player address vars,
    # function parameters).  These appear in if-conditions (CondExpr), never in
    # return expressions, so the placeholder value doesn't matter.
    for name in condition_var_names or ():
        if name not in env:
            env[name] = PayoffExprData("lit", (0,))

    for node in func.nodes:
        for ir in node.irs:
            lname = getattr(getattr(ir, "lvalue", None), "name", None)
            if lname is None:
                continue
            if isinstance(ir, Binary) and ir.type in _PAYOFF_OP_MAP:
                left = _resolve_to_payoff(ir.variable_left, env, param_indices)
                right = _resolve_to_payoff(ir.variable_right, env, param_indices)
                op = _PAYOFF_OP_MAP[ir.type]
                env[lname] = PayoffExprData(op, (left, right))
            elif isinstance(ir, Assignment):
                env[lname] = _resolve_to_payoff(ir.rvalue, env, param_indices)
            elif isinstance(ir, TypeConversion):
                env[lname] = _resolve_to_payoff(ir.variable, env, param_indices)

    return env


def _extract_game_paths(
    func: Function,
    payoff_env: dict[str, PayoffExprData],
    param_indices: dict[str, int],
) -> list[ExecPathData]:
    """DFS through payoff function CFG collecting paths with CondExpr conditions and PayoffExpr returns."""
    results: list[ExecPathData] = []

    def dfs(
        node: Any,
        conds: list[tuple[CondExprData, bool]],
        visited: frozenset[int],
        local_env: dict[str, PayoffExprData],
    ) -> None:
        if node is None:
            return
        if node.node_id in visited:
            raise UnsupportedContractError(
                f"Loop detected in {func.name} (back-edge to node {node.node_id}). "
                f"Loops are not supported by the verifier."
            )
        visited = visited | {node.node_id}

        # Update env with this node's assignment IRs (path-local)
        local_env = _update_payoff_env_for_node(node, local_env, param_indices)

        # Check for return IR
        for ir in node.irs:
            if isinstance(ir, Return) and ir.values:
                ret_payoff = _resolve_to_payoff(
                    ir.values[0], local_env, param_indices
                )
                results.append(ExecPathData(list(conds), [], ret_payoff))
                return

        if not node.sons:
            return

        if node.type == NodeType.IF and len(node.sons) >= 2:
            if node.expression is not None:
                cond = expr_to_cond(node.expression)
            else:
                cond = CondExprData("litBool", (True,))
            dfs(node.sons[0], conds + [(cond, True)], visited, local_env)
            dfs(node.sons[1], conds + [(cond, False)], visited, local_env)
        else:
            for son in node.sons:
                dfs(son, conds, visited, local_env)

    dfs(func.entry_point, [], frozenset(), dict(payoff_env))
    return results


# ---------------------------------------------------------------------------
# Find local aliases for action state variables (unchanged)
# ---------------------------------------------------------------------------


def _find_action_aliases(
    func: Function, action_vars: list[StateVariable]
) -> dict[str, str]:
    """Find local variable aliases for action state variables.

    e.g. ``bool aD = _aliceAction;`` → ``{"_aliceAction": "aD"}``
    Returns ``{state_var_name: local_alias_name}``
    """
    action_names = {v.name for v in action_vars}
    aliases: dict[str, str] = {}
    for node in func.nodes:
        for ir in node.irs:
            if isinstance(ir, Assignment):
                rname = getattr(ir.rvalue, "name", None) or str(ir.rvalue)
                lname = getattr(ir.lvalue, "name", None) or str(ir.lvalue)
                if rname in action_names:
                    aliases[rname] = lname
    return aliases


# ---------------------------------------------------------------------------
# CFG walk — collect (path_conditions, return_expr) (unchanged)
# ---------------------------------------------------------------------------


def _extract_return_expr(
    node, env: dict[str, SymExpr], state_map: dict[str, str]
) -> str | None:
    for ir in node.irs:
        if isinstance(ir, Return) and ir.values:
            return _symbolize(ir.values[0], env, state_map).text
    return None


def _walk_cfg(
    func: Function, state_map: dict[str, str]
) -> list[tuple[list[str], str]]:
    """DFS through CFG collecting (path_conditions, return_expr) pairs.

    The symbolic env is built incrementally per-path so that merge-point
    patterns (``if (x) { r = a; } else { r = b; } return r;``) resolve
    correctly on each branch.
    """
    results: list[tuple[list[str], str]] = []

    def dfs(
        node, conds: list[str], visited: frozenset[int],
        local_env: dict[str, SymExpr],
    ):
        if node is None:
            return
        if node.node_id in visited:
            raise UnsupportedContractError(
                f"Loop detected in {func.name} (back-edge to node {node.node_id}). "
                f"Loops are not supported by the verifier."
            )
        visited = visited | {node.node_id}

        # Update env with this node's assignment IRs (path-local)
        local_env = _update_sym_env_for_node(node, local_env, state_map)

        ret = _extract_return_expr(node, local_env, state_map)
        if ret is not None:
            results.append((list(conds), ret))
            return

        if node.type == NodeType.IF and node.sons:
            expr = str(node.expression) if node.expression else "?"
            true_son = node.sons[0] if len(node.sons) > 0 else None
            false_son = node.sons[1] if len(node.sons) > 1 else None
            dfs(true_son, conds + [f"T:{expr}"], visited, local_env)
            dfs(false_son, conds + [f"F:{expr}"], visited, local_env)
        else:
            for son in node.sons:
                dfs(son, conds, visited, local_env)

    dfs(func.entry_point, [], frozenset(), {})
    return results


# ---------------------------------------------------------------------------
# Annotation-driven path → action/player mapping
# ---------------------------------------------------------------------------


def _parse_action_conjunction(
    expr: str, action_aliases: list[str]
) -> tuple[bool, ...] | None:
    """Parse a conjunction like ``!a&&b&&!c`` into ``(False, True, False)``.

    Returns ``None`` if *expr* doesn't mention every action variable exactly once.
    """
    n = len(action_aliases)
    terms = expr.split("&&")
    values: dict[int, bool] = {}
    for term in terms:
        negated = term.startswith("!")
        var = term[1:] if negated else term
        for i, alias in enumerate(action_aliases):
            if var == alias:
                values[i] = not negated
                break
    if len(values) != n:
        return None
    return tuple(values[i] for i in range(n))


def _path_to_actions(
    conds: list[str], action_aliases: list[str]
) -> tuple[bool, ...] | None:
    """Determine action bools (one per player) from path conditions."""
    n = len(action_aliases)
    result: list[bool | None] = [None] * n
    eliminated: set[tuple[bool, ...]] = set()

    for c in conds:
        branch = c.startswith("T:")
        expr = c[2:].replace(" ", "")

        # Skip player-identity conditions (who == _alice, etc.)
        if "==" in expr:
            continue

        parsed = _parse_action_conjunction(expr, action_aliases)
        if parsed is None:
            continue

        if branch:
            # True branch — this is the exact combination
            for i, val in enumerate(parsed):
                result[i] = val
        else:
            # False branch — eliminate this combination
            eliminated.add(parsed)

    if all(v is not None for v in result):
        return tuple(result)  # type: ignore[arg-type]

    # Fall back to elimination: if all-but-one combos are eliminated, use the survivor
    all_combos = set(itertools.product([False, True], repeat=n))
    remaining = all_combos - eliminated
    if len(remaining) == 1:
        return remaining.pop()

    return None


def _path_to_player(conds: list[str], player_vars: dict[str, str]) -> str | None:
    """Which player's payoff this path returns, based on player annotations.

    ``player_vars`` maps player name → state variable name, e.g.
    ``{"alice": "_alice", "bob": "_bob"}``.

    Uses elimination: ``T:who==_alice`` confirms alice; ``F:who==_alice``
    eliminates alice.  Works correctly for any number of players.
    """
    candidates = set(player_vars.keys())

    for c in conds:
        branch = c.startswith("T:")
        expr = c[2:]
        if "==" not in expr:
            continue
        for pname, pvar in player_vars.items():
            if pvar in expr or f"_{pname}" in expr:
                if branch:
                    return pname
                candidates.discard(pname)
                break

    if len(candidates) == 1:
        return candidates.pop()
    return None


def _bool_to_strategy(val: bool, strategy_map: dict[str, bool]) -> str:
    """Map a bool value to its strategy name using the annotation map."""
    for name, bval in strategy_map.items():
        if bval == val:
            return name
    return "?"


def _build_matrix(
    paths: list[tuple[list[str], str]],
    action_aliases: list[str],
    player_vars: dict[str, str],
    strategy_map: dict[str, bool],
) -> dict[tuple[str, ...], tuple[str, ...]]:
    """Build the payoff matrix using annotation-derived strategy maps."""
    raw: dict[tuple[bool, ...], dict[str | None, str]] = {}

    for conds, expr in paths:
        actions = _path_to_actions(conds, action_aliases)
        if actions is None:
            continue
        player = _path_to_player(conds, player_vars)
        raw.setdefault(actions, {})[player] = expr

    matrix: dict[tuple[str, ...], tuple[str, ...]] = {}
    player_names = list(player_vars.keys())
    n_players = len(player_names)

    for action_bools, payoffs in raw.items():
        strategies = tuple(_bool_to_strategy(b, strategy_map) for b in action_bools)
        matrix[strategies] = tuple(
            payoffs.get(player_names[i], payoffs.get(None, "?"))
            for i in range(n_players)
        )

    return matrix


# ---------------------------------------------------------------------------
# Generic settlement condition parsing
# ---------------------------------------------------------------------------

_SETTLE_COND_RE = re.compile(r"(\w+)\.(\w+)\s*(==|!=|>=?|<=?)\s*(.+)")
# Boolean member patterns: ``!struct.field`` or ``struct.field`` (no operator)
_SETTLE_BOOL_RE = re.compile(r"!?\s*\(?\s*(\w+)\.(\w+)\s*\)?$")


def _parse_settle_condition(expr: str) -> tuple[str, str, str] | None:
    """Parse ``struct.field OP value`` or boolean ``[!]struct.field``.

    Returns ``(field, op, value)`` or ``None`` if the expression cannot be
    parsed.  Boolean member patterns are normalised to comparisons against
    ``"0"`` to stay consistent with the state dict representation.
    """
    s = expr.strip()
    m = _SETTLE_COND_RE.match(s)
    if m:
        return (m.group(2), m.group(3), m.group(4).strip())
    # Try boolean member access: ``!struct.field`` → (field, "==", "0")
    # and ``struct.field`` → (field, "!=", "0")
    m = _SETTLE_BOOL_RE.match(s)
    if m:
        negated = s.lstrip().startswith("!")
        return (m.group(2), "==" if negated else "!=", "0")
    return None


def _normalize_value(v: str) -> str:
    """Normalize sentinel values for comparison."""
    v = v.strip()
    if v in ("address(0)", "address(0x0)", "payable(0)"):
        return "address(0)"
    return v


# ---------------------------------------------------------------------------
# Settlement-based extraction (continuous-value contracts)
# ---------------------------------------------------------------------------


@dataclass
class ValueTransfer:
    """A value transfer found in settlement function IR."""

    recipient: str  # symbolic expression for recipient address
    amount: str  # symbolic expression for ETH amount
    kind: str  # "eth", "nft", "burn"


@dataclass
class ActionEffect:
    """What an action function does to shared state."""

    state_writes: dict[str, str]  # {"auction.bidder": "msg.sender", ...}
    constraints: list[str]  # ["msg.value >= reservePrice"]
    cost_var: str  # "msg.value"


@dataclass
class SettlePath:
    """One path through the settlement function."""

    conditions: list[str]  # ["T:_auction.bidder == address(0)"]
    transfers: list[ValueTransfer]


def _extract_value_transfers(
    node, env: dict[str, SymExpr], state_map: dict[str, str]
) -> list[ValueTransfer]:
    """Extract ETH/NFT transfers from a CFG node's IR operations."""
    transfers: list[ValueTransfer] = []
    for ir in node.irs:
        # address.call{value: X}("") → LowLevelCall
        if isinstance(ir, LowLevelCall):
            if ir.call_value is not None:
                recipient = _symbolize(ir.destination, env, state_map).text
                amount = _symbolize(ir.call_value, env, state_map).text
                transfers.append(ValueTransfer(recipient, amount, "eth"))

        # .transfer(X) or .send(X)
        elif isinstance(ir, (Transfer, Send)):
            recipient = _symbolize(ir.destination, env, state_map).text
            amount = _symbolize(ir.call_value, env, state_map).text
            transfers.append(ValueTransfer(recipient, amount, "eth"))

        # ERC721.transferFrom(from, to, tokenId) or .burn(tokenId)
        elif isinstance(ir, HighLevelCall):
            fname = ir.function_name if hasattr(ir, "function_name") else str(ir.function)
            if fname == "transferFrom" and len(ir.arguments) >= 3:
                recipient = _symbolize(ir.arguments[1], env, state_map).text
                transfers.append(ValueTransfer(recipient, "", "nft"))
            elif fname == "burn":
                transfers.append(ValueTransfer("", "", "burn"))

        # InternalCall to transfer helpers (e.g. _safeTransferETHWithFallback)
        elif isinstance(ir, InternalCall):
            fname = str(ir.function_name)
            if ("transfer" in fname.lower() or "send" in fname.lower()) and len(ir.arguments) >= 2:
                recipient = _symbolize(ir.arguments[0], env, state_map).text
                amount = _symbolize(ir.arguments[1], env, state_map).text
                transfers.append(ValueTransfer(recipient, amount, "eth"))

    return transfers


def _walk_settle_cfg(
    func: Function, state_map: dict[str, str]
) -> list[tuple[list[str], list[ValueTransfer]]]:
    """DFS through settlement function CFG collecting (conditions, transfers).

    The symbolic env is built incrementally per-path so that merge-point
    patterns resolve correctly on each branch.
    """
    results: list[tuple[list[str], list[ValueTransfer]]] = []

    def dfs(
        node,
        conds: list[str],
        transfers: list[ValueTransfer],
        visited: frozenset[int],
        local_env: dict[str, SymExpr],
    ):
        if node is None:
            if transfers:
                results.append((list(conds), list(transfers)))
            return
        if node.node_id in visited:
            raise UnsupportedContractError(
                f"Loop detected in {func.name} (back-edge to node {node.node_id}). "
                f"Loops are not supported by the verifier."
            )
        visited = visited | {node.node_id}

        # Update env with this node's assignment IRs (path-local)
        local_env = _update_sym_env_for_node(node, local_env, state_map)

        # Collect transfers at this node
        new_transfers = _extract_value_transfers(node, local_env, state_map)
        all_transfers = transfers + new_transfers

        if not node.sons:
            # Leaf node — record accumulated transfers
            if all_transfers:
                results.append((list(conds), all_transfers))
            return

        if node.type == NodeType.IF and node.sons:
            expr = str(node.expression) if node.expression else "?"
            true_son = node.sons[0] if len(node.sons) > 0 else None
            false_son = node.sons[1] if len(node.sons) > 1 else None
            dfs(true_son, conds + [f"T:{expr}"], all_transfers, visited, local_env)
            dfs(false_son, conds + [f"F:{expr}"], all_transfers, visited, local_env)
        else:
            for son in node.sons:
                dfs(son, conds, all_transfers, visited, local_env)

    dfs(func.entry_point, [], [], frozenset(), {})
    return results


def _trace_state_link(
    action_func: Function, settle_func: Function
) -> tuple[set[str], set[str]]:
    """Find state variables that action writes and settlement reads."""
    written = {v.name for v in action_func.state_variables_written}
    read = {v.name for v in settle_func.state_variables_read}
    shared = written & read
    return shared, written


def _extract_action_effects(
    func: Function, param_map: dict[str, str]
) -> ActionEffect:
    """Extract state writes, require constraints, and cost from an action function.

    Uses CFG node expressions (Solidity-level) for reliable extraction,
    rather than Slither's IR which requires tracking comparison operators and
    struct field references through temporary variables.
    """
    state_writes: dict[str, str] = {}
    constraints: list[str] = []
    cost_var = "msg.value"

    for node in func.nodes:
        expr = str(node.expression) if node.expression else ""

        # Detect struct field writes: "struct.field = value"
        # e.g. "auction.amount = msg.value", "auction.bidder = address(msg.sender)"
        write_m = re.match(r"^(\w+)\.(\w+)\s*=(?!=)\s*(.+)$", expr)
        if write_m:
            field = write_m.group(2)
            rhs = write_m.group(3).strip()
            # Skip chained assignments to non-state structs
            state_writes[field] = rhs

        # Detect require constraints from node expression text
        req_m = re.match(r"require\(bool(?:,string)?\)\((.+)\)$", expr)
        if req_m:
            inner = req_m.group(1)
            # Find first unbalanced comma to split condition from message
            depth = 0
            comma_pos = -1
            for i, ch in enumerate(inner):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                elif ch == "," and depth == 0:
                    comma_pos = i
                    break
            cond = inner[:comma_pos].strip() if comma_pos > 0 else inner.strip()
            constraints.append(cond)

    # Substitute state variable names with param symbols (longest first to avoid partial matches)
    symbolized: list[str] = []
    sorted_params = sorted(param_map.items(), key=lambda kv: len(kv[0]), reverse=True)
    for c in constraints:
        for var_name, sym in sorted_params:
            c = c.replace(var_name, sym)
        symbolized.append(c)

    return ActionEffect(
        state_writes=state_writes,
        constraints=symbolized,
        cost_var=cost_var,
    )


def _identify_field_roles(
    action_writes: dict[str, str],
) -> tuple[str | None, str | None]:
    """Identify winner-address field and payment-amount field from action writes."""
    bidder_field = amount_field = None
    for field, expr in action_writes.items():
        if "msg.sender" in expr or "sender" in expr.lower():
            bidder_field = field
        if "msg.value" in expr or "value" in expr.lower():
            amount_field = field
    return bidder_field, amount_field


def _infer_initial_state(
    action_writes: dict[str, str],
    settle_paths: list[tuple[list[str], list[ValueTransfer]]],
) -> dict[str, str]:
    """Infer initial/default state from settlement conditions.

    For each field the action writes to, scan settlement conditions for
    comparisons — the compared-against value IS the sentinel/default.
    """
    state: dict[str, str] = {}
    written_fields = set(action_writes.keys())
    for conds, _ in settle_paths:
        for c in conds:
            expr = c[2:].strip()  # strip T:/F: prefix
            parsed = _parse_settle_condition(expr)
            if parsed:
                field, op, rhs = parsed
                if field in written_fields and field not in state:
                    rhs = _normalize_value(rhs)
                    if op in ("==", "!="):
                        state[field] = rhs
                    elif op in (">", ">=") and rhs == "0":
                        state[field] = "0"
    # Fill remaining written fields with "0"
    for f in written_fields:
        if f not in state:
            state[f] = "0"
    return state


def _build_profile_state(
    action_effect: ActionEffect,
    profile: tuple[str, ...],
    player_names: list[str],
    action_strategy: str,
    param_map: dict[str, str],
    bidder_field: str | None,
    amount_field: str | None,
    initial_state: dict[str, str],
) -> dict[str, str]:
    """Determine auction state after actions for a given strategy profile.

    For each player who bids, the action function's state writes are applied.
    In a sequential auction, the last bidder's writes overwrite earlier ones.
    """
    state = dict(initial_state)

    bidder_indices = [i for i, s in enumerate(profile) if s == action_strategy]

    if not bidder_indices:
        return state

    if len(bidder_indices) == 1:
        # Single bidder: bids at reserve price
        idx = bidder_indices[0]
        reserve_sym = _find_minimum_from_constraints(
            action_effect.constraints, action_effect.cost_var, param_map
        )
        if bidder_field:
            state[bidder_field] = player_names[idx]
        if amount_field:
            state[amount_field] = reserve_sym
    else:
        # Sequential overwrite: last bidder wins at competitive price
        last_idx = bidder_indices[-1]
        if bidder_field:
            state[bidder_field] = player_names[last_idx]
        if amount_field:
            state[amount_field] = _CONTINUOUS_PARAM

    return state


def _find_minimum_from_constraints(
    constraints: list[str], cost_var: str, param_map: dict[str, str]
) -> str:
    """Find the minimum bound on ``cost_var`` from require constraints.

    Looks for a constraint like ``cost_var >= X`` and returns ``X``.
    """
    cost_clean = cost_var.replace(" ", "")
    for c in constraints:
        if cost_clean in c.replace(" ", "") and ">=" in c:
            parts = c.split(">=")
            if len(parts) == 2:
                rhs = parts[1].strip()
                if rhs in param_map.values():
                    return rhs
                if rhs in param_map:
                    return param_map[rhs]
                return rhs
    raise ValueError(
        f"Could not determine reserve price for '{cost_var}' from constraints: "
        f"{constraints}. Add a constraint like '{cost_var} >= <param>'."
    )


def _evaluate_settle_path(
    settle_paths: list[tuple[list[str], list[ValueTransfer]]],
    profile_state: dict[str, str],
) -> list[ValueTransfer]:
    """Given settlement CFG paths and a profile's state, find which path fires."""
    for conds, transfers in settle_paths:
        if _path_matches_state(conds, profile_state):
            return transfers
    return []


def _path_matches_state(conds: list[str], state: dict[str, str]) -> bool:
    """Check if a settlement path's conditions match the given profile state."""
    for c in conds:
        branch = c.startswith("T:")
        expr = c[2:].strip()

        parsed = _parse_settle_condition(expr)
        if not parsed:
            import os
            msg = (
                f"Unparseable settlement condition ignored: {expr!r}. "
                f"Path matching may be unsound — this condition is treated "
                f"as always satisfied."
            )
            if os.environ.get("ETHEREUM_VERIF_LENIENT"):
                warnings.warn(msg, stacklevel=2)
            else:
                raise ValueError(msg)
            continue

        field, op, rhs = parsed
        rhs = _normalize_value(rhs)
        state_val = state.get(field)
        if state_val is None:
            continue
        state_val = _normalize_value(state_val)

        if op == "==":
            if branch != (state_val == rhs):
                return False
        elif op == "!=":
            if branch != (state_val != rhs):
                return False
        elif op in (">", ">="):
            # Symbolic non-zero is treated as positive
            if rhs == "0":
                is_positive = state_val != "0"
                if branch != is_positive:
                    return False
            else:
                import os
                msg = (
                    f"Non-zero rhs in comparison '{field} {op} {rhs}' — "
                    f"cannot evaluate symbolically, treating as satisfied."
                )
                if os.environ.get("ETHEREUM_VERIF_LENIENT"):
                    warnings.warn(msg, stacklevel=2)
                else:
                    raise ValueError(msg)

    return True


def _resolve_nft_value(
    value_map: dict[str, str | dict[str, str]], player_name: str
) -> str:
    """Resolve NFT value for a player, handling per-player values."""
    if not value_map:
        return "v"
    first_val = next(iter(value_map.values()))
    if isinstance(first_val, str):
        return first_val
    if isinstance(first_val, dict):
        return first_val.get(player_name, "v")
    return "v"


def _compute_net_payoffs(
    transfers: list[ValueTransfer],
    profile_state: dict[str, str],
    profile: tuple[str, ...],
    player_names: list[str],
    value_map: dict[str, str | dict[str, str]],
    action_strategy: str,
    bidder_field: str | None,
    amount_field: str | None,
) -> tuple[str, ...]:
    """Compute each player's net payoff from transfers and action costs.

    Key insight: in a sequential auction, only the final bidder's money stays
    in the contract (previous bidders are refunded by the action function).
    So only the player matching the bidder field pays the bid cost.
    """
    n = len(player_names)
    payoffs: list[str] = ["0"] * n

    bidder = (
        profile_state.get(bidder_field, "address(0)")
        if bidder_field
        else "address(0)"
    )
    bid_amount = (
        profile_state.get(amount_field, "0") if amount_field else "0"
    )

    for t in transfers:
        if t.kind == "nft":
            # NFT goes to the current bidder (derived from settlement path)
            for i, pname in enumerate(player_names):
                if pname == bidder:
                    payoffs[i] = _resolve_nft_value(value_map, pname)
        # burn → no payoff; ETH to owner() → protocol revenue, not player payoff

    # Only the final bidder pays (previous bidders are refunded by createBid)
    if bidder != "address(0)" and bid_amount != "0":
        for i, pname in enumerate(player_names):
            if pname == bidder:
                payoffs[i] = f"{payoffs[i]} - {bid_amount}"

    # Simplify: "v - 0" → "v"
    for i in range(n):
        if payoffs[i].endswith(" - 0"):
            payoffs[i] = payoffs[i][:-4]

    return tuple(payoffs)


def _build_matrix_from_settle(
    annots: GameAnnotations,
    contract: Contract,
    settle_func: Function,
    state_map: dict[str, str],
) -> tuple[
    dict[tuple[str, ...], tuple[str, ...]],
    list[str],
    list[str],
    list[str],
    list[str],
]:
    """Build payoff matrix from settlement function analysis.

    Derives the payoff matrix by:
    1. Extracting action effects (state writes, constraints) from the action function
    2. Walking the settlement CFG for transfer paths
    3. For each strategy profile, building the post-action state
    4. Evaluating which settlement path fires for each profile state
    5. Computing net payoffs from transfers minus action costs

    Returns (payoffs, strategies, continuous_params, continuous_constraints, assumptions).
    """
    player_names = [p.name for p in annots.players]
    action_strategies = [af.strategy_name for af in annots.action_fns]
    strategies = action_strategies + ["pass"]
    if len(action_strategies) > 1:
        warnings.warn(
            f"Multiple action functions found: {action_strategies}. "
            f"Only the first ('{action_strategies[0]}') will be used for extraction.",
            stacklevel=2,
        )
    action_strategy = action_strategies[0]

    # Build value_map with per-player support
    value_map: dict[str, str | dict[str, str]] = {}
    for v in annots.values:
        if v.player_name is not None:
            if v.token_name not in value_map:
                value_map[v.token_name] = {}
            entry = value_map[v.token_name]
            if isinstance(entry, dict):
                entry[v.player_name] = v.param_symbol
        else:
            value_map[v.token_name] = v.param_symbol

    # 1. Build param_map: state variable name → param symbol
    #    For attached params (var_name != '?'), use the direct mapping.
    #    For unattached params, match by name prefix against contract state vars.
    param_map: dict[str, str] = {}
    for pa in annots.params:
        if pa.var_name != "?":
            param_map[pa.var_name] = pa.symbol

    value_syms = {v.param_symbol for v in annots.values}
    matchable = [pa.symbol for pa in annots.params if pa.var_name == "?" and pa.symbol not in value_syms]
    for sv in contract.state_variables:
        for sym in list(matchable):
            if sv.name.lower().startswith(sym.lower()):
                param_map[sv.name] = sym
                matchable.remove(sym)
                break

    # 2. Find and analyze the action function
    action_func = _find_function(contract, annots.action_fns[0].func_name)
    action_effect = ActionEffect(state_writes={}, constraints=[], cost_var="msg.value")
    if action_func is not None:
        action_effect = _extract_action_effects(action_func, param_map)

    # 3. Identify field roles from action writes
    bidder_field, amount_field = _identify_field_roles(action_effect.state_writes)

    # 4. Walk settlement CFG
    settle_paths = _walk_settle_cfg(settle_func, state_map)

    # 5. Infer initial state from settlement conditions
    initial_state = _infer_initial_state(action_effect.state_writes, settle_paths)

    # 6. For each strategy profile, build state → evaluate settlement → compute payoffs
    all_profiles = list(itertools.product(strategies, repeat=len(player_names)))
    payoffs: dict[tuple[str, ...], tuple[str, ...]] = {}
    all_profile_states: list[dict[str, str]] = []

    for profile in all_profiles:
        profile_state = _build_profile_state(
            action_effect, profile, player_names, action_strategy, param_map,
            bidder_field, amount_field, initial_state,
        )
        all_profile_states.append(profile_state)
        transfers = _evaluate_settle_path(settle_paths, profile_state)
        net = _compute_net_payoffs(
            transfers, profile_state, profile, player_names, value_map,
            action_strategy, bidder_field, amount_field,
        )
        payoffs[profile] = net

    # 7. Derive continuous params from profiles with competitive pricing
    continuous_params: list[str] = []
    continuous_constraints: list[str] = []
    if amount_field:
        has_continuous = any(
            ps.get(amount_field) == _CONTINUOUS_PARAM for ps in all_profile_states
        )
        if has_continuous:
            continuous_params = [_CONTINUOUS_PARAM]
            reserve = _find_minimum_from_constraints(
                action_effect.constraints, action_effect.cost_var, param_map,
            )
            continuous_constraints = [f"a >= {reserve}"]

    # 8. Assumptions from annotations (modelling choices, not contract-derived)
    assumptions = [a.expr for a in annots.assumes]

    return payoffs, strategies, continuous_params, continuous_constraints, assumptions


# ---------------------------------------------------------------------------
# Property-mode extraction (direct constraints, no game model)
# ---------------------------------------------------------------------------


def _symbolize_cost(text: str, cost_var: str, symbol: str) -> str:
    """Replace cost variable references with the action symbol.

    ``_symbolize_cost("msg.value >= reservePrice", "msg.value", "bid")``
    → ``"bid >= reservePrice"``
    """
    return text.replace(cost_var, symbol)


_STRUCT_FIELD_RE = re.compile(r"\b(\w+)\.(\w+)\b")


def _symbolize_struct_fields(
    text: str, write_fields: set[str], known_syms: set[str]
) -> tuple[str, set[str]]:
    """Replace struct field accesses with ``prev_<field>`` symbols.

    For each ``<struct>.<field>`` in *text*, if *field* appears in the
    action function's state writes, replace with ``prev_<field>``
    (representing the pre-action value). Returns the rewritten text
    and any new symbols introduced.

    Skips fields whose name already resolves to a known symbol.
    """
    new_syms: set[str] = set()

    def _replace(m: re.Match) -> str:
        field = m.group(2)
        if field in write_fields and f"prev_{field}" not in known_syms:
            sym = f"prev_{field}"
            new_syms.add(sym)
            return sym
        return m.group(0)

    return _STRUCT_FIELD_RE.sub(_replace, text), new_syms


def extract_constraints(contract_path: str) -> ExtractedConstraints:
    """Extract constraints from a contract for property-based verification.

    Three-phase extraction:
    1. **Action effects** — ``require`` constraints + state writes from
       the action function.  ``msg.value`` → action symbol,
       ``struct.field`` reads → ``prev_<field>`` (pre-action state).
    2. **State write definitions** — e.g. ``amount = bid``.
    3. **Settlement facts** — ``_settleAuction`` transfer amounts
       introduced as ``settlement_payout`` definitions.

    Only constraints whose identifiers fully resolve to known symbols
    are kept.
    """
    with open(contract_path, encoding="utf-8") as f:
        source = f.read()

    annots = parse_annotations(source)

    # Build param_map: state variable name → param symbol
    param_map: dict[str, str] = {}
    for pa in annots.params:
        if pa.var_name != "?":
            param_map[pa.var_name] = pa.symbol

    sl = _init_slither(contract_path)
    contract = _find_main_contract(sl)

    # Match unattached params to state variables by name prefix
    matchable = [pa.symbol for pa in annots.params if pa.var_name == "?"]
    for sv in contract.state_variables:
        for sym in list(matchable):
            if sv.name.lower().startswith(sym.lower()):
                param_map[sv.name] = sym
                matchable.remove(sym)
                break

    # Action function analysis
    action_strategy = annots.action_fns[0].strategy_name if annots.action_fns else "bid"
    action_func_name = annots.action_fns[0].func_name if annots.action_fns else None

    extracted_constraints: list[str] = []
    definitions: list[str] = []
    action_vars: list[str] = [action_strategy]

    # Known symbols: params + action vars
    param_syms = {p.symbol for p in annots.params}
    known_syms = param_syms | {action_strategy}

    write_fields: set[str] = set()

    if action_func_name:
        action_func = _find_function(contract, action_func_name)
        if action_func is not None:
            effect = _extract_action_effects(action_func, param_map)
            write_fields = set(effect.state_writes.keys())

            # --- Phase 1: Require constraints ---
            for c in effect.constraints:
                sym_c = _symbolize_cost(c, effect.cost_var, action_strategy)
                for var_name, sym in param_map.items():
                    sym_c = sym_c.replace(var_name, sym)
                # Symbolize struct field reads: _auction.amount → prev_amount
                sym_c, new_syms = _symbolize_struct_fields(
                    sym_c, write_fields, known_syms
                )
                # Check ALL identifiers resolve before committing new symbols
                tokens = re.findall(r"[a-zA-Z_]\w*", sym_c)
                if tokens and all(t in (known_syms | new_syms) for t in tokens):
                    extracted_constraints.append(sym_c)
                    known_syms |= new_syms
                    for s in sorted(new_syms):
                        if s not in action_vars:
                            action_vars.append(s)

            # --- Phase 2: State write definitions ---
            for field, rhs in effect.state_writes.items():
                if "sender" in rhs.lower() or "address" in rhs.lower() or "payable" in rhs.lower():
                    continue
                sym_rhs = _symbolize_cost(rhs, effect.cost_var, action_strategy)
                for var_name, sym in param_map.items():
                    sym_rhs = sym_rhs.replace(var_name, sym)
                sym_rhs, new_syms = _symbolize_struct_fields(
                    sym_rhs, write_fields, known_syms
                )
                rhs_tokens = re.findall(r"[a-zA-Z_]\w*", sym_rhs)
                if not rhs_tokens or all(t in (known_syms | new_syms) for t in rhs_tokens):
                    definitions.append(f"{field} = {sym_rhs}")
                    known_syms.add(field)  # field name now usable as symbol
                    known_syms |= new_syms
                    for s in sorted(new_syms):
                        if s not in action_vars:
                            action_vars.append(s)

    # --- Phase 2.5: Refund variable definition ---
    # If the action function refunds previous bidders, define refund_amount
    if action_func_name and action_func is not None:
        for node in action_func.nodes:
            expr = str(node.expression) if node.expression else ""
            # Detect calls to _safeTransferETHWithFallback(addr, amount)
            if "_safeTransferETH" in expr or "transfer(" in expr:
                # The refund amount is the previous bid value (prev_amount)
                if "prev_amount" in known_syms:
                    if "refund_amount" not in known_syms:
                        definitions.append("refund_amount = prev_amount")
                        known_syms.add("refund_amount")
                        action_vars.append("refund_amount")
                    break

    # --- Phase 3: Settlement definitions + summary ---
    settlement_summary: list[str] = []
    if annots.settle is not None:
        state_map: dict[str, str] = {}
        for pa in annots.params:
            if pa.var_name != "?":
                state_map[pa.var_name] = pa.symbol
        settle_func = _find_function(contract, annots.settle.func_name)
        if settle_func is not None:
            paths = _walk_settle_cfg(settle_func, state_map)
            for conds, transfers in paths:
                cond_str = " && ".join(conds) if conds else "(default)"
                xfer_strs = [f"{t.kind}({t.recipient}, {t.amount})" for t in transfers]
                settlement_summary.append(f"{cond_str} → {', '.join(xfer_strs)}")

            # Define settlement_payout: the settlement function transfers
            # the auction.amount field to the owner. Since we already have
            # "amount = bid" from Phase 2, settlement_payout = amount.
            has_eth_transfer = any(
                t.kind == "eth" for _, xfers in paths for t in xfers
            )
            if has_eth_transfer and "amount" in known_syms:
                if "settlement_payout" not in known_syms:
                    definitions.append("settlement_payout = amount")
                    known_syms.add("settlement_payout")
                    action_vars.append("settlement_payout")

    return ExtractedConstraints(
        params=[p.symbol for p in annots.params],
        constraints=[c.expr for c in annots.constraints],
        extracted_constraints=extracted_constraints,
        definitions=definitions,
        action_vars=action_vars,
        settlement_summary=settlement_summary,
    )


# ---------------------------------------------------------------------------
# Project detection for import resolution
# ---------------------------------------------------------------------------

_PROJECT_MARKERS = {
    "foundry.toml": "foundry",
    "hardhat.config.js": "hardhat",
    "hardhat.config.ts": "hardhat",
    "truffle-config.js": "truffle",
    "brownie-config.yaml": "brownie",
}


def _find_project_root(contract_path: str) -> str | None:
    """Walk up from contract_path to find a Foundry/Hardhat/Truffle project root.

    Returns the project directory if found, or None for standalone .sol files.
    """
    p = Path(contract_path).resolve().parent
    for _ in range(20):  # cap depth
        for marker in _PROJECT_MARKERS:
            if (p / marker).exists():
                return str(p)
        if p == p.parent:
            break
        p = p.parent
    return None


def _init_slither(contract_path: str) -> Slither:
    """Initialize Slither with project-aware import resolution.

    If the contract lives inside a Foundry/Hardhat project, pass the
    project root so Slither can resolve imports.  For standalone .sol
    files, fall back to direct file analysis.
    """
    project_root = _find_project_root(contract_path)
    if project_root is not None:
        # Let Slither compile the whole project, then we pick our contract
        return Slither(project_root)
    return Slither(contract_path)


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def extract_game(contract_path: str) -> ExtractedGame:
    """Extract a game from an annotated Solidity contract.

    Supports two modes:
    - **Bool-action mode**: action + payoff annotations (original PD contracts)
    - **Settlement mode**: action_fn + settle annotations (Nouns-style auctions)

    Automatically detects Foundry, Hardhat, Truffle, and Brownie projects.
    """
    # 1. Parse and validate annotations
    with open(contract_path, encoding="utf-8") as f:
        source = f.read()

    annots = parse_annotations(source)
    errors = validate_annotations(annots)
    if errors:
        raise AnnotationError(errors)

    # 2. Slither analysis (project-aware)
    sl = _init_slither(contract_path)
    contract = _find_main_contract(sl)

    # Build state_map from param annotations: {var_name: symbol}
    state_map: dict[str, str] = {}
    for pa in annots.params:
        state_map[pa.var_name] = pa.symbol

    if annots.is_settlement_mode:
        return _extract_settlement_game(annots, contract, state_map)
    else:
        return _extract_bool_game(annots, contract, state_map)


def _extract_bool_game(
    annots: GameAnnotations, contract: Contract, state_map: dict[str, str]
) -> ExtractedGame:
    """Bool-action extraction path (original PD contracts)."""
    if annots.payoff is None:
        raise ValueError("Bool-action mode requires a @verif payoff annotation")

    # Find payoff function by name from annotation
    payoff_func: Function | None = None
    for func in contract.functions:
        if func.name == annots.payoff.func_name:
            payoff_func = func
            break
    if payoff_func is None:
        raise ValueError(
            f"Payoff function '{annots.payoff.func_name}' not found in contract"
        )

    # Find action state variables by name from annotations
    action_var_names = [a.var_name for a in annots.actions]
    action_vars = [v for v in contract.state_variables if v.name in action_var_names]

    # Find local aliases for action variables (generic for N players)
    aliases = _find_action_aliases(payoff_func, action_vars)
    action_aliases = [aliases.get(v.name, v.name) for v in action_vars]

    # Symbolic walk (string-based, for matrix display)
    paths = _walk_cfg(payoff_func, state_map)

    # Build player_vars map: {player_name: state_var_name}
    player_vars: dict[str, str] = {}
    for pl in annots.players:
        player_vars[pl.name] = pl.state_var

    # Use strategy map from first action annotation (validated to be identical)
    strategy_map = annots.actions[0].strategy_map

    matrix = _build_matrix(paths, action_aliases, player_vars, strategy_map)

    # Strategies ordered: the one mapping to False first, True second
    strategies = sorted(strategy_map.keys(), key=lambda k: strategy_map[k])

    constraints = [c.expr for c in annots.constraints]
    player_names = annots.payoff.player_args

    # --- Build FuncRepr with CondExpr conditions + PayoffExpr returns ---
    # Build param_indices: state_var_name → param index
    param_indices: dict[str, int] = {}
    for i, pa in enumerate(annots.params):
        param_indices[pa.var_name] = i

    # Build PayoffExpr environment — collect all condition-only variables
    # (action vars, player address vars, function params) so they don't
    # trigger an "unresolved variable" error.
    condition_vars: set[str] = set(action_var_names)
    condition_vars |= {pl.state_var for pl in annots.players}
    condition_vars |= {p.name for p in payoff_func.parameters}
    payoff_env = _build_payoff_env(
        payoff_func, param_indices, condition_var_names=condition_vars
    )

    # Extract paths with CondExpr conditions and PayoffExpr return values
    game_paths = _extract_game_paths(payoff_func, payoff_env, param_indices)

    # Build GameConfig
    game_config = GameConfigData(
        action_names=action_aliases,
        player_names=[pl.state_var for pl in annots.players],
        param_names=[p.symbol for p in annots.params],
    )

    # Build FuncReprData
    func_repr_data = FuncReprData(
        name=annots.payoff.func_name,
        modifiers=[],
        paths=game_paths,
        is_payable=False,
        game_config=game_config,
    )

    # Serialize to Lean term
    func_repr_lean = serialize_func_repr(func_repr_data)

    # Compute PayoffExpr trees per strategy profile (for correct Lean parenthesization)
    from eth_verif.cond_expr import find_payoff as _find_payoff

    payoff_expr_trees: dict[tuple[str, ...], tuple] = {}
    n_players = len(player_names)
    for profile in matrix:
        # Convert strategy profile to action bools
        action_bools = [strategy_map.get(s, False) for s in profile]
        player_payoffs = tuple(
            _find_payoff(game_paths, game_config, action_bools, pi)
            for pi in range(n_players)
        )
        payoff_expr_trees[profile] = player_payoffs

    return ExtractedGame(
        players=player_names,
        strategies=strategies,
        params=[p.symbol for p in annots.params],
        constraints=constraints,
        payoffs=matrix,
        func_repr_lean=func_repr_lean,
        strategy_map=strategy_map,
        payoff_expr_trees=payoff_expr_trees,
    )


def _extract_settlement_game(
    annots: GameAnnotations, contract: Contract, state_map: dict[str, str]
) -> ExtractedGame:
    """Settlement extraction path (Nouns-style auction contracts)."""
    if annots.settle is None:
        raise ValueError("Settlement mode requires a @verif settle annotation")

    # Find settlement function using _find_function (prefers concrete implementations)
    settle_func = _find_function(contract, annots.settle.func_name)
    if settle_func is None:
        raise ValueError(
            f"Settlement function '{annots.settle.func_name}' not found in contract"
        )

    payoffs, strategies, cont_params, cont_constraints, assumptions = (
        _build_matrix_from_settle(annots, contract, settle_func, state_map)
    )

    player_names = [p.name for p in annots.players]
    constraints = [c.expr for c in annots.constraints]

    return ExtractedGame(
        players=player_names,
        strategies=strategies,
        params=[p.symbol for p in annots.params],
        constraints=constraints,
        payoffs=payoffs,
        continuous_params=cont_params,
        continuous_constraints=cont_constraints,
        assumptions=assumptions,
    )
