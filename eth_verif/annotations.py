"""Parse ``// @verif`` annotations from Solidity source files.

Annotation syntax (NatSpec-safe — ``solc`` ignores unknown tags):

    // @verif player alice = _alice
    // @verif constraint s > 0
    // @verif param s              (attaches to next state variable)
    // @verif action cooperate=false defect=true  (attaches to next bool var)
    // @verif payoff(alice, bob)   (attaches to next function)

Multi-function (settlement) annotations for continuous-value contracts:

    // @verif action_fn bid = createBid
    // @verif settle _settleAuction
    // @verif value nounNFT = v
"""

from __future__ import annotations

import re
import warnings
from dataclasses import dataclass, field


# ---------------------------------------------------------------------------
# Data types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ParamAnnotation:
    symbol: str  # "s"
    var_name: str  # "_stakeWei" (from next declaration)
    line_no: int


@dataclass(frozen=True)
class ActionAnnotation:
    var_name: str  # "_aliceAction"
    strategy_map: dict[str, bool]  # {"cooperate": False, "defect": True}  # NOTE: mutable; treat as immutable
    line_no: int


@dataclass(frozen=True)
class PlayerAnnotation:
    name: str  # "alice"
    state_var: str  # "_alice"
    line_no: int


@dataclass(frozen=True)
class ConstraintAnnotation:
    expr: str  # "s > 0"
    line_no: int


@dataclass(frozen=True)
class PayoffAnnotation:
    func_name: str  # "_entitlement"
    player_args: list[str]  # ["alice", "bob"]  # NOTE: mutable; treat as immutable
    line_no: int


@dataclass(frozen=True)
class CheckAnnotation:
    property_name: str  # "strict_dominance"
    args: list[str]  # ["cooperate", "alice"]  # NOTE: mutable; treat as immutable
    line_no: int
    tactic: str | None = None  # optional override tactic


@dataclass(frozen=True)
class ActionFnAnnotation:
    """Action defined by calling a function (continuous-value contracts).

    ``// @verif action_fn bid = createBid``
    """

    strategy_name: str  # "bid"
    func_name: str  # "createBid"
    line_no: int


@dataclass(frozen=True)
class SettleAnnotation:
    """Settlement function where value transfers determine payoffs.

    ``// @verif settle _settleAuction``
    """

    func_name: str  # "_settleAuction"
    line_no: int


@dataclass(frozen=True)
class ValueAnnotation:
    """Symbolic name for an NFT/token whose value is a declared param.

    ``// @verif value nounNFT = v``          (common value for all players)
    ``// @verif value nounNFT bidder1 = v1`` (per-player value)
    """

    token_name: str  # "nounNFT"
    param_symbol: str  # "v"
    line_no: int
    player_name: str | None = None  # None = common, else per-player


@dataclass(frozen=True)
class AssumeAnnotation:
    """Explicit modelling assumption (not derived from contract).

    ``// @verif assume a <= v``
    """

    expr: str  # "a <= v"
    line_no: int


@dataclass(frozen=True)
class PropertyAnnotation:
    """User-defined logical property verified against extracted constraints.

    ``// @verif property revenue_bound: amount >= r``
    """

    name: str  # "revenue_bound"
    proposition: str  # "amount >= r"
    line_no: int


@dataclass(frozen=True)
class StructuralAnnotation:
    """Structural property verified via path-aware predicates in Lean.

    ``// @verif structural reentrancy_protected: createBid, settleAuction``
    ``// @verif structural overflow_safe``
    """

    check_type: str  # "reentrancy_protected"
    args: list[str]  # ["createBid", "settleAuction"] or []  # NOTE: mutable; treat as immutable
    line_no: int


@dataclass
class GameAnnotations:
    params: list[ParamAnnotation] = field(default_factory=list)
    actions: list[ActionAnnotation] = field(default_factory=list)
    players: list[PlayerAnnotation] = field(default_factory=list)
    constraints: list[ConstraintAnnotation] = field(default_factory=list)
    payoff: PayoffAnnotation | None = None
    checks: list[CheckAnnotation] = field(default_factory=list)
    # Settlement-based (continuous-value) annotations
    action_fns: list[ActionFnAnnotation] = field(default_factory=list)
    settle: SettleAnnotation | None = None
    values: list[ValueAnnotation] = field(default_factory=list)
    assumes: list[AssumeAnnotation] = field(default_factory=list)
    properties: list[PropertyAnnotation] = field(default_factory=list)
    structurals: list[StructuralAnnotation] = field(default_factory=list)

    @property
    def is_settlement_mode(self) -> bool:
        """True if using action_fn + settle annotations (continuous-value)."""
        return len(self.action_fns) > 0 or self.settle is not None


class AnnotationError(Exception):
    """Raised when annotations are missing or inconsistent."""

    def __init__(self, errors: list[str]) -> None:
        self.errors = errors
        super().__init__("\n".join(errors))


# ---------------------------------------------------------------------------
# Regex helpers
# ---------------------------------------------------------------------------

_VERIF_RE = re.compile(r"^\s*//\s*@verif\s+(.+)$")

# Directive patterns
_PLAYER_RE = re.compile(r"^player\s+(\w+)\s*=\s*(\w+)$")
_CONSTRAINT_RE = re.compile(r"^constraint\s+(.+)$")
_PARAM_RE = re.compile(r"^param\s+(\w+)$")
_ACTION_RE = re.compile(r"^action\s+(.+)$")
_PAYOFF_RE = re.compile(r"^payoff\s*\(([^)]+)\)$")
_CHECK_RE = re.compile(r"^check\s+(\w+)\(([^)]*)\)(?:\s*\|\s*(.+))?$")
# Settlement-based (continuous-value) annotations
_ACTION_FN_RE = re.compile(r"^action_fn\s+(\w+)\s*=\s*(\w+)$")
_SETTLE_RE = re.compile(r"^settle\s+(\w+)$")
_VALUE_RE = re.compile(r"^value\s+(\w+)(?:\s+(\w+))?\s*=\s*(\w+)$")
_ASSUME_RE = re.compile(r"^assume\s+(.+)$")
_PROPERTY_RE = re.compile(r"^property\s+(\w+)\s*:\s*(.+)$")
_STRUCTURAL_RE = re.compile(r"^structural\s+(\w+)(?:\s*:\s*(.+))?$")

_KNOWN_DIRECTIVES = (
    "player", "constraint", "param", "action", "payoff", "check",
    "action_fn", "settle", "value", "assume", "property", "structural",
)

# Declaration extractors (for attaching param/action/payoff to next decl)
_FUNC_DECL_RE = re.compile(r"function\s+(\w+)\s*\(")

# Solidity keywords that can appear before a variable name in declarations
_SOLIDITY_DECL_KEYWORDS = frozenset({
    # Visibility
    "public", "private", "internal", "external",
    # Mutability
    "constant", "immutable", "override", "virtual",
    # Data location
    "memory", "storage", "calldata",
    # Primitive types
    "uint", "uint8", "uint16", "uint32", "uint64", "uint128", "uint256",
    "int", "int8", "int16", "int32", "int64", "int128", "int256",
    "bool", "address", "string", "bytes", "payable",
    "bytes1", "bytes2", "bytes4", "bytes8", "bytes16", "bytes32",
    # Complex type keywords
    "mapping", "returns",
})


def _extract_var_name(line: str) -> str | None:
    """Extract the variable name from a Solidity state variable declaration.

    Finds the first ``=`` (excluding ``=>`` and ``==``) or ``;``, then returns
    the last identifier in the prefix that is not a Solidity keyword or type.
    Strips balanced parentheses (mapping types) and brackets (arrays) first.
    """
    cut = len(line)
    for i, ch in enumerate(line):
        if ch == ";":
            cut = i
            break
        if ch == "=" and (i + 1 >= len(line) or line[i + 1] not in (">", "=")):
            cut = i
            break

    prefix = line[:cut]
    # Remove balanced parentheses (mapping types) and brackets (array sizes)
    # Iterate to handle nested parens like mapping(address => mapping(address => uint256))
    clean = prefix
    prev = None
    while prev != clean:
        prev = clean
        clean = re.sub(r"\([^()]*\)", " ", clean)
    clean = re.sub(r"\[[^\]]*\]", " ", clean)
    tokens = re.findall(r"\b([a-zA-Z_]\w*)\b", clean)

    # Return the last token that is not a Solidity keyword
    for tok in reversed(tokens):
        if tok not in _SOLIDITY_DECL_KEYWORDS:
            return tok
    return None


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------


def parse_annotations(source: str) -> GameAnnotations:
    """Parse all ``// @verif`` annotations from Solidity source text."""
    lines = source.splitlines()
    annots = GameAnnotations()

    # Pending directives that attach to the next declaration
    pending_params: list[tuple[str, int]] = []  # (symbol, line_no)
    pending_actions: list[tuple[dict[str, bool], int]] = []  # (strategy_map, line_no)
    pending_payoff: tuple[list[str], int] | None = None  # (player_args, line_no)

    for idx, line in enumerate(lines):
        line_no = idx + 1
        m = _VERIF_RE.match(line)
        if not m:
            # If there are pending annotations, try to attach them
            stripped = line.strip()
            if stripped and not stripped.startswith("//"):
                if pending_params:
                    var_name = _extract_var_name(stripped)
                    if var_name is None:
                        warnings.warn(
                            f"Could not extract variable name from declaration "
                            f"at line {line_no}; using '?' sentinel",
                            stacklevel=2,
                        )
                    for sym, pline in pending_params:
                        annots.params.append(
                            ParamAnnotation(
                                symbol=sym, var_name=var_name or "?", line_no=pline
                            )
                        )
                    pending_params.clear()

                if pending_actions:
                    var_name = _extract_var_name(stripped)
                    if var_name is None:
                        warnings.warn(
                            f"Could not extract variable name from declaration "
                            f"at line {line_no}; using '?' sentinel",
                            stacklevel=2,
                        )
                    for smap, aline in pending_actions:
                        annots.actions.append(
                            ActionAnnotation(
                                var_name=var_name or "?",
                                strategy_map=smap,
                                line_no=aline,
                            )
                        )
                    pending_actions.clear()

                if pending_payoff is not None:
                    func_name = None
                    fm = _FUNC_DECL_RE.search(stripped)
                    if fm:
                        func_name = fm.group(1)
                    if annots.payoff is not None:
                        warnings.warn(
                            f"@verif payoff at line {pending_payoff[1]} overwrites "
                            f"previous payoff annotation (line {annots.payoff.line_no})",
                            stacklevel=2,
                        )
                    annots.payoff = PayoffAnnotation(
                        func_name=func_name or "?",
                        player_args=pending_payoff[0],
                        line_no=pending_payoff[1],
                    )
                    pending_payoff = None
            continue

        directive = m.group(1).strip()

        # Free-standing directives
        pm = _PLAYER_RE.match(directive)
        if pm:
            annots.players.append(
                PlayerAnnotation(
                    name=pm.group(1), state_var=pm.group(2), line_no=line_no
                )
            )
            continue

        cm = _CONSTRAINT_RE.match(directive)
        if cm:
            annots.constraints.append(
                ConstraintAnnotation(expr=cm.group(1).strip(), line_no=line_no)
            )
            continue

        # Attach-to-next directives
        prm = _PARAM_RE.match(directive)
        if prm:
            pending_params.append((prm.group(1), line_no))
            continue

        am = _ACTION_RE.match(directive)
        if am:
            raw = am.group(1).strip()
            strategy_map: dict[str, bool] = {}
            for name, val in re.findall(r'(\w+)\s*=\s*(\w+)', raw):
                if val.lower() not in ("true", "false"):
                    warnings.warn(
                        f"@verif action: value {val!r} for strategy {name!r} "
                        f"is not 'true' or 'false' (line {line_no})",
                        stacklevel=2,
                    )
                strategy_map[name] = val.lower() == "true"
            if not strategy_map:
                warnings.warn(
                    f"@verif action at line {line_no}: no strategy=bool pairs found in {raw!r}",
                    stacklevel=2,
                )
            pending_actions.append((strategy_map, line_no))
            continue

        pym = _PAYOFF_RE.match(directive)
        if pym:
            player_args = [a.strip() for a in pym.group(1).split(",")]
            pending_payoff = (player_args, line_no)
            continue

        # Free-standing: check property_name(arg1, arg2, ...)
        chm = _CHECK_RE.match(directive)
        if chm:
            prop_name = chm.group(1)
            raw_args = chm.group(2).strip()
            args = [a.strip() for a in raw_args.split(",") if a.strip()]
            tactic = chm.group(3).strip() if chm.group(3) else None
            annots.checks.append(
                CheckAnnotation(
                    property_name=prop_name, args=args,
                    line_no=line_no, tactic=tactic,
                )
            )
            continue

        # Free-standing: action_fn strategy_name = func_name
        afm = _ACTION_FN_RE.match(directive)
        if afm:
            annots.action_fns.append(
                ActionFnAnnotation(
                    strategy_name=afm.group(1),
                    func_name=afm.group(2),
                    line_no=line_no,
                )
            )
            continue

        # Free-standing: settle func_name
        stm = _SETTLE_RE.match(directive)
        if stm:
            if annots.settle is not None:
                warnings.warn(
                    f"@verif settle at line {line_no} overwrites "
                    f"previous settle annotation (line {annots.settle.line_no})",
                    stacklevel=2,
                )
            annots.settle = SettleAnnotation(
                func_name=stm.group(1), line_no=line_no
            )
            continue

        # Free-standing: value token_name [player_name] = param_symbol
        vlm = _VALUE_RE.match(directive)
        if vlm:
            annots.values.append(
                ValueAnnotation(
                    token_name=vlm.group(1),
                    param_symbol=vlm.group(3),
                    line_no=line_no,
                    player_name=vlm.group(2),
                )
            )
            continue

        # Free-standing: assume expr
        asm = _ASSUME_RE.match(directive)
        if asm:
            annots.assumes.append(
                AssumeAnnotation(expr=asm.group(1).strip(), line_no=line_no)
            )
            continue

        # Free-standing: property name: proposition
        prp = _PROPERTY_RE.match(directive)
        if prp:
            annots.properties.append(
                PropertyAnnotation(
                    name=prp.group(1),
                    proposition=prp.group(2).strip(),
                    line_no=line_no,
                )
            )
            continue

        # Free-standing: structural check_type[: arg1, arg2, ...]
        strl = _STRUCTURAL_RE.match(directive)
        if strl:
            raw_args = strl.group(2)
            args = (
                [a.strip() for a in raw_args.split(",") if a.strip()]
                if raw_args
                else []
            )
            annots.structurals.append(
                StructuralAnnotation(
                    check_type=strl.group(1),
                    args=args,
                    line_no=line_no,
                )
            )
            continue

        # 1.2: Unrecognized @verif directive (skip prose headers with em-dash)
        if "—" not in directive and "–" not in directive:
            warnings.warn(
                f"Unrecognized @verif directive at line {line_no}: {directive!r}. "
                f"Known directives: {', '.join(_KNOWN_DIRECTIVES)}",
                stacklevel=2,
            )

    # 1.1: Warn on pending annotations that were never attached
    if pending_params:
        warnings.warn(
            f"@verif param annotation(s) at line(s) "
            f"{', '.join(str(ln) for _, ln in pending_params)} "
            f"were never attached to a declaration (EOF reached)",
            stacklevel=2,
        )
    if pending_actions:
        warnings.warn(
            f"@verif action annotation(s) at line(s) "
            f"{', '.join(str(ln) for _, ln in pending_actions)} "
            f"were never attached to a declaration (EOF reached)",
            stacklevel=2,
        )
    if pending_payoff is not None:
        warnings.warn(
            f"@verif payoff annotation at line {pending_payoff[1]} "
            f"was never attached to a function declaration (EOF reached)",
            stacklevel=2,
        )

    return annots


# ---------------------------------------------------------------------------
# Validator
# ---------------------------------------------------------------------------


_FORMULA_KEYWORDS = frozenset({
    "max", "min", "true", "false", "forall", "exists",
    "not", "and", "or", "ite", "if", "then", "else",
})


def validate_annotations(annots: GameAnnotations) -> list[str]:
    """Return error strings for missing or inconsistent annotations."""
    errors: list[str] = []

    # Property mode: settlement + properties/structurals replaces game model
    has_properties = len(annots.properties) > 0 or len(annots.structurals) > 0
    has_settle = len(annots.action_fns) > 0 or annots.settle is not None
    has_bool = len(annots.actions) > 0 or annots.payoff is not None
    property_mode = has_properties and has_settle

    if property_mode:
        # Property mode: relaxed requirements (no players/checks/values needed)
        has_arithmetic = len(annots.properties) > 0
        if has_arithmetic:
            if len(annots.params) < 1:
                errors.append("No @verif param annotations found")
            if len(annots.constraints) < 1:
                errors.append("No @verif constraint annotations found")
        if not annots.action_fns:
            errors.append("Property mode requires at least one @verif action_fn annotation")

        # No duplicate param symbols
        symbols = [p.symbol for p in annots.params]
        seen: set[str] = set()
        for s in symbols:
            if s in seen:
                errors.append(f"Duplicate param symbol: {s}")
            seen.add(s)

        # Symbols in constraints must be declared params
        if annots.params:
            declared_syms = {p.symbol for p in annots.params}
            for c in annots.constraints:
                tokens = re.findall(r"[a-zA-Z_]\w*", c.expr)
                for tok in tokens:
                    if tok not in declared_syms and tok not in _FORMULA_KEYWORDS:
                        errors.append(
                            f"Constraint '{c.expr}' references undeclared symbol '{tok}' "
                            f"(line {c.line_no})"
                        )

        # Property names must be unique
        prop_names: set[str] = set()
        for p in annots.properties:
            if p.name in prop_names:
                errors.append(f"Duplicate property name: {p.name} (line {p.line_no})")
            prop_names.add(p.name)

        return errors

    # Common requirements for game modes
    if len(annots.players) < 2:
        errors.append(
            f"Expected at least 2 @verif player annotations, found {len(annots.players)}"
        )
    if len(annots.params) < 1:
        errors.append("No @verif param annotations found")
    if len(annots.constraints) < 1:
        errors.append("No @verif constraint annotations found")

    # Determine mode: settlement (action_fn + settle) vs bool-action (action + payoff)
    if has_bool and has_settle:
        errors.append(
            "Cannot mix bool-action annotations (action/payoff) with "
            "settlement annotations (action_fn/settle). Use one mode."
        )
    elif has_settle:
        # Settlement mode validation (game-model based)
        if not annots.action_fns:
            errors.append("Settlement mode requires at least one @verif action_fn annotation")
        if annots.settle is None:
            errors.append("Settlement mode requires a @verif settle annotation")

        # Value annotations must reference declared params
        declared_syms = {p.symbol for p in annots.params}
        for v in annots.values:
            if v.param_symbol not in declared_syms:
                errors.append(
                    f"Value annotation '{v.token_name} = {v.param_symbol}' references "
                    f"undeclared param '{v.param_symbol}' (line {v.line_no})"
                )

        # Per-player value validation
        if annots.values:
            token_groups: dict[str, list[ValueAnnotation]] = {}
            for v in annots.values:
                token_groups.setdefault(v.token_name, []).append(v)
            player_name_set = {p.name for p in annots.players}
            for token, vals in token_groups.items():
                has_common = any(v.player_name is None for v in vals)
                has_per_player = any(v.player_name is not None for v in vals)
                if has_common and has_per_player:
                    errors.append(
                        f"Token '{token}' has both common and per-player value annotations"
                    )
                if has_per_player:
                    annotated_players = {
                        v.player_name for v in vals if v.player_name is not None
                    }
                    for pname in annotated_players:
                        if pname not in player_name_set:
                            errors.append(
                                f"Per-player value for '{token}' references "
                                f"undeclared player '{pname}'"
                            )
                    missing = player_name_set - annotated_players
                    if missing:
                        errors.append(
                            f"Per-player value for '{token}' missing players: "
                            f"{', '.join(sorted(missing))}"
                        )
    else:
        # Bool-action mode validation (original)
        if annots.payoff is None:
            errors.append("Missing @verif payoff(...) annotation")
        if len(annots.actions) < 2:
            errors.append(
                f"Expected at least 2 @verif action annotations, found {len(annots.actions)}"
            )

        # Action count must equal player count (one action var per player)
        if len(annots.actions) >= 2 and len(annots.players) >= 2:
            if len(annots.actions) != len(annots.players):
                errors.append(
                    f"Number of action annotations ({len(annots.actions)}) "
                    f"must equal number of players ({len(annots.players)})"
                )

        # All actions must have the same strategy names
        if len(annots.actions) >= 2:
            ref_strategies = set(annots.actions[0].strategy_map.keys())
            for i, act in enumerate(annots.actions[1:], 1):
                si = set(act.strategy_map.keys())
                if si != ref_strategies:
                    errors.append(
                        f"Action annotation {i} has different strategy names: "
                        f"{si} vs {ref_strategies}"
                    )

        # Player names in payoff(...) must match declared players
        if annots.payoff and len(annots.players) >= 2:
            declared = {p.name for p in annots.players}
            referenced = set(annots.payoff.player_args)
            if referenced != declared:
                errors.append(
                    f"payoff references players {referenced} but declared players are {declared}"
                )

    # Assume annotation symbols must be declared params or known continuous vars
    # (continuous vars like 'a' may not be declared params — they're introduced by
    # extraction, so we only validate that at least one token is a declared param)
    if annots.assumes and annots.params:
        declared_syms = {p.symbol for p in annots.params}
        for a in annots.assumes:
            tokens = re.findall(r"[a-zA-Z_]\w*", a.expr)
            has_known = any(t in declared_syms for t in tokens)
            if not has_known:
                errors.append(
                    f"Assume '{a.expr}' references no declared params "
                    f"(line {a.line_no})"
                )

    # No duplicate param symbols
    symbols = [p.symbol for p in annots.params]
    seen: set[str] = set()
    for s in symbols:
        if s in seen:
            errors.append(f"Duplicate param symbol: {s}")
        seen.add(s)

    # Symbols in constraints must be declared params
    if annots.params:
        declared_syms = {p.symbol for p in annots.params}
        for c in annots.constraints:
            tokens = re.findall(r"[a-zA-Z_]\w*", c.expr)
            for tok in tokens:
                if tok not in declared_syms and tok not in _FORMULA_KEYWORDS:
                    errors.append(
                        f"Constraint '{c.expr}' references undeclared symbol '{tok}' "
                        f"(line {c.line_no})"
                    )

    # Check annotations (not required if game-mode properties exist)
    if not annots.checks and not annots.properties:
        errors.append("No @verif check annotations found")

    # Lazy import to avoid circular dependency
    from eth_verif.properties import REGISTRY

    # Strategy names from whichever mode is active
    strategy_names: set[str] = set()
    if annots.is_settlement_mode:
        strategy_names = {af.strategy_name for af in annots.action_fns}
        # "pass" is always implicit as the non-action strategy
        strategy_names.add("pass")
    elif len(annots.actions) >= 1:
        strategy_names = set(annots.actions[0].strategy_map.keys())
    player_names = {p.name for p in annots.players}

    for check in annots.checks:
        if check.property_name not in REGISTRY:
            errors.append(
                f"Unknown property '{check.property_name}' in @verif check "
                f"(line {check.line_no}). "
                f"Available: {', '.join(sorted(REGISTRY))}"
            )
        for arg in check.args:
            if arg not in strategy_names and arg not in player_names:
                errors.append(
                    f"Check argument '{arg}' is not a declared strategy or player "
                    f"(line {check.line_no})"
                )

    return errors
