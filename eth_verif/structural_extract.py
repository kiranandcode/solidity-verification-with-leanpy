"""Extract execution paths from Solidity contracts and serialize to Lean ContractRepr.

Generalizes the CFG DFS in slither_extract.py to collect ALL effects per path
(checks, state writes, transfers, internal calls), then serializes the full
contract representation as a Lean ``ContractModel.ContractRepr`` term.

Branch conditions and require checks are converted to typed CondExpr trees
(via ``cond_expr.expr_to_cond``) rather than raw strings.
"""

from __future__ import annotations

import re
import warnings
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from slither.slither import Slither
from slither.core.cfg.node import NodeType
from slither.core.declarations.contract import Contract
from slither.core.declarations.function import Function
from slither.slithir.operations import (
    HighLevelCall,
    InternalCall,
    LowLevelCall,
    Send,
    Transfer,
)

from eth_verif.errors import UnsupportedContractError
from eth_verif.annotations import GameAnnotations, parse_annotations
from eth_verif.cond_expr import (
    CondExprData,
    GameConfigData,
    PayoffExprData,
    serialize_cond_expr,
    serialize_payoff_expr,
    expr_to_cond,
)
from eth_verif.ir_env import build_ir_env, resolve_ir_var, update_env_for_node


# ---------------------------------------------------------------------------
# Data types for extracted paths
# ---------------------------------------------------------------------------


@dataclass
class EffectData:
    kind: str  # "check", "write", "transfer", "call"
    args: dict[str, Any] = field(default_factory=dict)


@dataclass
class ExecPathData:
    conditions: list[tuple[CondExprData, bool]]
    effects: list[EffectData]
    return_value: PayoffExprData | None = None


@dataclass
class FuncReprData:
    name: str
    modifiers: list[str]
    paths: list[ExecPathData]
    is_payable: bool
    game_config: GameConfigData | None = None
    is_view: bool = False


@dataclass
class ContractReprData:
    name: str
    functions: list[FuncReprData]
    solc_major: int
    solc_minor: int
    inherits_reentrancy_guard: bool
    guard_entry_value: int = 1
    guard_during_value: int = 2


# ---------------------------------------------------------------------------
# Symbolic expression resolution (delegates to shared ir_env)
# ---------------------------------------------------------------------------

# Alias for local use in effect extraction helpers.
_sym = resolve_ir_var


def _structural_ir_handler(ir: Any, lname: str, env: dict[str, str]) -> str | None:
    """Handle Member and function-call IRs for structural extraction."""
    from slither.slithir.operations import Member

    if isinstance(ir, Member):
        struct_name = resolve_ir_var(ir.variable_left, env)
        field_name = getattr(ir.variable_right, "name", str(ir.variable_right))
        return f"{struct_name}.{field_name}"
    if isinstance(ir, (InternalCall, HighLevelCall)):
        fname = getattr(ir, "function_name", None) or str(getattr(ir, "function", "?"))
        return f"{fname}()"
    return None


def _build_sym_env(func: Function) -> dict[str, str]:
    """Build mapping from IR temp names to expression strings."""
    return build_ir_env(func, extra_handler=_structural_ir_handler)


# ---------------------------------------------------------------------------
# Node effect extraction
# ---------------------------------------------------------------------------

_REQUIRE_RE = re.compile(r"require\(bool(?:,string)?\)\((.+)\)$")
_STRUCT_WRITE_RE = re.compile(r"^(\w+)\.(\w+)\s*=(?!=)\s*(.+)$")
_PLAIN_WRITE_RE = re.compile(r"^(\w+)\s*=(?!=)\s*(.+)$")


_MODIFIER_NAMES = {
    "nonReentrant", "whenNotPaused", "whenPaused", "onlyOwner",
    "initializer", "onlyProxy", "onlyDelegateCall",
}


def _try_parse_require_expr(node: Any) -> CondExprData | None:
    """Try to extract a parsed CondExpr from a require() call's condition.

    Slither's CallExpression for require() has the condition as the first
    argument in its arguments list.  We use the typed AST, not the string.
    """
    from slither.core.expressions.call_expression import CallExpression

    if node.expression is None:
        return None

    # Check if node is a require() call at the expression level
    if not isinstance(node.expression, CallExpression):
        return None

    called = node.expression.called
    called_str = str(called) if called else ""
    _REQUIRE_SIGNATURES = {"require(bool)", "require(bool,string)", "assert(bool)"}
    if called_str not in _REQUIRE_SIGNATURES:
        return None

    args = node.expression.arguments
    if not args:
        return None

    # First argument is the boolean condition
    return expr_to_cond(args[0])


def _extract_node_effects(
    node: Any, env: dict[str, str], skip_names: set[str] | None = None,
) -> list[EffectData]:
    """Extract effects from a single CFG node, resolving IR temp names."""
    if skip_names is None:
        skip_names = set()
    effects: list[EffectData] = []
    expr = str(node.expression) if node.expression else ""

    # Require checks — try parsed AST first, fall back to string parsing
    parsed_cond = _try_parse_require_expr(node)
    if parsed_cond is not None:
        effects.append(EffectData("check", {"condition": parsed_cond}))
    else:
        req_m = _REQUIRE_RE.match(expr)
        if req_m:
            inner = req_m.group(1)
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
            cond_str = inner[:comma_pos].strip() if comma_pos > 0 else inner.strip()
            # Create a CondExpr.var from the string as fallback
            effects.append(EffectData("check", {
                "condition": CondExprData("var", (cond_str,))
            }))

    # State writes: struct.field = value or var = value
    write_m = _STRUCT_WRITE_RE.match(expr)
    if write_m:
        effects.append(EffectData("write", {
            "field": f"{write_m.group(1)}.{write_m.group(2)}",
            "expr": write_m.group(3).strip(),
        }))
    else:
        plain_m = _PLAIN_WRITE_RE.match(expr)
        if plain_m:
            effects.append(EffectData("write", {
                "field": plain_m.group(1),
                "expr": plain_m.group(2).strip(),
            }))

    # IR-level: transfers and internal calls
    for ir in node.irs:
        if isinstance(ir, LowLevelCall) and ir.call_value is not None:
            dest = _sym(ir.destination, env)
            val = _sym(ir.call_value, env)
            effects.append(EffectData("transfer", {
                "recipient": dest, "amount": val, "kind": "eth",
            }))
        elif isinstance(ir, (Transfer, Send)):
            dest = _sym(ir.destination, env)
            raw_val = getattr(ir, "call_value", None)
            val = _sym(raw_val, env) if raw_val is not None else "0"
            effects.append(EffectData("transfer", {
                "recipient": dest, "amount": val, "kind": "eth",
            }))
        elif isinstance(ir, HighLevelCall):
            # Detect HighLevelCall with ETH value (e.g. addr.call{value: x}(""))
            call_val = getattr(ir, "call_value", None)
            if call_val is not None:
                dest = _sym(ir.destination, env)
                val = _sym(call_val, env)
                effects.append(EffectData("transfer", {
                    "recipient": dest, "amount": val, "kind": "eth",
                }))
            fname = ir.function_name if hasattr(ir, "function_name") else str(ir.function)
            if fname == "transferFrom" and len(ir.arguments) >= 3:
                dest = _sym(ir.arguments[1], env)
                effects.append(EffectData("transfer", {
                    "recipient": dest, "amount": "", "kind": "nft",
                }))
            elif fname == "burn":
                effects.append(EffectData("transfer", {
                    "recipient": "", "amount": "", "kind": "burn",
                }))
        elif isinstance(ir, InternalCall):
            fname = str(ir.function_name)
            if ("transfer" in fname.lower() or "send" in fname.lower()) and len(ir.arguments) >= 2:
                dest = _sym(ir.arguments[0], env)
                amt = _sym(ir.arguments[1], env)
                effects.append(EffectData("transfer", {
                    "recipient": dest, "amount": amt, "kind": "eth",
                }))
            elif (
                not fname.startswith("_safe")
                and fname not in _MODIFIER_NAMES
                and fname not in skip_names
            ):
                effects.append(EffectData("call", {"funcName": fname}))

    return effects


# ---------------------------------------------------------------------------
# CFG DFS — collect all execution paths
# ---------------------------------------------------------------------------


MAX_PATHS = 1024


def _extract_execution_paths(func: Function) -> list[ExecPathData]:
    """DFS through function CFG collecting execution paths with all effects.

    The symbolic env is built incrementally per-path so that merge-point
    patterns resolve correctly on each branch.
    """
    mod_names = {m.name for m in func.modifiers} | _MODIFIER_NAMES
    results: list[ExecPathData] = []

    def dfs(
        node: Any,
        conds: list[tuple[CondExprData, bool]],
        effects: list[EffectData],
        visited: frozenset[int],
        local_env: dict[str, str],
    ) -> None:
        if len(results) >= MAX_PATHS:
            raise ValueError(
                f"Exceeded {MAX_PATHS} execution paths in {func.name}; "
                f"CFG too complex for exhaustive path enumeration."
            )
        if node is None:
            if effects:
                results.append(ExecPathData(list(conds), list(effects)))
            return
        if node.node_id in visited:
            raise UnsupportedContractError(
                f"Loop detected in {func.name} (back-edge to node {node.node_id}). "
                f"Loops are not supported by the verifier."
            )
        # Reject unsupported node types
        if node.type in (
            getattr(NodeType, "IFLOOP", None),
            getattr(NodeType, "STARTLOOP", None),
            getattr(NodeType, "ENDLOOP", None),
        ):
            raise UnsupportedContractError(
                f"Loop node ({node.type.name}) in {func.name}. "
                f"Loops are not supported by the verifier."
            )
        if node.type in (
            getattr(NodeType, "ASSEMBLY", None),
            getattr(NodeType, "INLINE_ASM", None),
        ):
            raise UnsupportedContractError(
                f"Inline assembly in {func.name}. "
                f"Assembly is not supported by the verifier."
            )
        if node.type in (
            getattr(NodeType, "TRY", None),
            getattr(NodeType, "CATCH", None),
        ):
            raise UnsupportedContractError(
                f"Try/catch in {func.name}. "
                f"Try/catch is not supported by the verifier."
            )
        # Detect selfdestruct calls
        from slither.slithir.operations import SolidityCall
        for ir in node.irs:
            if isinstance(ir, SolidityCall):
                fname = str(getattr(ir.function, "name", ir.function))
                if "selfdestruct" in fname.lower():
                    raise UnsupportedContractError(
                        f"selfdestruct in {func.name}. "
                        f"selfdestruct is not supported by the verifier."
                    )
        visited = visited | {node.node_id}

        # Update env with this node's assignment IRs (path-local)
        local_env = update_env_for_node(
            node, local_env, extra_handler=_structural_ir_handler
        )

        new_effects = _extract_node_effects(node, local_env, mod_names)
        all_effects = effects + new_effects

        if not node.sons:
            if all_effects:
                results.append(ExecPathData(list(conds), all_effects))
            return

        if node.type == NodeType.IF and len(node.sons) >= 2:
            # Use Slither's typed Expression AST for the condition
            if node.expression is not None:
                cond = expr_to_cond(node.expression)
            else:
                cond = CondExprData("litBool", (True,))
            dfs(node.sons[0], conds + [(cond, True)], all_effects, visited, local_env)
            dfs(node.sons[1], conds + [(cond, False)], all_effects, visited, local_env)
        else:
            for son in node.sons:
                dfs(son, conds, all_effects, visited, local_env)

    dfs(func.entry_point, [], [], frozenset(), {})
    return results


# ---------------------------------------------------------------------------
# Slither init (reuse project detection from slither_extract)
# ---------------------------------------------------------------------------


def _init_slither(contract_path: str) -> Slither:
    from eth_verif.slither_extract import _init_slither as _real_init
    return _real_init(contract_path)


def _find_main_contract(sl: Slither) -> Contract:
    from eth_verif.slither_extract import _find_main_contract as _real_find
    return _real_find(sl)


# ---------------------------------------------------------------------------
# Contract-level extraction
# ---------------------------------------------------------------------------


def _get_modifiers(func: Function) -> list[str]:
    """Get modifier names for a function."""
    names: list[str] = []
    for mod in func.modifiers:
        names.append(mod.name)
    return names


def _get_solc_version(contract: Contract) -> tuple[int, int]:
    """Extract solc major.minor from the contract's compilation unit."""
    try:
        ver = contract.compilation_unit.compiler_version
        if ver and hasattr(ver, "version") and ver.version:
            parts = ver.version.split(".")
            if len(parts) >= 2:
                return int(parts[0]), int(parts[1])
    except (AttributeError, ValueError, IndexError) as exc:
        warnings.warn(
            f"Could not parse solc version for {contract.name}: {exc}; "
            f"defaulting to 0.8",
            stacklevel=2,
        )
    return 0, 8  # default to 0.8


def _inherits_reentrancy_guard(contract: Contract) -> bool:
    """Check if contract inherits from ReentrancyGuard."""
    for parent in contract.inheritance:
        if "ReentrancyGuard" in parent.name:
            return True
    return False


def _extract_contract_repr(
    contract: Contract, annots: GameAnnotations
) -> ContractReprData:
    """Extract full contract representation from Slither analysis."""
    solc_major, solc_minor = _get_solc_version(contract)
    has_guard = _inherits_reentrancy_guard(contract)

    funcs: list[FuncReprData] = []
    for func in contract.functions_declared:
        if not func.nodes:
            continue
        if func.is_constructor or func.name.startswith("slither"):
            continue

        modifiers = _get_modifiers(func)
        is_payable = func.payable
        is_view = getattr(func, "view", False) or getattr(func, "pure", False)

        try:
            paths = _extract_execution_paths(func)
        except UnsupportedContractError as e:
            # Per-function graceful failure: skip functions with unsupported constructs
            warnings.warn(
                f"Skipping function '{func.name}' for structural extraction: {e}",
                stacklevel=2,
            )
            continue

        funcs.append(FuncReprData(
            name=func.name,
            modifiers=modifiers,
            paths=paths,
            is_payable=is_payable,
            is_view=is_view,
        ))

    return ContractReprData(
        name=contract.name,
        functions=funcs,
        solc_major=solc_major,
        solc_minor=solc_minor,
        inherits_reentrancy_guard=has_guard,
    )


# ---------------------------------------------------------------------------
# Lean serialization
# ---------------------------------------------------------------------------


from eth_verif.cond_expr import _esc as _escape_lean_string


def _serialize_effect(e: EffectData) -> str:
    if e.kind == "check":
        cond = e.args["condition"]
        if isinstance(cond, CondExprData):
            return f"ContractModel.Effect.check ({serialize_cond_expr(cond)})"
        # Fallback for string condition (shouldn't happen in normal flow)
        return f'ContractModel.Effect.check (ContractModel.CondExpr.var "{_escape_lean_string(str(cond))}")'
    elif e.kind == "write":
        return (
            f'ContractModel.Effect.write "{_escape_lean_string(e.args["field"])}" '
            f'"{_escape_lean_string(e.args["expr"])}"'
        )
    elif e.kind == "transfer":
        kind_str = f".{e.args['kind']}"
        return (
            f'ContractModel.Effect.transfer "{_escape_lean_string(e.args["recipient"])}" '
            f'"{_escape_lean_string(e.args["amount"])}" {kind_str}'
        )
    elif e.kind == "call":
        return f'ContractModel.Effect.call "{_escape_lean_string(e.args["funcName"])}"'
    return 'ContractModel.Effect.check (ContractModel.CondExpr.var "unknown")'


def _serialize_path(p: ExecPathData) -> str:
    conds = ", ".join(
        f"({serialize_cond_expr(c)}, {'true' if b else 'false'})"
        for c, b in p.conditions
    )
    effects = ",\n            ".join(_serialize_effect(e) for e in p.effects)
    if p.return_value is not None:
        ret_str = f"(some ({serialize_payoff_expr(p.return_value)}))"
    else:
        ret_str = "none"
    return (
        f"ContractModel.ExecPath.mk\n"
        f"          [{conds}]\n"
        f"          [{effects}]\n"
        f"          {ret_str}"
    )


def _serialize_game_config(gc: GameConfigData) -> str:
    """Serialize a GameConfigData to a Lean GameConfig term."""
    actions = ", ".join(f'"{a}"' for a in gc.action_names)
    players = ", ".join(f'"{p}"' for p in gc.player_names)
    params = ", ".join(f'"{p}"' for p in gc.param_names)
    return f"⟨[{actions}], [{players}], [{params}]⟩"


def _serialize_func(f: FuncReprData) -> str:
    mods = ", ".join(f'"{m}"' for m in f.modifiers)
    paths = ",\n        ".join(_serialize_path(p) for p in f.paths)
    payable = "true" if f.is_payable else "false"
    if f.game_config is not None:
        gc_str = f"(some {_serialize_game_config(f.game_config)})"
    else:
        gc_str = "none"
    return (
        f'  ContractModel.FuncRepr.mk "{f.name}" [{mods}] [\n'
        f"        {paths}] {payable} {gc_str}"
    )


def serialize_func_repr(f: FuncReprData) -> str:
    """Serialize a single FuncReprData to a Lean FuncRepr term string."""
    return _serialize_func(f).strip()


def serialize_contract_repr(c: ContractReprData) -> str:
    """Serialize a ContractReprData to a Lean ContractModel.ContractRepr term."""
    funcs = ",\n".join(_serialize_func(f) for f in c.functions)
    guard_str = "true" if c.inherits_reentrancy_guard else "false"
    return (
        f'ContractModel.ContractRepr.mk "{c.name}" [\n'
        f"{funcs}]\n"
        f"  {c.solc_major} {c.solc_minor} {guard_str} "
        f"{c.guard_entry_value} {c.guard_during_value}"
    )


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def extract_structural_context(
    contract_path: str,
) -> tuple[ContractReprData, str]:
    """Extract contract representation and serialize to Lean term string.

    Returns (repr_data, lean_term_string).
    """
    with open(contract_path, encoding="utf-8") as f:
        source = f.read()

    annots = parse_annotations(source)
    sl = _init_slither(contract_path)
    contract = _find_main_contract(sl)

    repr_data = _extract_contract_repr(contract, annots)
    lean_str = serialize_contract_repr(repr_data)
    return repr_data, lean_str
