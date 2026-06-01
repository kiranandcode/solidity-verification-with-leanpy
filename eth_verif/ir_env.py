"""Shared IR symbolization logic for Slither-based extraction.

Both slither_extract (game-theoretic) and structural_extract (path-based)
need to resolve IR temporaries to symbolic expression strings.  This module
provides the shared primitives so the logic lives in one place.
"""

from __future__ import annotations

from typing import Any, Callable

from slither.core.declarations.function import Function
from slither.slithir.operations import Assignment, Binary, BinaryType, TypeConversion
from slither.slithir.variables import Constant

BIN_OP_STR = {
    BinaryType.ADDITION: "+",
    BinaryType.SUBTRACTION: "-",
    BinaryType.MULTIPLICATION: "*",
    BinaryType.DIVISION: "/",
    BinaryType.MODULO: "%",
    BinaryType.POWER: "**",
}


def resolve_ir_var(
    var: Any, env: dict[str, str], state_map: dict[str, str] | None = None
) -> str:
    """Resolve an IR variable to its symbolic expression string."""
    if isinstance(var, Constant):
        return str(var.value)
    name = getattr(var, "name", None) or str(var)
    if state_map and name in state_map:
        return state_map[name]
    return env.get(name, name)


# Type for extra IR handlers: (ir, lname, env) -> expression string or None
IrHandler = Callable[[Any, str, dict[str, str]], str | None]


def build_ir_env(
    func: Function,
    state_map: dict[str, str] | None = None,
    extra_handler: IrHandler | None = None,
) -> dict[str, str]:
    """Build mapping from IR temp names to symbolic expression strings.

    Handles Binary, Assignment, TypeConversion.  If *extra_handler* is given,
    it is called for any IR that doesn't match the core three; it should
    return the expression string or ``None`` to skip.
    """
    env: dict[str, str] = {}
    for node in func.nodes:
        for ir in node.irs:
            lname = getattr(getattr(ir, "lvalue", None), "name", None)
            if lname is None:
                continue
            if isinstance(ir, Binary) and ir.type in BIN_OP_STR:
                left = resolve_ir_var(ir.variable_left, env, state_map)
                right = resolve_ir_var(ir.variable_right, env, state_map)
                op = BIN_OP_STR[ir.type]
                env[lname] = f"({left} {op} {right})"
            elif isinstance(ir, Assignment):
                env[lname] = resolve_ir_var(ir.rvalue, env, state_map)
            elif isinstance(ir, TypeConversion):
                env[lname] = resolve_ir_var(ir.variable, env, state_map)
            elif extra_handler is not None:
                result = extra_handler(ir, lname, env)
                if result is not None:
                    env[lname] = result
    return env


def update_env_for_node(
    node: Any,
    env: dict[str, str],
    state_map: dict[str, str] | None = None,
    extra_handler: IrHandler | None = None,
) -> dict[str, str]:
    """Process a single CFG node's IRs and return an updated env.

    Returns the original *env* object (same identity) when the node contains
    no relevant assignment-like IRs, avoiding an unnecessary copy.
    """
    updated: dict[str, str] | None = None  # lazy copy
    for ir in node.irs:
        lname = getattr(getattr(ir, "lvalue", None), "name", None)
        if lname is None:
            continue
        e = updated if updated is not None else env
        if isinstance(ir, Binary) and ir.type in BIN_OP_STR:
            if updated is None:
                updated = dict(env)
                e = updated
            left = resolve_ir_var(ir.variable_left, e, state_map)
            right = resolve_ir_var(ir.variable_right, e, state_map)
            op = BIN_OP_STR[ir.type]
            updated[lname] = f"({left} {op} {right})"
        elif isinstance(ir, Assignment):
            if updated is None:
                updated = dict(env)
                e = updated
            updated[lname] = resolve_ir_var(ir.rvalue, e, state_map)
        elif isinstance(ir, TypeConversion):
            if updated is None:
                updated = dict(env)
                e = updated
            updated[lname] = resolve_ir_var(ir.variable, e, state_map)
        elif extra_handler is not None:
            result = extra_handler(ir, lname, e)
            if result is not None:
                if updated is None:
                    updated = dict(env)
                updated[lname] = result
    return updated if updated is not None else env
