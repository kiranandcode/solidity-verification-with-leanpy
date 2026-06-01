"""Convert Slither's typed Expression AST to CondExprData.

Slither parses Solidity expressions into a typed AST (BinaryOperation,
UnaryOperation, Identifier, Literal, MemberAccess, IndexAccess,
CallExpression, TypeConversion).  This module converts that AST into
CondExprData — a simplified, serializable tree that maps directly to
the Lean ``CondExpr`` inductive type.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from typing import Any

from eth_verif.errors import UnsupportedContractError


@dataclass(frozen=True)
class CondExprData:
    """Mirrors the Lean CondExpr inductive type."""

    kind: str  # "var", "litBool", "litInt", "litStr", "member", "index",
    # "not", "and", "or", "eq", "neq", "lt", "le", "gt", "ge",
    # "add", "sub", "mul", "div", "call", "typeConv"
    args: tuple  # varies by kind


@dataclass(frozen=True)
class PayoffExprData:
    """Mirrors the Lean PayoffExpr inductive type."""

    kind: str  # "param", "lit", "add", "sub", "mul", "div"
    args: tuple


@dataclass(frozen=True)
class GameConfigData:
    """Mirrors the Lean GameConfig structure."""

    action_names: list[str]  # ["aD", "bD"]
    player_names: list[str]  # ["_alice", "_bob"]
    param_names: list[str]  # ["s", "b"]


# ---------------------------------------------------------------------------
# Slither Expression → CondExprData
# ---------------------------------------------------------------------------

# Map Slither BinaryOperationType enum values to CondExpr kind strings.
_BINARY_OP_MAP: dict[int, str] = {}

_BINARY_OP_MAP_INITIALIZED = False


def _init_binary_op_map() -> None:
    """Lazily initialize the binary op map from Slither's enums."""
    global _BINARY_OP_MAP_INITIALIZED
    if _BINARY_OP_MAP_INITIALIZED:
        return
    try:
        from slither.core.expressions.binary_operation import BinaryOperationType

        _BINARY_OP_MAP.update(
            {
                BinaryOperationType.ANDAND: "and",
                BinaryOperationType.OROR: "or",
                BinaryOperationType.EQUAL: "eq",
                BinaryOperationType.NOT_EQUAL: "neq",
                BinaryOperationType.LESS: "lt",
                BinaryOperationType.LESS_EQUAL: "le",
                BinaryOperationType.GREATER: "gt",
                BinaryOperationType.GREATER_EQUAL: "ge",
                BinaryOperationType.ADDITION: "add",
                BinaryOperationType.SUBTRACTION: "sub",
                BinaryOperationType.MULTIPLICATION: "mul",
                BinaryOperationType.DIVISION: "div",
            }
        )
    except ImportError:
        pass
    _BINARY_OP_MAP_INITIALIZED = True


def expr_to_cond(expr: Any) -> CondExprData:
    """Convert a Slither Expression AST node to CondExprData.

    Uses Slither's TYPED IR — does NOT parse from ``str(expr)``.
    """
    _init_binary_op_map()

    # Lazy imports to avoid import-time dependency on slither
    from slither.core.expressions.binary_operation import BinaryOperation
    from slither.core.expressions.unary_operation import (
        UnaryOperation,
        UnaryOperationType,
    )
    from slither.core.expressions.identifier import Identifier
    from slither.core.expressions.literal import Literal
    from slither.core.expressions.member_access import MemberAccess
    from slither.core.expressions.index_access import IndexAccess
    from slither.core.expressions.call_expression import CallExpression
    from slither.core.expressions.type_conversion import TypeConversion

    if isinstance(expr, BinaryOperation):
        left = expr_to_cond(expr.expression_left)
        right = expr_to_cond(expr.expression_right)
        kind = _BINARY_OP_MAP.get(expr.type)
        if kind is not None:
            return CondExprData(kind, (left, right))
        # Strict mode: reject unsupported operators
        if not os.environ.get("ETHEREUM_VERIF_LENIENT"):
            raise UnsupportedContractError(
                f"Unsupported binary operator '{expr.type}' in expression: {expr}. "
                f"Use --lenient to fall back to opaque variable."
            )
        import warnings
        warnings.warn(f"Unsupported binary operator '{expr.type}': treating as opaque var")
        return CondExprData("var", (str(expr),))

    if isinstance(expr, UnaryOperation):
        if expr.type == UnaryOperationType.BANG:
            return CondExprData("not", (expr_to_cond(expr.expression),))
        # Strict mode: reject unsupported unary operators
        if not os.environ.get("ETHEREUM_VERIF_LENIENT"):
            raise UnsupportedContractError(
                f"Unsupported unary operator '{expr.type}' in expression: {expr}. "
                f"Use --lenient to fall back to opaque variable."
            )
        import warnings
        warnings.warn(f"Unsupported unary operator '{expr.type}': treating as opaque var")
        return CondExprData("var", (str(expr),))

    if isinstance(expr, Identifier):
        name = getattr(expr.value, "name", str(expr.value))
        return CondExprData("var", (name,))

    if isinstance(expr, Literal):
        type_str = str(expr.type) if expr.type else ""
        if type_str == "bool":
            return CondExprData("litBool", (str(expr.value).lower() == "true",))
        # Try to parse as integer
        try:
            val = int(str(expr.value), 0)
            return CondExprData("litInt", (val,))
        except (ValueError, TypeError):
            pass
        # String/address literal
        return CondExprData("litStr", (str(expr.value),))

    if isinstance(expr, MemberAccess):
        return CondExprData(
            "member", (expr_to_cond(expr.expression), expr.member_name)
        )

    if isinstance(expr, IndexAccess):
        return CondExprData(
            "index",
            (
                expr_to_cond(expr.expression_left),
                expr_to_cond(expr.expression_right),
            ),
        )

    if isinstance(expr, CallExpression):
        called = str(expr.called) if expr.called else "?"
        args = tuple(expr_to_cond(a) for a in (expr.arguments or []))
        return CondExprData("call", (called, args))

    if isinstance(expr, TypeConversion):
        type_str = str(expr.type) if expr.type else "?"
        return CondExprData("typeConv", (type_str, expr_to_cond(expr.expression)))

    # Handle TupleExpression: single-element tuples are just parenthesized exprs
    type_name = type(expr).__name__
    if type_name == "TupleExpression":
        exprs = getattr(expr, "expressions", None)
        if exprs and len(exprs) == 1 and exprs[0] is not None:
            return expr_to_cond(exprs[0])
        # Multi-element tuples: fall through to opaque handling

    # Reject known-unsupported expression types in strict mode
    if type_name in ("TupleExpression", "ConditionalExpression"):
        if not os.environ.get("ETHEREUM_VERIF_LENIENT"):
            raise UnsupportedContractError(
                f"Unsupported expression type '{type_name}': {expr}. "
                f"Use --lenient to fall back to opaque variable."
            )
        import warnings
        warnings.warn(f"Unsupported expression type '{type_name}': treating as opaque var")

    # Fallback: use string representation
    return CondExprData("var", (str(expr),))


# ---------------------------------------------------------------------------
# CondExprData tree queries
# ---------------------------------------------------------------------------


def cond_mentions(cond: CondExprData, name: str) -> bool:
    """Does this CondExprData tree reference a variable name?"""
    if cond.kind == "var":
        return cond.args[0] == name
    if cond.kind in ("litBool", "litInt", "litStr"):
        return False
    if cond.kind == "member":
        return cond_mentions(cond.args[0], name) or name == cond.args[1]
    if cond.kind == "index":
        return cond_mentions(cond.args[0], name) or cond_mentions(cond.args[1], name)
    if cond.kind == "not":
        return cond_mentions(cond.args[0], name)
    if cond.kind == "typeConv":
        return cond_mentions(cond.args[1], name)
    if cond.kind == "call":
        return any(cond_mentions(a, name) for a in cond.args[1])
    if cond.kind in (
        "and", "or", "eq", "neq", "lt", "le", "gt", "ge",
        "add", "sub", "mul", "div",
    ):
        return cond_mentions(cond.args[0], name) or cond_mentions(cond.args[1], name)
    return False


# ---------------------------------------------------------------------------
# Lean serialization
# ---------------------------------------------------------------------------


def serialize_cond_expr(c: CondExprData) -> str:
    """Serialize a CondExprData to a Lean CondExpr term string."""
    if c.kind == "var":
        return f'ContractModel.CondExpr.var "{_esc(c.args[0])}"'
    if c.kind == "litBool":
        return f"ContractModel.CondExpr.litBool {'true' if c.args[0] else 'false'}"
    if c.kind == "litInt":
        val = c.args[0]
        if val < 0:
            return f"ContractModel.CondExpr.litInt ({val})"
        return f"ContractModel.CondExpr.litInt {val}"
    if c.kind == "litStr":
        return f'ContractModel.CondExpr.litStr "{_esc(c.args[0])}"'
    if c.kind == "member":
        return f'ContractModel.CondExpr.member ({serialize_cond_expr(c.args[0])}) "{_esc(c.args[1])}"'
    if c.kind == "index":
        return f"ContractModel.CondExpr.index ({serialize_cond_expr(c.args[0])}) ({serialize_cond_expr(c.args[1])})"
    if c.kind == "not":
        return f"ContractModel.CondExpr.not ({serialize_cond_expr(c.args[0])})"
    if c.kind == "typeConv":
        return f'ContractModel.CondExpr.typeConv "{_esc(c.args[0])}" ({serialize_cond_expr(c.args[1])})'
    if c.kind == "call":
        func_name, args = c.args
        args_str = ", ".join(serialize_cond_expr(a) for a in args)
        return f'ContractModel.CondExpr.call "{_esc(func_name)}" [{args_str}]'
    # Binary operators
    if c.kind in (
        "and", "or", "eq", "neq", "lt", "le", "gt", "ge",
        "add", "sub", "mul", "div",
    ):
        return f"ContractModel.CondExpr.{c.kind} ({serialize_cond_expr(c.args[0])}) ({serialize_cond_expr(c.args[1])})"
    raise ValueError(f"Unknown CondExpr kind: {c.kind!r}")


def serialize_payoff_expr(p: PayoffExprData) -> str:
    """Serialize a PayoffExprData to a Lean PayoffExpr term string."""
    if p.kind == "param":
        return f"ContractModel.PayoffExpr.param {p.args[0]}"
    if p.kind == "lit":
        val = p.args[0]
        if val < 0:
            return f"ContractModel.PayoffExpr.lit ({val})"
        return f"ContractModel.PayoffExpr.lit {val}"
    if p.kind in ("add", "sub", "mul", "div"):
        return f"ContractModel.PayoffExpr.{p.kind} ({serialize_payoff_expr(p.args[0])}) ({serialize_payoff_expr(p.args[1])})"
    return "ContractModel.PayoffExpr.lit 0"


def eval_cond_bool(
    assign: dict[str, bool], cond: CondExprData
) -> bool | None:
    """Python mirror of Lean ``evalCondBool``: evaluate a CondExpr under
    a boolean variable assignment.  Returns None for non-boolean expressions."""
    if cond.kind == "var":
        return assign.get(cond.args[0])
    if cond.kind == "litBool":
        return cond.args[0]
    if cond.kind == "not":
        inner = eval_cond_bool(assign, cond.args[0])
        return None if inner is None else (not inner)
    if cond.kind == "and":
        lv = eval_cond_bool(assign, cond.args[0])
        if lv is None:
            return None
        rv = eval_cond_bool(assign, cond.args[1])
        if rv is None:
            return None
        return lv and rv
    if cond.kind == "or":
        lv = eval_cond_bool(assign, cond.args[0])
        if lv is None:
            return None
        rv = eval_cond_bool(assign, cond.args[1])
        if rv is None:
            return None
        return lv or rv
    return None


def get_player_from_cond(
    cond: CondExprData, player_names: list[str]
) -> int | None:
    """Python mirror of Lean ``getPlayerFromCond``."""
    if cond.kind == "eq" and cond.args[0].kind == "var" and cond.args[1].kind == "var":
        b_name = cond.args[1].args[0]
        if b_name in player_names:
            return player_names.index(b_name)
        a_name = cond.args[0].args[0]
        if a_name in player_names:
            return player_names.index(a_name)
    return None


def find_payoff(
    paths: list,  # list[ExecPathData]
    config: "GameConfigData",
    actions: list[bool],
    player_idx: int,
) -> PayoffExprData:
    """Python mirror of Lean ``findPayoff``: iterate paths to find the
    matching PayoffExprData for a given (actions, player) profile."""
    assign = dict(zip(config.action_names, actions))
    for path in paths:
        matched = True
        for cond, branch in path.conditions:
            v = eval_cond_bool(assign, cond)
            if v is not None:
                if v != branch:
                    matched = False
                    break
            else:
                pidx = get_player_from_cond(cond, config.player_names)
                if pidx is not None:
                    if (pidx == player_idx) != branch:
                        matched = False
                        break
                # else: unrelated condition, always matches
        if matched:
            return path.return_value or PayoffExprData("lit", (0,))
    return PayoffExprData("lit", (0,))


def payoff_expr_to_lean_q(p: PayoffExprData, param_names: list[str]) -> str:
    """Convert PayoffExprData to a Lean ℚ expression matching evalPayoff output.

    Uses explicit parenthesization to ensure the Lean term structure matches
    what evalPayoff produces (important for definitional equality in ``change``).
    """
    if p.kind == "param":
        idx = p.args[0]
        return param_names[idx] if idx < len(param_names) else "(0 : ℚ)"
    if p.kind == "lit":
        val = p.args[0]
        if val == 0:
            return "(0 : ℚ)"
        if val < 0:
            return f"({val} : ℚ)"
        return f"({val} : ℚ)"
    if p.kind in ("add", "sub", "mul", "div"):
        l = payoff_expr_to_lean_q(p.args[0], param_names)
        r = payoff_expr_to_lean_q(p.args[1], param_names)
        op = {"add": "+", "sub": "-", "mul": "*", "div": "/"}[p.kind]
        return f"({l} {op} {r})"
    return "(0 : ℚ)"


def _esc(s: str) -> str:
    """Escape a string for Lean string literals."""
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\t", "\\t")
    )
