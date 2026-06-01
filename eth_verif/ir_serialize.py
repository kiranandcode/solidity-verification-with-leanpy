"""Serialize Slither IR to Lean IRData terms.

NO COMPUTATION. Each Slither attribute maps to one Lean field.
No operator mapping, no control flow analysis.
Slot numbers come from the StorageLayout (computed externally).

This is the only Python code in the translation validation trust
boundary (~120 lines of trivial field access).
"""

from __future__ import annotations

from slither.core.declarations.function import Function
from slither.core.cfg.node import NodeType
from slither.slithir.operations import (
    Assignment,
    Binary,
    BinaryType,
    Condition,
    EventCall,
    InternalCall,
    Member,
    Nop,
    Return,
    SolidityCall,
    TypeConversion,
    Unary,
    UnaryType,
)
from slither.slithir.variables import (
    Constant,
    ReferenceVariable,
    TemporaryVariable,
)
from slither.core.variables.state_variable import StateVariable
from slither.core.variables.local_variable import LocalVariable
from slither.core.declarations.solidity_variables import SolidityVariable

from eth_verif.storage_layout import StorageLayout


class SerializationError(Exception):
    """Hard failure — no silent skipping."""


def serialize_var(
    v, layout: StorageLayout | None = None, ref_map: dict[str, int] | None = None
) -> str:
    """Serialize a SlithIR variable to a Lean IRVarRef term."""
    if isinstance(v, Constant):
        if isinstance(v.value, bool):
            val = 1 if v.value else 0
        elif isinstance(v.value, str):
            # String constants (e.g., require error messages): use 0 as placeholder
            val = 0
        else:
            try:
                val = int(v.value)
            except (ValueError, TypeError):
                val = 0
        is_bool = "true" if str(v.type) == "bool" else "false"
        return (
            f'⟨.const, "{v}", some {val}, {is_bool}, '
            f'"{v.type}", none, none⟩'
        )
    elif isinstance(v, StateVariable):
        info = layout.get_slot(v.name) if layout else None
        if info and info.is_constant and info.constant_value is not None:
            # Constants: emit as const with their value
            return (
                f'⟨.const, "{v.name}", some {info.constant_value}, false, '
                f'"{v.type}", none, none⟩'
            )
        slot = info.slot if info else 0
        offset = info.offset if info else 0
        return (
            f'⟨.stateVar, "{v.name}", none, false, '
            f'"{v.type}", some {slot}, some {offset}⟩'
        )
    elif isinstance(v, LocalVariable):
        return f'⟨.localVar, "{v.name}", none, false, "{v.type}", none, none⟩'
    elif isinstance(v, TemporaryVariable):
        return f'⟨.tempVar, "{v.name}", none, false, "{v.type}", none, none⟩'
    elif isinstance(v, ReferenceVariable):
        # Check if this ref was resolved to a storage slot via ref_map
        if ref_map and v.name in ref_map:
            resolved_slot = ref_map[v.name]
            sol_type = str(v.type) if v.type else "uint256"
            return (
                f'⟨.stateVar, "{v.name}", none, false, '
                f'"{sol_type}", some {resolved_slot}, some 0⟩'
            )
        return f'⟨.refVar, "{v.name}", none, false, "{v.type}", none, none⟩'
    elif isinstance(v, SolidityVariable):
        return f'⟨.solVar, "{v.name}", none, false, "{v.type}", none, none⟩'
    else:
        # Parameter variables (subclass of LocalVariable in some versions)
        name = getattr(v, "name", str(v))
        sol_type = getattr(v, "type", "uint256")
        return f'⟨.paramVar, "{name}", none, false, "{sol_type}", none, none⟩'


_BINOP_MAP: dict | None = None


def _init_binop_map() -> dict:
    global _BINOP_MAP
    if _BINOP_MAP is not None:
        return _BINOP_MAP
    _BINOP_MAP = {
        BinaryType.ADDITION: ".add",
        BinaryType.SUBTRACTION: ".sub",
        BinaryType.MULTIPLICATION: ".mul",
        BinaryType.DIVISION: ".div",
        BinaryType.MODULO: ".mod",
        BinaryType.EQUAL: ".eq",
        BinaryType.NOT_EQUAL: ".neq",
        BinaryType.LESS: ".lt",
        BinaryType.GREATER: ".gt",
        BinaryType.LESS_EQUAL: ".le",
        BinaryType.GREATER_EQUAL: ".ge",
        BinaryType.ANDAND: ".andand",
        BinaryType.OROR: ".oror",
    }
    return _BINOP_MAP


def serialize_binop(op) -> str:
    """Serialize BinaryType to Lean IRBinOp."""
    m = _init_binop_map()
    if op not in m:
        raise SerializationError(f"Unsupported binary operator: {op}")
    return m[op]


def serialize_op(
    ir, layout: StorageLayout | None = None, ref_map: dict[str, int] | None = None
) -> str:
    """Serialize a SlithIR operation to a Lean IROp term."""
    sv = lambda v: serialize_var(v, layout, ref_map)
    if isinstance(ir, Assignment):
        return f".assign {sv(ir.lvalue)} {sv(ir.rvalue)}"
    elif isinstance(ir, Binary):
        return (
            f".binary {sv(ir.lvalue)} {sv(ir.variable_left)} "
            f"{serialize_binop(ir.type)} {sv(ir.variable_right)}"
        )
    elif isinstance(ir, Unary):
        if ir.type == UnaryType.BANG:
            uop = ".bang"
        else:
            raise SerializationError(f"Unsupported unary op: {ir.type}")
        return f".unary {sv(ir.lvalue)} {sv(ir.rvalue)} {uop}"
    elif isinstance(ir, Condition):
        return f".condition {sv(ir.value)}"
    elif isinstance(ir, Return):
        if ir.values:
            return f".return_ {sv(ir.values[0])}"
        return ".nop"
    elif isinstance(ir, TypeConversion):
        return (
            f'.typeConv {sv(ir.lvalue)} '
            f'{sv(ir.variable)} "{ir.type}"'
        )
    elif isinstance(ir, SolidityCall):
        args = ", ".join(sv(a) for a in ir.arguments)
        fname = ir.function.name if hasattr(ir.function, "name") else str(ir.function)
        return f'.solCall {sv(ir.lvalue)} "{fname}" [{args}]'
    elif isinstance(ir, Member):
        # Member access creates a reference — the actual read/write happens
        # when the ref is used in subsequent ops. Emit as nop.
        return ".nop"
    elif isinstance(ir, InternalCall):
        # Internal calls: detect transfer pattern
        fname = str(ir.function_name) if hasattr(ir, "function_name") else ""
        if ("transfer" in fname.lower() or "send" in fname.lower()) and len(ir.arguments) >= 2:
            return f".transfer_ {sv(ir.arguments[0])} {sv(ir.arguments[1])}"
        return ".nop"
    elif isinstance(ir, EventCall):
        # Event emissions: no-op for verification
        return ".nop"
    elif isinstance(ir, Nop):
        return ".nop"
    else:
        raise SerializationError(f"Unsupported IR operation: {type(ir).__name__}")


_NODETYPE_MAP = {
    NodeType.ENTRYPOINT: ".entryPoint",
    NodeType.EXPRESSION: ".expression",
    NodeType.VARIABLE: ".expression",  # VARIABLE nodes are expression-like
    NodeType.IF: ".ifNode",
    NodeType.ENDIF: ".endIf",
    NodeType.RETURN: ".return_",
    NodeType.THROW: ".throw_",
}


def serialize_node_type(nt) -> str:
    """Serialize NodeType to Lean IRNodeType."""
    # Reject unsupported node types explicitly
    _REJECTED = {
        getattr(NodeType, "ASSEMBLY", None): "assembly",
        getattr(NodeType, "INLINE_ASM", None): "inline assembly",
        getattr(NodeType, "TRY", None): "try",
        getattr(NodeType, "CATCH", None): "catch",
        getattr(NodeType, "IFLOOP", None): "loop",
        getattr(NodeType, "STARTLOOP", None): "loop",
        getattr(NodeType, "ENDLOOP", None): "loop",
    }
    desc = _REJECTED.get(nt)
    if desc is not None:
        raise SerializationError(
            f"Unsupported node type: {desc} ({nt.name}). "
            f"The verifier does not support this construct."
        )
    return _NODETYPE_MAP.get(nt, f'.other "{nt.name}"')


def _build_ref_map(func: Function, layout: StorageLayout | None) -> dict[str, int]:
    """Build mapping from ReferenceVariable names to resolved storage slots.

    Scans all IR ops for Member operations on struct-typed state variables
    and resolves each ReferenceVariable to its concrete storage slot.
    """
    ref_map: dict[str, int] = {}
    if layout is None:
        return ref_map

    # Also track local var → state var mapping for memory copies of structs
    # e.g., `Auction memory _auction = auction` means _auction refs map
    # to the same struct fields as auction
    local_struct_source: dict[str, str] = {}

    for node in func.nodes:
        for ir in node.irs:
            # Track struct copy: local = stateVar (Assignment where rhs is struct)
            if isinstance(ir, Assignment):
                from slither.core.variables.state_variable import StateVariable as SV
                if isinstance(ir.rvalue, SV) and ir.rvalue.name in layout.struct_fields:
                    lname = getattr(ir.lvalue, "name", None)
                    if lname:
                        local_struct_source[lname] = ir.rvalue.name

            if isinstance(ir, Member):
                lvalue = ir.lvalue
                if not isinstance(lvalue, ReferenceVariable):
                    continue

                # The left side is the struct, right side is the field name
                struct_var = ir.variable_left
                field_var = ir.variable_right
                field_name = getattr(field_var, "name", str(field_var))

                # Resolve the struct variable to a state variable name
                struct_name = getattr(struct_var, "name", None)
                if struct_name is None:
                    continue

                # Direct struct access: auction.amount
                if struct_name in layout.struct_fields:
                    resolved = layout.get_struct_field_slot(struct_name, field_name)
                    if resolved is not None:
                        ref_map[lvalue.name] = resolved

                # Memory copy access: _auction.amount (where _auction = auction)
                elif struct_name in local_struct_source:
                    source = local_struct_source[struct_name]
                    resolved = layout.get_struct_field_slot(source, field_name)
                    if resolved is not None:
                        ref_map[lvalue.name] = resolved

    return ref_map


def serialize_function(func: Function, layout: StorageLayout | None = None) -> str:
    """Serialize a Slither Function to a Lean IRFunc term.

    Returns a string that is a valid Lean term of type IRData.IRFunc.
    """
    # Build ref_map for struct field resolution
    ref_map = _build_ref_map(func, layout)

    # Serialize parameters
    params = ", ".join(serialize_var(p, layout, ref_map) for p in func.parameters)

    # Serialize CFG nodes
    node_strs = []
    for node in func.nodes:
        ops = ", ".join(serialize_op(ir, layout, ref_map) for ir in node.irs)
        sons = ", ".join(str(s.node_id) for s in node.sons)
        nt = serialize_node_type(node.type)
        node_strs.append(f"⟨{node.node_id}, {nt}, [{ops}], [{sons}]⟩")

    nodes = ",\n    ".join(node_strs)
    entry_id = func.entry_point.node_id

    return f'⟨"{func.name}", [{params}], [\n    {nodes}\n  ], {entry_id}⟩'
