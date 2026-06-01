"""Translate Slither IR to Lean SolStmt terms.

This translator is UNTRUSTED — its output is validated by
``compileIR`` in Lean via ``native_decide``.  It mirrors
``CompileIR.lean``'s logic for consistency, but even if it
diverges, correctness is guaranteed by the validation step.
"""

from __future__ import annotations

from slither.core.cfg.node import NodeType
from slither.core.declarations.function import Function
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


class TranslationError(Exception):
    """Hard failure — unsupported construct encountered."""


# ── Variable compilation (mirrors CompileIR.compileVarRef) ──────────────


def compile_var_ref(
    v, layout: StorageLayout | None = None, ref_map: dict[str, int] | None = None
) -> str:
    """Compile a SlithIR variable to a Lean SolExpr term string.

    Must produce output consistent with what ``compileIR`` would generate
    from the ``IRVarRef`` emitted by ``ir_serialize.serialize_var``.
    """
    if isinstance(v, Constant):
        if isinstance(v.value, bool):
            val = 1 if v.value else 0
        elif isinstance(v.value, str):
            val = 0  # String constants (e.g., require error messages)
        else:
            try:
                val = int(v.value)
            except (ValueError, TypeError):
                val = 0
        sol_type = str(v.type)
        if sol_type == "bool":
            b = "true" if val != 0 else "false"
            return f"(.lit (.bool {b}))"
        elif sol_type == "address":
            return f"(.lit (.address (BitVec.ofNat 160 {val})))"
        else:
            return f"(.lit (.uint256 (BitVec.ofNat 256 {val})))"

    elif isinstance(v, StateVariable):
        info = layout.get_slot(v.name) if layout else None
        sol_type = str(v.type)

        # Constants → inline literal (serialized as .const in IRFunc)
        if info and info.is_constant and info.constant_value is not None:
            return f"(.lit (.uint256 (BitVec.ofNat 256 {info.constant_value})))"

        slot = info.slot if info else 0
        offset = info.offset if info else 0
        base = f"(SolExpr.sload (BitVec.ofNat 256 {slot}))"

        if offset > 0:
            # Non-zero offset: packed storage
            if sol_type == "bool":
                return (
                    f"(.neq (.mod (.div {base} "
                    f"(.lit (.uint256 (BitVec.ofNat 256 {2 ** offset})))) "
                    f"(.lit (.uint256 2))) (.lit (.uint256 0)))"
                )
            else:
                raise TranslationError(
                    f"Non-bool packed storage unsupported: {v.name} at offset {offset}"
                )
        else:
            # Offset 0: no bit extraction needed
            if sol_type == "bool":
                return f"(.neq {base} (.lit (.uint256 0)))"
            else:
                return base

    elif isinstance(v, ReferenceVariable):
        # Check if resolved to a storage slot via ref_map
        if ref_map and v.name in ref_map:
            resolved_slot = ref_map[v.name]
            sol_type = str(v.type) if v.type else "uint256"
            base = f"(SolExpr.sload (BitVec.ofNat 256 {resolved_slot}))"
            if sol_type == "bool":
                return f"(.neq {base} (.lit (.uint256 0)))"
            return base
        return f'(.local_ "{v.name}")'

    elif isinstance(v, (LocalVariable, TemporaryVariable)):
        return f'(.local_ "{v.name}")'

    elif isinstance(v, SolidityVariable):
        name = v.name
        if name == "msg.sender":
            return ".msgSender"
        elif name == "msg.value":
            return ".msgValue"
        elif name == "block.timestamp":
            return '(.local_ "block.timestamp")'
        else:
            raise TranslationError(f"Unsupported Solidity variable: {name}")

    else:
        # Parameter variable
        name = getattr(v, "name", str(v))
        return f'(.local_ "{name}")'


# ── Binary operation compilation (mirrors CompileIR.compileBinOp) ───────

_BINOP_EXPR = {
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
    BinaryType.ANDAND: ".and_",
    BinaryType.OROR: ".or_",
}


def compile_bin_op(op: BinaryType, left: str, right: str) -> str:
    """Compile a binary op to a Lean SolExpr term string."""
    expr_name = _BINOP_EXPR.get(op)
    if expr_name is None:
        raise TranslationError(f"Unsupported binary operator: {op}")
    return f"({expr_name} {left} {right})"


# ── Operation compilation (mirrors CompileIR.compileOp) ─────────────────


def compile_op(
    ir, layout: StorageLayout | None = None, ref_map: dict[str, int] | None = None
) -> str:
    """Compile a single SlithIR operation to a Lean SolStmt term string."""
    cvr = lambda v: compile_var_ref(v, layout, ref_map)

    if isinstance(ir, Assignment):
        rhs = cvr(ir.rvalue)
        lhs = ir.lvalue
        if isinstance(lhs, StateVariable):
            info = layout.get_slot(lhs.name) if layout else None
            slot = info.slot if info else 0
            return f"(.sstore (BitVec.ofNat 256 {slot}) {rhs})"
        elif isinstance(lhs, ReferenceVariable) and ref_map and lhs.name in ref_map:
            # Assignment to a resolved struct field → sstore
            resolved_slot = ref_map[lhs.name]
            return f"(.sstore (BitVec.ofNat 256 {resolved_slot}) {rhs})"
        else:
            name = getattr(lhs, "name", str(lhs))
            return f'(.localAssign "{name}" {rhs})'

    elif isinstance(ir, Binary):
        left = cvr(ir.variable_left)
        right = cvr(ir.variable_right)
        bin_expr = compile_bin_op(ir.type, left, right)
        name = getattr(ir.lvalue, "name", str(ir.lvalue))
        return f'(.localAssign "{name}" {bin_expr})'

    elif isinstance(ir, Unary):
        if ir.type != UnaryType.BANG:
            raise TranslationError(f"Unsupported unary op: {ir.type}")
        operand = cvr(ir.rvalue)
        name = getattr(ir.lvalue, "name", str(ir.lvalue))
        return f'(.localAssign "{name}" (.not_ {operand}))'

    elif isinstance(ir, TypeConversion):
        source = cvr(ir.variable)
        name = getattr(ir.lvalue, "name", str(ir.lvalue))
        return f'(.localAssign "{name}" {source})'

    elif isinstance(ir, SolidityCall):
        fname = ir.function.name if hasattr(ir.function, "name") else str(ir.function)
        if fname in ("require(bool)", "require(bool,string)"):
            if ir.arguments:
                cond = cvr(ir.arguments[0])
                return f"(.require_ {cond})"
            else:
                raise TranslationError("require() with no arguments")
        else:
            raise TranslationError(f"Unsupported Solidity call: {fname}")

    elif isinstance(ir, Member):
        # Member access creates a reference — the actual read/write happens
        # when the ref is used in subsequent ops. Emit as skip.
        return ".skip"

    elif isinstance(ir, InternalCall):
        # Internal calls: check for transfer pattern
        fname = str(ir.function_name) if hasattr(ir, "function_name") else ""
        if ("transfer" in fname.lower() or "send" in fname.lower()) and len(ir.arguments) >= 2:
            recipient = cvr(ir.arguments[0])
            amount = cvr(ir.arguments[1])
            return f"(.transfer {recipient} {amount})"
        return ".skip"

    elif isinstance(ir, EventCall):
        # Event emissions: no-op
        return ".skip"

    elif isinstance(ir, Return):
        if ir.values:
            val = cvr(ir.values[0])
            return f"(.return_ {val})"
        return ".skip"

    elif isinstance(ir, Condition):
        return ".skip"  # conditions handled at node level

    elif isinstance(ir, Nop):
        return ".skip"

    else:
        raise TranslationError(f"Unsupported IR operation: {type(ir).__name__}")


# ── Operation list compilation (mirrors CompileIR.compileOps) ───────────


def compile_ops(
    ops: list, layout: StorageLayout | None = None, ref_map: dict[str, int] | None = None
) -> str:
    """Compile a list of IR operations to a sequential SolStmt."""
    if not ops:
        return ".skip"
    parts = [compile_op(ir, layout, ref_map) for ir in ops]
    if len(parts) == 1:
        return parts[0]
    # Build right-nested .seq chain
    result = parts[-1]
    for p in reversed(parts[:-1]):
        result = f"(.seq {p} {result})"
    return result


# ── CFG compilation (mirrors CompileIR.compileNode) ─────────────────────


def compile_node(
    nodes: dict[int, object],
    node_id: int,
    fuel: int,
    layout: StorageLayout | None = None,
    ref_map: dict[str, int] | None = None,
) -> str:
    """Compile a CFG node and successors into a SolStmt term string."""
    if fuel <= 0:
        raise TranslationError(f"Out of fuel at node {node_id} (loop or too-deep CFG)")

    node = nodes.get(node_id)
    if node is None:
        raise TranslationError(f"Node {node_id} not found")

    nt = node.type
    son_ids = [s.node_id for s in node.sons]

    # Reject unsupported node types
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
        raise TranslationError(
            f"Unsupported node type: {desc} ({nt.name}). "
            f"The verifier does not support this construct."
        )

    if nt in (NodeType.ENTRYPOINT, NodeType.EXPRESSION, NodeType.VARIABLE, NodeType.ENDIF):
        op_stmt = compile_ops(list(node.irs), layout, ref_map)
        if len(son_ids) == 1:
            rest = compile_node(nodes, son_ids[0], fuel - 1, layout, ref_map)
            return f"(.seq {op_stmt} {rest})"
        elif len(son_ids) == 0:
            return op_stmt
        else:
            raise TranslationError(
                f"Unexpected branching on non-IF node {node_id} ({nt}): sons={son_ids}"
            )

    elif nt == NodeType.IF:
        cond_var = None
        for ir in node.irs:
            if isinstance(ir, Condition):
                cond_var = ir.value
                break
        if cond_var is None:
            raise TranslationError(f"IF node {node_id} has no Condition operation")

        cond_expr = compile_var_ref(cond_var, layout, ref_map)

        pre_ops = [ir for ir in node.irs if not isinstance(ir, Condition)]
        pre_stmt = compile_ops(pre_ops, layout, ref_map)

        if len(son_ids) != 2:
            raise TranslationError(
                f"IF node {node_id} should have 2 sons, has {len(son_ids)}"
            )

        true_branch = compile_node(nodes, son_ids[0], fuel - 1, layout, ref_map)
        false_branch = compile_node(nodes, son_ids[1], fuel - 1, layout, ref_map)
        return f"(.seq {pre_stmt} (.ite {cond_expr} {true_branch} {false_branch}))"

    elif nt == NodeType.RETURN:
        return compile_ops(list(node.irs), layout, ref_map)

    elif nt == NodeType.THROW:
        return "(.require_ (.lit (.bool false)))"

    else:
        if len(son_ids) == 1:
            return compile_node(nodes, son_ids[0], fuel - 1, layout, ref_map)
        elif len(son_ids) == 0:
            return ".skip"
        else:
            raise TranslationError(
                f"Unexpected branching on {nt} node {node_id}: sons={son_ids}"
            )


def translate_function(
    func: Function,
    layout: StorageLayout | None = None,
) -> str:
    """Translate a Slither Function to a Lean SolStmt term string.

    This function is NOT trusted — its output is validated by
    ``compileIR`` in Lean via ``native_decide``.
    """
    from eth_verif.ir_serialize import _build_ref_map

    node_map: dict[int, object] = {}
    for node in func.nodes:
        node_map[node.node_id] = node

    # Build ref_map for struct field resolution (same as ir_serialize)
    ref_map = _build_ref_map(func, layout)

    entry_id = func.entry_point.node_id
    fuel = 2 * len(func.nodes)

    return compile_node(node_map, entry_id, fuel, layout, ref_map)
