/-
  IRData — Slither IR data types in Lean.

  These types mirror Slither's SlithIR exactly. Each Slither class maps
  to one Lean type, each field to one Lean field. They are pure data —
  no semantics, no evaluation. The `compileIR` function (CompileIR.lean)
  gives them meaning.

  This is the data that `ir_serialize.py` produces — a verbatim dump
  of Slither's IR.
-/

namespace IRData

/-- SlithIR variable kind (mirrors slither.slithir.variables hierarchy). -/
inductive IRVarKind where
  | const         -- Constant: literal value
  | stateVar      -- StateVariable: storage variable
  | localVar      -- LocalVariable: function local
  | tempVar       -- TemporaryVariable: SSA temporary (TMP_n)
  | refVar        -- ReferenceVariable: reference to storage/memory
  | solVar        -- SolidityVariable: msg.sender, msg.value, etc.
  | paramVar      -- function parameter
  deriving DecidableEq, Repr, BEq

/-- SlithIR variable reference. -/
structure IRVarRef where
  kind : IRVarKind
  name : String                   -- variable name (e.g., "_stakeWei", "TMP_3")
  constVal : Option Int           -- value if kind = const
  constIsBool : Bool := false     -- true if this is a bool constant
  solType : String                -- Solidity type string ("uint256", "bool", "address")
  slot : Option Nat := none       -- storage slot number (if stateVar)
  offset : Option Nat := none     -- bit offset within slot (if packed stateVar)
  deriving DecidableEq, Repr, BEq

/-- SlithIR binary operation type
    (mirrors slither.slithir.operations.binary.BinaryType). -/
inductive IRBinOp where
  | add | sub | mul | div | mod
  | eq | neq | lt | gt | le | ge
  | andand | oror
  deriving DecidableEq, Repr, BEq

/-- SlithIR unary operation type. -/
inductive IRUnOp where
  | bang     -- logical NOT
  deriving DecidableEq, Repr, BEq

/-- SlithIR operation (mirrors slither.slithir.operations hierarchy). -/
inductive IROp where
  | assign (lhs rhs : IRVarRef)
  | binary (result : IRVarRef) (left : IRVarRef) (op : IRBinOp) (right : IRVarRef)
  | unary (result : IRVarRef) (operand : IRVarRef) (op : IRUnOp)
  | condition (var : IRVarRef)          -- branch condition (at IF nodes)
  | return_ (var : IRVarRef)            -- return value
  | typeConv (result : IRVarRef) (source : IRVarRef) (targetType : String)
  | solCall (result : IRVarRef) (funcName : String) (args : List IRVarRef)
  | transfer_ (recipient amount : IRVarRef) -- ETH transfer (internal call pattern)
  | nop                                 -- no-op (ignored)
  deriving Repr, BEq

/-- CFG node type (mirrors slither.core.cfg.node.NodeType). -/
inductive IRNodeType where
  | entryPoint
  | expression
  | ifNode
  | endIf
  | return_
  | throw_
  | other (name : String)
  deriving DecidableEq, Repr, BEq

/-- Single CFG node. -/
structure IRNode where
  id : Nat
  nodeType : IRNodeType
  ops : List IROp
  sonIds : List Nat
  deriving Repr, BEq

/-- Complete function IR. -/
structure IRFunc where
  name : String
  params : List IRVarRef
  nodes : List IRNode
  entryId : Nat
  deriving Repr, BEq

end IRData
