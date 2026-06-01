/-
  CompileIR — Verified compiler from Slither IR to SolStmt.

  This is the core of translation validation. `compileIR` defines
  what the correct translation from Slither IR to SolStmt is.
  Python emits both an IRFunc (raw data) and a SolStmt (compiled program).
  `native_decide` checks: `compileIR ir_data = some emitted_stmt`.

  Properties:
  1. Exhaustive matching — every constructor explicitly handled, no catch-alls
  2. Returns Option — `none` means unsupported construct, proof fails
  3. Fuel-bounded recursion — prevents infinite loops on malformed CFGs
  4. No string matching — operator mapping by constructor, not string comparison
-/
import ContractVerif.IRData
import ContractVerif.SolExpr

namespace CompileIR
open IRData SolExpr SolTypes

/-- Compile a variable reference to a SolExpr.
    Exhaustive — every IRVarKind has an explicit case. -/
def compileVarRef (v : IRVarRef) : Option SolExpr :=
  match v.kind with
  | .const =>
    match v.constVal with
    | some n =>
      if v.constIsBool then
        some (.lit (.bool (n ≠ 0)))
      else if v.solType == "address" then
        some (.lit (.address (BitVec.ofNat 160 n.toNat)))
      else
        some (.lit (.uint256 (BitVec.ofNat 256 n.toNat)))
    | none => none
  | .stateVar =>
    match v.slot with
    | some slot =>
      let base := SolExpr.sload (BitVec.ofNat 256 slot)
      match v.offset with
      | some off =>
        if off == 0 then
          -- Offset 0: no bit extraction needed
          if v.solType == "bool" then
            some (.neq base (.lit (.uint256 0)))
          else
            some base
        else
          -- Non-zero offset: packed storage, only bool supported
          if v.solType == "bool" then
            some (.neq (.mod (.div base (.lit (.uint256 (BitVec.ofNat 256 (2 ^ off)))))
                             (.lit (.uint256 2)))
                       (.lit (.uint256 0)))
          else none
      | none =>
        if v.solType == "bool" then
          some (.neq base (.lit (.uint256 0)))
        else
          some base
    | none => none
  | .localVar | .paramVar | .tempVar | .refVar =>
    some (.local_ v.name)
  | .solVar =>
    if v.name == "msg.sender" then some .msgSender
    else if v.name == "msg.value" then some .msgValue
    else if v.name == "block.timestamp" then some (.local_ "block.timestamp")
    else none

/-- Compile a binary operation to SolExpr. -/
def compileBinOp (op : IRBinOp) (l r : SolExpr) : SolExpr :=
  match op with
  | .add => .add l r
  | .sub => .sub l r
  | .mul => .mul l r
  | .div => .div l r
  | .mod => .mod l r
  | .eq  => .eq l r
  | .neq => .neq l r
  | .lt  => .lt l r
  | .gt  => .gt l r
  | .le  => .le l r
  | .ge  => .ge l r
  | .andand => .and_ l r
  | .oror   => .or_ l r

/-- Compile a single IR operation to a SolStmt. -/
def compileOp (op : IROp) : Option SolStmt :=
  match op with
  | .assign lhs rhs => do
    let rExpr ← compileVarRef rhs
    if lhs.kind == .stateVar then
      match lhs.slot with
      | some slot => some (.sstore (BitVec.ofNat 256 slot) rExpr)
      | none => none
    else
      some (.localAssign lhs.name rExpr)
  | .binary result left op right => do
    let lExpr ← compileVarRef left
    let rExpr ← compileVarRef right
    let binExpr := compileBinOp op lExpr rExpr
    some (.localAssign result.name binExpr)
  | .unary result operand op => do
    let oExpr ← compileVarRef operand
    match op with
    | .bang => some (.localAssign result.name (.not_ oExpr))
  | .typeConv result source _ => do
    let sExpr ← compileVarRef source
    some (.localAssign result.name sExpr)
  | .solCall _result funcName args => do
    if funcName == "require(bool)" || funcName == "require(bool,string)" then
      match args with
      | [cond] => do
        let condExpr ← compileVarRef cond
        some (.require_ condExpr)
      | [cond, _] => do
        let condExpr ← compileVarRef cond
        some (.require_ condExpr)
      | _ => none
    else none
  | .return_ var => do
    let vExpr ← compileVarRef var
    some (.return_ vExpr)
  | .transfer_ recipient amount => do
    let rExpr ← compileVarRef recipient
    let aExpr ← compileVarRef amount
    some (.transfer rExpr aExpr)
  | .condition _ => some .skip  -- conditions handled at node level
  | .nop => some .skip

/-- Compile a list of IR operations to a sequential SolStmt. -/
def compileOps (ops : List IROp) : Option SolStmt :=
  match ops with
  | [] => some .skip
  | [op] => compileOp op
  | op :: rest => do
    let s1 ← compileOp op
    let s2 ← compileOps rest
    some (.seq s1 s2)

/-- Find a node by ID. -/
def findNode (nodes : List IRNode) (id : Nat) : Option IRNode :=
  nodes.find? (·.id == id)

/-- Extract the condition variable from an IF node's operations. -/
def extractCondition (ops : List IROp) : Option IRVarRef :=
  ops.findSome? fun op =>
    match op with | .condition v => some v | _ => none

/-- Compile a CFG node and its successors into a SolStmt.
    `fuel` prevents infinite recursion on malformed CFGs (loops). -/
def compileNode (nodes : List IRNode) (nodeId : Nat) (fuel : Nat) : Option SolStmt :=
  match fuel with
  | 0 => none  -- out of fuel → loop or too-deep CFG, reject
  | fuel' + 1 => do
    let node ← findNode nodes nodeId
    match node.nodeType with
    | .entryPoint | .expression | .endIf => do
      let opStmt ← compileOps node.ops
      match node.sonIds with
      | [next] => do
        let rest ← compileNode nodes next fuel'
        some (.seq opStmt rest)
      | [] => some opStmt
      | _ => none  -- unexpected branching on non-IF node
    | .ifNode => do
      let condVar ← extractCondition node.ops
      let condExpr ← compileVarRef condVar
      let preOps := node.ops.filter fun op =>
        match op with | .condition _ => false | _ => true
      let preStmt ← compileOps preOps
      match node.sonIds with
      | [trueId, falseId] => do
        let trueBranch ← compileNode nodes trueId fuel'
        let falseBranch ← compileNode nodes falseId fuel'
        some (.seq preStmt (.ite condExpr trueBranch falseBranch))
      | _ => none
    | .return_ => compileOps node.ops
    | .throw_ => some (.require_ (.lit (.bool false)))
    | .other _ => do
      match node.sonIds with
      | [next] => compileNode nodes next fuel'
      | [] => some .skip
      | _ => none

/-- Top-level: compile an IRFunc to a SolStmt.
    Fuel = 2 × number of nodes (sufficient for any acyclic CFG). -/
def compileIR (func : IRFunc) : Option SolStmt :=
  compileNode func.nodes func.entryId (2 * func.nodes.length)

end CompileIR
