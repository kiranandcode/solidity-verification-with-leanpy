/-
  SolExpr — Expression and statement AST with evaluators.

  Models a subset of Solidity expressions and statements sufficient
  for game-theoretic payoff functions. No catch-all matches — every
  constructor is explicitly handled.
-/
import ContractVerif.SolState

set_option linter.dupNamespace false

open SolTypes SolState

/-- Local variable environment: maps names to SolVal. -/
abbrev LocalEnv := String → Option SolVal

/-- Expression AST. -/
inductive SolExpr where
  | lit (v : SolVal)
  | local_ (name : String)
  | sload (slot : UInt256)
  | msgSender
  | msgValue
  -- Arithmetic
  | add (l r : SolExpr)
  | sub (l r : SolExpr)
  | mul (l r : SolExpr)
  | div (l r : SolExpr)
  | mod (l r : SolExpr)
  -- Comparisons
  | eq (l r : SolExpr)
  | neq (l r : SolExpr)
  | lt (l r : SolExpr)
  | gt (l r : SolExpr)
  | le (l r : SolExpr)
  | ge (l r : SolExpr)
  -- Logical
  | and_ (l r : SolExpr)
  | or_ (l r : SolExpr)
  | not_ (e : SolExpr)
  deriving Repr, BEq

/-- Statement AST. -/
inductive SolStmt where
  | skip
  | seq (s1 s2 : SolStmt)
  | localAssign (name : String) (e : SolExpr)
  | sstore (slot : UInt256) (e : SolExpr)
  | require_ (cond : SolExpr)
  | ite (cond : SolExpr) (thn els : SolStmt)
  | return_ (e : SolExpr)
  | transfer (recipient : SolExpr) (amount : SolExpr)
  deriving Repr, BEq

/-- Result of statement execution. -/
inductive StmtResult where
  | continued (locals : LocalEnv) (state : WorldState)
  | returned (val : SolVal) (state : WorldState)
  | reverted
  deriving Inhabited

/-- Extract uint256 from SolVal. -/
def asUInt (v : SolVal) : UInt256 :=
  match v with
  | .uint256 n => n
  | .bool b => boolToUInt b
  | .address a => BitVec.zeroExtend 256 a

/-- Extract bool from SolVal. -/
def asBool (v : SolVal) : Bool :=
  match v with
  | .bool b => b
  | .uint256 n => n != 0
  | .address a => a != 0

/-- Extract address from SolVal. -/
def asAddr (v : SolVal) : Address :=
  match v with
  | .address a => a
  | .uint256 n => BitVec.truncate 160 n
  | .bool b => if b then 1 else 0

/-- Helper: update a single storage slot in a WorldState. -/
private def updateSlot (s : WorldState) (addr : Address) (slot : UInt256) (val : UInt256) : WorldState :=
  let acct := s.accounts addr
  let slots' := Function.update acct.storage.slots slot val
  let acct' := { balance := acct.balance, storage := { slots := slots' } }
  { accounts := Function.update s.accounts addr acct' }

/-- Helper: update balance of an address. -/
private def updateBalance (s : WorldState) (addr : Address) (bal : UInt256) : WorldState :=
  let acct := s.accounts addr
  let acct' := { balance := bal, storage := acct.storage }
  { accounts := Function.update s.accounts addr acct' }

/-- Evaluate an expression to a SolVal. Returns `none` on overflow/error. -/
def evalSolExpr (e : SolExpr) (locals : LocalEnv) (ctx : CallCtx) (s : WorldState) : Option SolVal :=
  match e with
  | .lit v => some v
  | .local_ name => locals name
  | .sload slot => some (.uint256 ((s.accounts ctx.thisAddr).storage.slots slot))
  | .msgSender => some (.address ctx.caller)
  | .msgValue => some (.uint256 ctx.value)
  | .add l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    let result ← checkedAdd (asUInt lv) (asUInt rv)
    some (.uint256 result)
  | .sub l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    let result ← checkedSub (asUInt lv) (asUInt rv)
    some (.uint256 result)
  | .mul l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    let result ← checkedMul (asUInt lv) (asUInt rv)
    some (.uint256 result)
  | .div l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    let result ← checkedDiv (asUInt lv) (asUInt rv)
    some (.uint256 result)
  | .mod l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    let result ← checkedMod (asUInt lv) (asUInt rv)
    some (.uint256 result)
  | .eq l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (asUInt lv == asUInt rv))
  | .neq l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (asUInt lv != asUInt rv))
  | .lt l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (decide (asUInt lv < asUInt rv)))
  | .gt l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (decide (asUInt lv > asUInt rv)))
  | .le l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (decide (asUInt lv ≤ asUInt rv)))
  | .ge l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (decide (asUInt lv ≥ asUInt rv)))
  | .and_ l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (asBool lv && asBool rv))
  | .or_ l r => do
    let lv ← evalSolExpr l locals ctx s
    let rv ← evalSolExpr r locals ctx s
    some (.bool (asBool lv || asBool rv))
  | .not_ e => do
    let v ← evalSolExpr e locals ctx s
    some (.bool (!asBool v))

/-- Execute a statement. Fuel-bounded to guarantee termination. -/
def execSolStmt (stmt : SolStmt) (locals : LocalEnv) (ctx : CallCtx) (s : WorldState)
    (fuel : Nat) : StmtResult :=
  match fuel with
  | 0 => .reverted
  | fuel' + 1 =>
    match stmt with
    | .skip => .continued locals s
    | .seq s1 s2 =>
      match execSolStmt s1 locals ctx s fuel' with
      | .continued locals' s' => execSolStmt s2 locals' ctx s' fuel'
      | other => other
    | .localAssign name e =>
      match evalSolExpr e locals ctx s with
      | some v =>
        let locals' : LocalEnv := fun n => if n == name then some v else locals n
        .continued locals' s
      | none => .reverted
    | .sstore slot e =>
      match evalSolExpr e locals ctx s with
      | some v => .continued locals (updateSlot s ctx.thisAddr slot (asUInt v))
      | none => .reverted
    | .require_ cond =>
      match evalSolExpr cond locals ctx s with
      | some v => if asBool v then .continued locals s else .reverted
      | none => .reverted
    | .ite cond thn els =>
      match evalSolExpr cond locals ctx s with
      | some v =>
        if asBool v then execSolStmt thn locals ctx s fuel'
        else execSolStmt els locals ctx s fuel'
      | none => .reverted
    | .return_ e =>
      match evalSolExpr e locals ctx s with
      | some v => .returned v s
      | none => .reverted
    | .transfer recipient amount =>
      match evalSolExpr recipient locals ctx s, evalSolExpr amount locals ctx s with
      | some rv, some av =>
        let recipAddr := asAddr rv
        let amt := asUInt av
        let contractBal := (s.accounts ctx.thisAddr).balance
        if amt.toNat ≤ contractBal.toNat then
          let recipBal := (s.accounts recipAddr).balance
          if recipBal.toNat + amt.toNat < 2 ^ 256 then
            let s1 := updateBalance s ctx.thisAddr (contractBal - amt)
            let s2 := updateBalance s1 recipAddr (recipBal + amt)
            .continued locals s2
          else .reverted
        else .reverted
      | _, _ => .reverted
