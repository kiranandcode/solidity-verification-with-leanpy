/-
  ContractModel — execution-path representation of Solidity contracts.

  Each function is modeled as a set of execution paths through its CFG,
  each with branch conditions and an ordered sequence of effects (checks,
  state writes, transfers, internal calls).

  Predicates on these paths let us formally verify structural properties
  like CEI ordering, reentrancy guards, access control, and value flow.
-/
namespace ContractModel

-- ═══════════════════════════════════════════
-- Parsed condition expression (from Slither's typed Expression AST)
-- ═══════════════════════════════════════════

inductive CondExpr where
  | var (name : String)
  | litBool (val : Bool)
  | litInt (val : Int)
  | litStr (val : String)
  | member (obj : CondExpr) (field : String)
  | index (arr : CondExpr) (idx : CondExpr)
  | not (inner : CondExpr)
  | and (l r : CondExpr)
  | or (l r : CondExpr)
  | eq (l r : CondExpr)
  | neq (l r : CondExpr)
  | lt (l r : CondExpr)
  | le (l r : CondExpr)
  | gt (l r : CondExpr)
  | ge (l r : CondExpr)
  | add (l r : CondExpr)
  | sub (l r : CondExpr)
  | mul (l r : CondExpr)
  | div (l r : CondExpr)
  | call (func : String) (args : List CondExpr)
  | typeConv (typ : String) (inner : CondExpr)
  deriving BEq, Repr

-- ═══════════════════════════════════════════
-- Payoff expression AST (for game return values)
-- ═══════════════════════════════════════════

inductive PayoffExpr where
  | param (idx : Nat)
  | lit (val : Int)
  | add (l r : PayoffExpr)
  | sub (l r : PayoffExpr)
  | mul (l r : PayoffExpr)
  | div (l r : PayoffExpr)
  deriving BEq, DecidableEq, Repr

-- ═══════════════════════════════════════════
-- Game configuration (only for payoff functions)
-- ═══════════════════════════════════════════

structure GameConfig where
  actionNames : List String    -- ["aD", "bD"]
  playerNames : List String    -- ["_alice", "_bob"]
  paramNames : List String     -- ["s", "b"]
  deriving BEq, DecidableEq, Repr

-- ═══════════════════════════════════════════
-- Core types
-- ═══════════════════════════════════════════

inductive TransferKind | eth | nft | burn
  deriving BEq, DecidableEq, Repr

inductive Effect
  | check (condition : CondExpr)
  | write (field : String) (expr : String)
  | transfer (recipient : String) (amount : String) (kind : TransferKind)
  | call (funcName : String)
  deriving BEq, Repr

structure ExecPath where
  conditions : List (CondExpr × Bool)
  effects : List Effect
  returnValue : Option PayoffExpr := none
  deriving BEq, Repr

structure FuncRepr where
  name : String
  modifiers : List String
  paths : List ExecPath
  isPayable : Bool
  gameConfig : Option GameConfig := none
  deriving BEq, Repr

structure ContractRepr where
  name : String
  functions : List FuncRepr
  solcMajor : Nat
  solcMinor : Nat
  inheritsReentrancyGuard : Bool
  guardEntryValue : Nat
  guardDuringValue : Nat
  deriving BEq, Repr

-- ═══════════════════════════════════════════
-- CondExpr predicates (mutual recursion for termination)
-- ═══════════════════════════════════════════

mutual
/-- Does this expression reference a variable name? -/
def condMentions : CondExpr → String → Bool
  | .var n, name => n == name
  | .litBool _, _ | .litInt _, _ | .litStr _, _ => false
  | .member e f, name => condMentions e name || name == f
  | .index a i, name => condMentions a name || condMentions i name
  | .not inner, name => condMentions inner name
  | .and l r, name | .or l r, name
  | .eq l r, name | .neq l r, name
  | .lt l r, name | .le l r, name
  | .gt l r, name | .ge l r, name
  | .add l r, name | .sub l r, name
  | .mul l r, name | .div l r, name
    => condMentions l name || condMentions r name
  | .call _ args, name => condMentionsList args name
  | .typeConv _ inner, name => condMentions inner name

def condMentionsList : List CondExpr → String → Bool
  | [], _ => false
  | e :: es, name => condMentions e name || condMentionsList es name
end

-- ═══════════════════════════════════════════
-- Path query helpers
-- ═══════════════════════════════════════════

private def enumerate (l : List α) : List (Nat × α) :=
  go l 0
where
  go : List α → Nat → List (Nat × α)
  | [], _ => []
  | a :: as, i => (i, a) :: go as (i + 1)

def findIdx? (effects : List Effect) (p : Effect → Bool) : Option Nat :=
  (enumerate effects).find? (fun (_, e) => p e) |>.map Prod.fst

def findAllIdxs (effects : List Effect) (p : Effect → Bool) : List Nat :=
  (enumerate effects).filterMap (fun (i, e) => if p e then some i else none)

def pathHasCond (path : ExecPath) (cond : CondExpr) (branch : Bool) : Bool :=
  path.conditions.any fun (c, b) => c == cond && b == branch

def onPathsWhere (f : FuncRepr) (cond : CondExpr) (branch : Bool)
    (p : List Effect → Bool) : Bool :=
  f.paths.all fun path =>
    if pathHasCond path cond branch then p path.effects else true

def onAllPaths (f : FuncRepr) (p : List Effect → Bool) : Bool :=
  f.paths.all fun path => p path.effects

def onSomePath (f : FuncRepr) (p : List Effect → Bool) : Bool :=
  f.paths.any fun path => p path.effects

-- ═══════════════════════════════════════════
-- Effect classifiers
-- ═══════════════════════════════════════════

def isExternal : Effect → Bool
  | .transfer _ _ _ => true
  | _ => false

def isWrite : Effect → Bool
  | .write _ _ => true
  | _ => false

-- ═══════════════════════════════════════════
-- Structural predicates
-- ═══════════════════════════════════════════

def hasExtCallBeforeWrite (f : FuncRepr) : Bool :=
  f.paths.any fun path =>
    match findIdx? path.effects isExternal,
          (findAllIdxs path.effects isWrite).getLast? with
    | some ci, some wi => ci < wi
    | _, _ => false

def allGuarded (c : ContractRepr) (funcNames : List String) : Bool :=
  funcNames.all fun nm =>
    c.functions.any fun f => f.name == nm && f.modifiers.any (· == "nonReentrant")

def guardBlocks (c : ContractRepr) : Bool :=
  c.inheritsReentrancyGuard && c.guardDuringValue != c.guardEntryValue

def ceiSafe (c : ContractRepr) (funcNames : List String) : Bool :=
  funcNames.all fun nm =>
    c.functions.any fun f => f.name == nm &&
      (!hasExtCallBeforeWrite f || f.modifiers.any (· == "nonReentrant"))

def accessControlled (c : ContractRepr) (funcNames : List String)
    (modifier : String := "onlyOwner") : Bool :=
  funcNames.all fun nm =>
    c.functions.any fun f => f.name == nm && f.modifiers.any (· == modifier)

def overflowSafe (c : ContractRepr) : Bool :=
  c.solcMajor > 0 || c.solcMinor >= 8

-- ═══════════════════════════════════════════
-- Value flow predicates (path-aware)
-- ═══════════════════════════════════════════

def refundBeforeWrite (f : FuncRepr) (field : String) : Bool :=
  onAllPaths f fun effects =>
    match findIdx? effects (fun e => match e with
            | .transfer _ a .eth => a == field | _ => false),
          findIdx? effects (fun e => match e with
            | .write fld _ => fld == field | _ => false) with
    | some ti, some wi => ti < wi
    | none, _ => true
    | _, none => true

def settlesOnCondition (f : FuncRepr) (cond : CondExpr) (field : String) : Bool :=
  onPathsWhere f cond true fun effects =>
    effects.any fun e => match e with
      | .transfer _ a .eth => a == field | _ => false

def nftToRecipient (f : FuncRepr) (cond : CondExpr) (branch : Bool) (recipient : String) : Bool :=
  onPathsWhere f cond branch fun effects =>
    effects.any fun e => match e with
      | .transfer r _ .nft => r == recipient | _ => false

def hasCheckMentioning (f : FuncRepr) (field : String) : Bool :=
  onAllPaths f fun effects =>
    effects.any fun e => match e with
      | .check cond => condMentions cond field | _ => false

def getFunc (c : ContractRepr) (name : String) : Option FuncRepr :=
  c.functions.find? fun f => f.name == name

-- ═══════════════════════════════════════════
-- Phase and transfer predicates
-- ═══════════════════════════════════════════

/-- Every path of f checks the phase field. -/
def phaseGuarded (f : FuncRepr) (phaseField : String) : Bool :=
  onAllPaths f fun effects =>
    effects.any fun e => match e with
      | .check cond => condMentions cond phaseField | _ => false

/-- Every path of f calls calledFunc before any ETH transfer. -/
def callsBeforeTransfer (f : FuncRepr) (calledFunc : String) : Bool :=
  onAllPaths f fun effects =>
    match findIdx? effects (fun e => match e with
            | .call name => name == calledFunc | _ => false),
          findIdx? effects isExternal with
    | some ci, some ti => ci < ti
    | some _, none => true   -- calls func, no transfer (ok)
    | none, none => true     -- neither (vacuously true)
    | none, some _ => false  -- transfer without calling func

/-- Only the named functions contain ETH transfers. -/
def onlyFuncTransfers (c : ContractRepr) (funcNames : List String) : Bool :=
  c.functions.all fun f =>
    funcNames.any (· == f.name) ||
    f.paths.all fun p =>
      p.effects.all fun e => match e with
        | .transfer _ _ .eth => false | _ => true

-- ═══════════════════════════════════════════
-- Game model well-formedness (sorry-free, for native_decide)
--
-- The CM-suffixed functions below (evalCondBoolCM, getPlayerFromCondCM,
-- pathMatchesProfileCM) duplicate logic from GamePure.lean. This is
-- intentional: GamePure imports GameExt which imports FormalizingGameTheory,
-- introducing sorry's that block native_decide. Keeping these copies in
-- ContractModel.lean ensures the well-formedness predicates remain sorry-free.
-- See also: GamePure.lean evalCondBool / getPlayerFromCond / pathMatchesProfile.
-- ═══════════════════════════════════════════

/-- Evaluate a CondExpr under a boolean variable assignment. -/
def evalCondBoolCM (assign : List (String × Bool)) : CondExpr → Option Bool
  | .var name => (assign.find? (·.1 == name)).map (·.2)
  | .litBool v => some v
  | .not inner => (evalCondBoolCM assign inner).map (!·)
  | .and l r => do let lv ← evalCondBoolCM assign l
                   let rv ← evalCondBoolCM assign r; pure (lv && rv)
  | .or l r => do let lv ← evalCondBoolCM assign l
                  let rv ← evalCondBoolCM assign r; pure (lv || rv)
  | _ => none

/-- Extract player index from an equality condition. -/
def getPlayerFromCondCM : CondExpr → List String → Option Nat
  | .eq (.var a) (.var b), vars =>
    match vars.findIdx? (· == b) with
    | some idx => some idx
    | none => vars.findIdx? (· == a)
  | _, _ => none

/-- Does this path match a given (actions, player) profile? -/
def pathMatchesProfileCM (conds : List (CondExpr × Bool)) (cfg : GameConfig)
    (actions : List Bool) (playerIdx : Nat) : Bool :=
  let actionAssign := cfg.actionNames.zip actions
  conds.all fun (cond, branch) =>
    match evalCondBoolCM actionAssign cond with
    | some v => v == branch
    | none =>
      match getPlayerFromCondCM cond cfg.playerNames with
      | some matchIdx => (matchIdx == playerIdx) == branch
      | none => true

/-- Generate all boolean lists of a given length. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).flatMap fun bs => [false :: bs, true :: bs]

/-- Every action profile has a matching path with a defined return value,
    for every player. -/
def payoffExhaustive (f : FuncRepr) : Bool :=
  match f.gameConfig with
  | none => false
  | some cfg =>
    let profiles := allBoolLists cfg.actionNames.length
    profiles.all fun actions =>
      List.range cfg.playerNames.length |>.all fun pidx =>
        f.paths.any fun p =>
          pathMatchesProfileCM p.conditions cfg actions pidx && p.returnValue.isSome

/-- No two paths give conflicting return values for the same profile/player. -/
def payoffDeterministic (f : FuncRepr) : Bool :=
  match f.gameConfig with
  | none => false
  | some cfg =>
    let profiles := allBoolLists cfg.actionNames.length
    profiles.all fun actions =>
      List.range cfg.playerNames.length |>.all fun pidx =>
        let matching := f.paths.filter fun p =>
          pathMatchesProfileCM p.conditions cfg actions pidx
        matching.length ≤ 1 ||
          matching.all fun p =>
            p.returnValue == (matching.head?).bind (·.returnValue)

/-- Check if every atom in a boolean formula is either an action variable
    or a player equality check. Compound connectives (and/or/not) are
    recursively decomposed. -/
def condFullyResolved (actionNames : List String) (playerNames : List String) : CondExpr → Bool
  | .var name => actionNames.any (· == name)
  | .litBool _ => true
  | .not inner => condFullyResolved actionNames playerNames inner
  | .and l r => condFullyResolved actionNames playerNames l &&
                condFullyResolved actionNames playerNames r
  | .or l r => condFullyResolved actionNames playerNames l &&
               condFullyResolved actionNames playerNames r
  | .eq (.var a) (.var b) =>
    -- Either both are action vars, or one is a player var
    (actionNames.any (· == a) && actionNames.any (· == b)) ||
    (getPlayerFromCondCM (.eq (.var a) (.var b)) playerNames).isSome
  | _ => false

/-- Every branch condition in the payoff function is fully resolved:
    every atomic sub-expression is an action variable or player check.
    When this holds, `pathMatchesProfileCM` never hits `| none => true`. -/
def noUnrelatedBranches (f : FuncRepr) : Bool :=
  match f.gameConfig with
  | none => false
  | some cfg =>
    f.paths.all fun p =>
      p.conditions.all fun (cond, _) =>
        condFullyResolved cfg.actionNames cfg.playerNames cond

end ContractModel
