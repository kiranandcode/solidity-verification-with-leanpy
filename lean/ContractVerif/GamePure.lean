/-
  GamePure — derive a 2×2 game from a FuncRepr with parsed CondExpr conditions.

  The key insight: evaluation-based matching on CondExpr handles all cases,
  including else branches where conditions accumulate as false-branch ANDs.

  evalCondBool evaluates a CondExpr under a boolean variable assignment.
  pathMatchesProfile checks whether all conditions on a path are consistent
  with a given (actions, player) profile.  findPayoff iterates paths to
  find the matching payoff.  deriveGame produces a CoopDefectGame.
-/
import ContractVerif.ContractModel
import ContractVerif.GameExt

open ContractModel

-- ═══════════════════════════════════════════
-- Evaluate CondExpr under boolean variable assignment
--
-- NOTE: CM-suffixed copies of evalCondBool, getPlayerFromCond, and
-- pathMatchesProfile exist in ContractModel.lean for sorry-free
-- native_decide proofs. Keep both in sync when modifying logic.
-- ═══════════════════════════════════════════

/-- Evaluate a CondExpr under a boolean variable assignment.
    Returns none if the condition involves non-boolean terms. -/
@[simp] def evalCondBool (assign : List (String × Bool)) : CondExpr → Option Bool
  | .var name => (assign.find? (·.1 == name)).map (·.2)
  | .litBool v => some v
  | .not inner => (evalCondBool assign inner).map (!·)
  | .and l r => do let lv ← evalCondBool assign l
                   let rv ← evalCondBool assign r; pure (lv && rv)
  | .or l r => do let lv ← evalCondBool assign l
                  let rv ← evalCondBool assign r; pure (lv || rv)
  | _ => none

-- ═══════════════════════════════════════════
-- Extract player index from equality conditions
-- ═══════════════════════════════════════════

/-- Extract player index from an equality condition like (.eq (.var _) (.var playerName)). -/
@[simp] def getPlayerFromCond : CondExpr → List String → Option Nat
  | .eq (.var a) (.var b), vars =>
    match vars.findIdx? (· == b) with
    | some idx => some idx
    | none => vars.findIdx? (· == a)
  | _, _ => none

-- ═══════════════════════════════════════════
-- Path matching
-- ═══════════════════════════════════════════

/-- Does this path match a given (actions, player) profile?
    For each condition on the path:
      1. Try evaluating as boolean action condition → check consistency
      2. Try matching as player condition → check player index
      3. Neither → skip (unrelated condition like time checks) -/
@[simp] def pathMatchesProfile (conds : List (CondExpr × Bool)) (cfg : GameConfig)
    (actions : List Bool) (playerIdx : Nat) : Bool :=
  let actionAssign := cfg.actionNames.zip actions
  conds.all fun (cond, branch) =>
    match evalCondBool actionAssign cond with
    | some v => v == branch
    | none =>
      match getPlayerFromCond cond cfg.playerNames with
      | some matchIdx => (matchIdx == playerIdx) == branch
      | none => true

-- ═══════════════════════════════════════════
-- PayoffExpr evaluation
-- ═══════════════════════════════════════════

/-- Evaluate payoff expression with concrete parameter values. -/
@[simp] def evalPayoff (params : List ℚ) : PayoffExpr → ℚ
  | .param idx => params.getD idx 0
  | .lit val => (val : ℚ)
  | .add l r => evalPayoff params l + evalPayoff params r
  | .sub l r => evalPayoff params l - evalPayoff params r
  | .mul l r => evalPayoff params l * evalPayoff params r
  | .div l r => evalPayoff params l / evalPayoff params r

-- ═══════════════════════════════════════════
-- Find payoff for a (actions, player) profile
-- ═══════════════════════════════════════════

/-- Find payoff for a specific (actions, player) profile.
    Iterates paths, returns the first matching path's return value. -/
@[simp] def findPayoff (paths : List ExecPath) (cfg : GameConfig)
    (actions : List Bool) (playerIdx : Nat) : PayoffExpr :=
  match paths with
  | [] => .lit 0
  | p :: ps =>
    if pathMatchesProfile p.conditions cfg actions playerIdx
    then p.returnValue.getD (.lit 0)
    else findPayoff ps cfg actions playerIdx

-- ═══════════════════════════════════════════
-- Derive Game from FuncRepr
-- ═══════════════════════════════════════════

/-- Build a PureStrategyProfile for a 2-player Bool game. -/
def mkProfile2 (a b : Bool) : PureStrategyProfile CDStrategies :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => ⟨a⟩
    | ⟨1, _⟩ => ⟨b⟩⟩

/-- Derive a CoopDefectGame from a FuncRepr and parameter values.
    Evaluates all four action profiles for both players. -/
@[reducible] def deriveGame (func : FuncRepr) (params : List ℚ) : CoopDefectGame :=
  let cfg := func.gameConfig.getD ⟨[], [], []⟩
  mkTwoByTwo
    (evalPayoff params (findPayoff func.paths cfg [false,false] 0),
     evalPayoff params (findPayoff func.paths cfg [false,false] 1))
    (evalPayoff params (findPayoff func.paths cfg [false,true] 0),
     evalPayoff params (findPayoff func.paths cfg [false,true] 1))
    (evalPayoff params (findPayoff func.paths cfg [true,false] 0),
     evalPayoff params (findPayoff func.paths cfg [true,false] 1))
    (evalPayoff params (findPayoff func.paths cfg [true,true] 0),
     evalPayoff params (findPayoff func.paths cfg [true,true] 1))

-- ═══════════════════════════════════════════
-- Generic game predicates on CoopDefectGame
-- ═══════════════════════════════════════════

/-- A profile is a pure-strategy Nash equilibrium: no unilateral deviation improves payoff. -/
def CoopDefectGame.isNashAt (g : CoopDefectGame) (p1 p2 : Bool) : Prop :=
  let here := g.purePayoff p1 p2
  let devP1 := g.purePayoff (!p1) p2
  let devP2 := g.purePayoff p1 (!p2)
  here.utilities[0]! ≥ devP1.utilities[0]! ∧
  here.utilities[1]! ≥ devP2.utilities[1]!

/-- A strategy strictly dominates for Player 1: better regardless of opponent. -/
def CoopDefectGame.strictDomP1 (g : CoopDefectGame) (s : Bool) : Prop :=
  (g.purePayoff s true).utilities[0]! > (g.purePayoff (!s) true).utilities[0]! ∧
  (g.purePayoff s false).utilities[0]! > (g.purePayoff (!s) false).utilities[0]!

/-- A strategy strictly dominates for Player 2: better regardless of opponent. -/
def CoopDefectGame.strictDomP2 (g : CoopDefectGame) (s : Bool) : Prop :=
  (g.purePayoff true s).utilities[1]! > (g.purePayoff true (!s)).utilities[1]! ∧
  (g.purePayoff false s).utilities[1]! > (g.purePayoff false (!s)).utilities[1]!

/-- A profile is Pareto-optimal: no other outcome makes someone better off
    without making someone worse off. -/
def CoopDefectGame.paretoAt (g : CoopDefectGame) (p1 p2 : Bool) : Prop :=
  let ref := g.purePayoff p1 p2
  let r0 := ref.utilities[0]!
  let r1 := ref.utilities[1]!
  ∀ (a1 a2 : Bool),
    let alt := g.purePayoff a1 a2
    let a0' := alt.utilities[0]!
    let a1' := alt.utilities[1]!
    ¬(a0' ≥ r0 ∧ a1' ≥ r1 ∧ (a0' > r0 ∨ a1' > r1))

/-- A profile is NOT Pareto-optimal: some other outcome Pareto-dominates it. -/
def CoopDefectGame.notParetoAt (g : CoopDefectGame) (p1 p2 : Bool) : Prop :=
  let ref := g.purePayoff p1 p2
  let r0 := ref.utilities[0]!
  let r1 := ref.utilities[1]!
  ∃ (a1 a2 : Bool),
    let alt := g.purePayoff a1 a2
    let a0' := alt.utilities[0]!
    let a1' := alt.utilities[1]!
    a0' ≥ r0 ∧ a1' ≥ r1 ∧ (a0' > r0 ∨ a1' > r1)

/-- A profile maximizes social welfare (sum of payoffs). -/
def CoopDefectGame.maxWelfareAt (g : CoopDefectGame) (p1 p2 : Bool) : Prop :=
  let ref := g.purePayoff p1 p2
  let refW := ref.utilities[0]! + ref.utilities[1]!
  ∀ (a1 a2 : Bool),
    let alt := g.purePayoff a1 a2
    refW ≥ alt.utilities[0]! + alt.utilities[1]!

