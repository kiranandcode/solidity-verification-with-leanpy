/-
  EVMGame — Revert-aware game theory over EVM execution.

  Derives 2×2 games from SolStmt execution with proper revert handling:
  a reverted execution yields a designated "revert payoff" (typically 0),
  modeling the real EVM behavior where failed transactions have no effect.
-/
import ContractVerif.SolExpr

set_option linter.dupNamespace false

namespace EVMGame
open SolTypes SolState SolExpr

/-- Outcome of executing a player's action in an EVM game. -/
inductive GameOutcome where
  | played (balance : UInt256)   -- successful execution: player's resulting balance
  | reverted                     -- transaction reverted
  deriving DecidableEq, Repr, BEq

/-- A 2-player EVM game: maps (action₁, action₂) to outcomes for each player. -/
structure EVMGame where
  /-- Outcome for player 1 given both actions. -/
  outcome1 : Bool → Bool → GameOutcome
  /-- Outcome for player 2 given both actions. -/
  outcome2 : Bool → Bool → GameOutcome

/-- Derive a 2-player EVM game by executing a payoff function.

  - `stmt` : the compiled SolStmt for the payoff function
  - `slot1`, `slot2` : storage slots for player 1 and player 2 action booleans
  - `p1`, `p2`, `contract` : addresses
  - `initState` : initial world state (balances, storage)
  - `fuel` : execution fuel bound

  For each (a1, a2) profile, writes the action booleans to storage,
  executes the statement, and extracts each player's resulting balance. -/
def deriveEVMGame (stmt : SolStmt) (slot1 slot2 : UInt256)
    (p1 p2 contract : Address) (initState : WorldState)
    (fuel : Nat := 1000) : EVMGame :=
  let run (a1 a2 : Bool) : WorldState × StmtResult :=
    -- Write action booleans to storage
    let s0 := setSlot initState contract slot1 (boolToUInt a1)
    let s1 := setSlot s0 contract slot2 (boolToUInt a2)
    let ctx : CallCtx := { caller := p1, value := 0, thisAddr := contract }
    let emptyLocals : LocalEnv := fun _ => none
    (s1, execSolStmt stmt emptyLocals ctx s1 fuel)
  { outcome1 := fun a1 a2 =>
      match (run a1 a2).2 with
      | .continued _ s' | .returned _ s' => .played (s'.accounts p1).balance
      | .reverted => .reverted
  , outcome2 := fun a1 a2 =>
      match (run a1 a2).2 with
      | .continued _ s' | .returned _ s' => .played (s'.accounts p2).balance
      | .reverted => .reverted
  }

/-- Derive a 2-player EVM game from a payoff VIEW function.

  The function takes a player address as parameter `paramName` and
  returns the payoff as a uint256. This models Solidity view functions
  like `_entitlement(address who)` that compute payoffs without
  modifying state.

  For each (a1, a2, player) triple: writes action bools to storage,
  sets up locals with the player address, executes, extracts return value. -/
def deriveReturnGame (stmt : SolStmt) (slot1 slot2 : UInt256)
    (paramName : String) (p1 p2 contract : Address) (initState : WorldState)
    (fuel : Nat := 1000) : EVMGame :=
  let run (a1 a2 : Bool) (player : Address) : GameOutcome :=
    let s0 := setSlot initState contract slot1 (boolToUInt a1)
    let s1 := setSlot s0 contract slot2 (boolToUInt a2)
    let ctx : CallCtx := { caller := player, value := 0, thisAddr := contract }
    let locals : LocalEnv := fun n =>
      if n == paramName then some (.address player) else none
    match execSolStmt stmt locals ctx s1 fuel with
    | .returned v _ => .played (asUInt v)
    | .continued _ _ | .reverted => .reverted
  { outcome1 := fun a1 a2 => run a1 a2 p1
  , outcome2 := fun a1 a2 => run a1 a2 p2 }

/-- Utility as a natural number (0 for revert). -/
def outcomeVal : GameOutcome → Nat
  | .played b => b.toNat
  | .reverted => 0

/-! ### Game predicates -/

/-- Nash equilibrium at (a1, a2): no player benefits from unilateral deviation. -/
def isNashAt (g : EVMGame) (a1 a2 : Bool) : Prop :=
  (∀ a1', outcomeVal (g.outcome1 a1 a2) ≥ outcomeVal (g.outcome1 a1' a2)) ∧
  (∀ a2', outcomeVal (g.outcome2 a1 a2) ≥ outcomeVal (g.outcome2 a1 a2'))

/-- Strict dominance for player 1: strategy `s` always gives strictly higher payoff. -/
def strictDomP1 (g : EVMGame) (s : Bool) : Prop :=
  ∀ opp, outcomeVal (g.outcome1 s opp) > outcomeVal (g.outcome1 (!s) opp)

/-- Strict dominance for player 2: strategy `s` always gives strictly higher payoff. -/
def strictDomP2 (g : EVMGame) (s : Bool) : Prop :=
  ∀ opp, outcomeVal (g.outcome2 opp s) > outcomeVal (g.outcome2 opp (!s))

/-- Pareto optimal: no alternative profile Pareto-dominates (a1, a2). -/
def paretoAt (g : EVMGame) (a1 a2 : Bool) : Prop :=
  ∀ a1' a2',
    ¬(outcomeVal (g.outcome1 a1' a2') ≥ outcomeVal (g.outcome1 a1 a2) ∧
      outcomeVal (g.outcome2 a1' a2') ≥ outcomeVal (g.outcome2 a1 a2) ∧
      (outcomeVal (g.outcome1 a1' a2') > outcomeVal (g.outcome1 a1 a2) ∨
       outcomeVal (g.outcome2 a1' a2') > outcomeVal (g.outcome2 a1 a2)))

/-- NOT Pareto optimal: some alternative Pareto-dominates. -/
def notParetoAt (g : EVMGame) (a1 a2 : Bool) : Prop :=
  ∃ a1' a2',
    outcomeVal (g.outcome1 a1' a2') ≥ outcomeVal (g.outcome1 a1 a2) ∧
    outcomeVal (g.outcome2 a1' a2') ≥ outcomeVal (g.outcome2 a1 a2) ∧
    (outcomeVal (g.outcome1 a1' a2') > outcomeVal (g.outcome1 a1 a2) ∨
     outcomeVal (g.outcome2 a1' a2') > outcomeVal (g.outcome2 a1 a2))

/-- Maximum welfare: (a1, a2) maximizes total utility. -/
def maxWelfareAt (g : EVMGame) (a1 a2 : Bool) : Prop :=
  ∀ a1' a2',
    outcomeVal (g.outcome1 a1 a2) + outcomeVal (g.outcome2 a1 a2) ≥
    outcomeVal (g.outcome1 a1' a2') + outcomeVal (g.outcome2 a1' a2')

/-! ### Bool-valued predicates (for native_decide) -/

/-- Bool-valued Nash equilibrium check. -/
def isNashAtBool (g : EVMGame) (a1 a2 : Bool) : Bool :=
  (outcomeVal (g.outcome1 a1 a2) ≥ outcomeVal (g.outcome1 true a2) &&
   outcomeVal (g.outcome1 a1 a2) ≥ outcomeVal (g.outcome1 false a2)) &&
  (outcomeVal (g.outcome2 a1 a2) ≥ outcomeVal (g.outcome2 a1 true) &&
   outcomeVal (g.outcome2 a1 a2) ≥ outcomeVal (g.outcome2 a1 false))

/-- Bool-valued strict dominance for player 1. -/
def strictDomP1Bool (g : EVMGame) (s : Bool) : Bool :=
  outcomeVal (g.outcome1 s true) > outcomeVal (g.outcome1 (!s) true) &&
  outcomeVal (g.outcome1 s false) > outcomeVal (g.outcome1 (!s) false)

/-- Bool-valued strict dominance for player 2. -/
def strictDomP2Bool (g : EVMGame) (s : Bool) : Bool :=
  outcomeVal (g.outcome2 true s) > outcomeVal (g.outcome2 true (!s)) &&
  outcomeVal (g.outcome2 false s) > outcomeVal (g.outcome2 false (!s))

/-- Bool-valued Pareto optimality check. -/
def paretoAtBool (g : EVMGame) (a1 a2 : Bool) : Bool :=
  let dominated (a1' a2' : Bool) : Bool :=
    outcomeVal (g.outcome1 a1' a2') ≥ outcomeVal (g.outcome1 a1 a2) &&
    outcomeVal (g.outcome2 a1' a2') ≥ outcomeVal (g.outcome2 a1 a2) &&
    (outcomeVal (g.outcome1 a1' a2') > outcomeVal (g.outcome1 a1 a2) ||
     outcomeVal (g.outcome2 a1' a2') > outcomeVal (g.outcome2 a1 a2))
  !(dominated true true || dominated true false ||
    dominated false true || dominated false false)

/-- Bool-valued NOT Pareto optimal check. -/
def notParetoAtBool (g : EVMGame) (a1 a2 : Bool) : Bool :=
  !(paretoAtBool g a1 a2)

/-- Bool-valued maximum welfare check. -/
def maxWelfareAtBool (g : EVMGame) (a1 a2 : Bool) : Bool :=
  let total := outcomeVal (g.outcome1 a1 a2) + outcomeVal (g.outcome2 a1 a2)
  total ≥ outcomeVal (g.outcome1 true true) + outcomeVal (g.outcome2 true true) &&
  total ≥ outcomeVal (g.outcome1 true false) + outcomeVal (g.outcome2 true false) &&
  total ≥ outcomeVal (g.outcome1 false true) + outcomeVal (g.outcome2 false true) &&
  total ≥ outcomeVal (g.outcome1 false false) + outcomeVal (g.outcome2 false false)

/-- Total entitlements never exceed deposit for any action profile. -/
def solvencyBool (g : EVMGame) (deposit : Nat) : Bool :=
  let check (a1 a2 : Bool) : Bool :=
    outcomeVal (g.outcome1 a1 a2) + outcomeVal (g.outcome2 a1 a2) <= deposit
  check true true && check true false && check false true && check false false

/-- Symmetry: p1's payoff at (a1,a2) = p2's payoff at (a2,a1). -/
def symmetryBool (g : EVMGame) : Bool :=
  let check (a1 a2 : Bool) : Bool :=
    outcomeVal (g.outcome1 a1 a2) == outcomeVal (g.outcome2 a2 a1)
  check true true && check true false && check false true && check false false

/-- Payoff at specific profile >= threshold for a given player (0=p1, 1=p2). -/
def payoffAtLeastBool (g : EVMGame) (player : Nat) (a1 a2 : Bool) (threshold : Nat) : Bool :=
  let val := if player == 0 then outcomeVal (g.outcome1 a1 a2)
             else outcomeVal (g.outcome2 a1 a2)
  val >= threshold

end EVMGame
