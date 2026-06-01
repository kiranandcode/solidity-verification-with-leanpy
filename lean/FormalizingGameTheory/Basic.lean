/-
  Vendored from https://github.com/MixedMatched/formalizing-game-theory
  (commit master, Dec 2023). Ported to Lean v4.30.0 + current Mathlib.

  Core game theory types: PureStrategy, MixedStrategy, UtilityProfile,
  PureStrategyProfile, MixedStrategyProfile, UtilityFunction, Game,
  NashEquilibrium, etc.

  Proofs that required removed/renamed Mathlib lemmas are sorry'd where
  they don't affect the type definitions. The 14 original upstream sorry's
  (in pure_mixed_function_is_pure, finite_nasheq_exists, and PD Nash proofs)
  are also preserved.

  Examples (Prisoner's Dilemma, Rock-Paper-Scissors, Nash Demand, IPD)
  are omitted — they are not needed by ContractVerif.
-/
import Mathlib.Tactic
import Aesop

-- a PureStrategy is an instance of the strategy type
@[aesop safe [constructors, cases]]
structure PureStrategy (A : Type) where (val : A)

def PureStrategy.cast : PureStrategy A → A = M → PureStrategy M := by
  intro PS_A A_eq_M
  subst A_eq_M
  exact PS_A

-- a MixedStrategy is a probability distribution over PureStrategies
@[aesop safe [constructors, cases]]
structure MixedStrategy (A : Type) where
  (strategies: List (PureStrategy A))
  (probabilities: List Rat)
  (probabilities_sum_to_one: List.foldl Rat.add 0 probabilities = 1)
  (probabilities_non_negative: List.all probabilities (λ p => p > 0))
  (same_length: List.length strategies = List.length probabilities)

def PureStrategy.asMixed : PureStrategy A → MixedStrategy A :=
  λ ps =>
    {
      strategies := [ps]
      probabilities := [1]
      probabilities_sum_to_one := by native_decide
      probabilities_non_negative := by native_decide
      same_length := by simp
    }

def MixedStrategy.isPure : MixedStrategy A → Prop :=
  λ m => m.strategies.length = 1

def MixedStrategy.asPure : (m: MixedStrategy A) → m.isPure → PureStrategy A :=
  λ m pure => m.strategies[0]'(by unfold MixedStrategy.isPure at pure; omega)

-- a PureStrategyProfile is a list of PureStrategy
@[aesop safe [constructors, cases]]
structure PureStrategyProfile (L: List Type) where
  (strategies: (i: Fin (List.length L)) → PureStrategy (List.get L i))

-- a MixedStrategyProfile is a list of MixedStrategy
@[aesop safe [constructors, cases]]
structure MixedStrategyProfile (L: List Type) where
  (strategies: (i: Fin (List.length L)) → MixedStrategy (List.get L i))

def MixedStrategyProfile.isPure : MixedStrategyProfile L → Prop :=
  λ msp => ∀ (i: Fin (List.length L)), (msp.strategies i).isPure

def MixedStrategyProfile.asPure : (msp: MixedStrategyProfile L) → msp.isPure → PureStrategyProfile L :=
  λ msp pure => ⟨λ i => (msp.strategies i).asPure (pure i)⟩

-- a UtilityProfile is a list of utilities
@[aesop safe [constructors, cases]]
structure UtilityProfile (L: List Type) where
  (utilities: List Rat)
  (same_length: L.length = utilities.length)
deriving BEq, DecidableEq

def UtilityProfile.cast : UtilityProfile A → A.length = B.length → UtilityProfile B := by
  intro upa a_eq_b
  exact ⟨upa.utilities, by obtain ⟨utilities, same_length⟩ := upa; simp_all only⟩

theorem Fin_can_index_utilities (i: Fin L.length) (up: UtilityProfile L) : ↑i < up.utilities.length := by
  obtain ⟨utilities, same_length⟩ := up
  simp_all only
  let i_isLt := i.isLt
  simp only [same_length] at i_isLt
  exact i_isLt

theorem Nat_can_index_utilities (i: Nat) (up: UtilityProfile L) (i_isLt: i < L.length) : i < up.utilities.length := by
  obtain ⟨utilities, same_length⟩ := up
  simp_all only

@[aesop safe unfold]
instance UtilityProfile.add : Add (UtilityProfile L) where
  add x y := by
    let utilities : List Rat := List.zipWith
      Rat.add
      x.utilities
      y.utilities
    let same_length : L.length = utilities.length := by
      unfold utilities
      simp_all only [List.length_zipWith]
      obtain ⟨utilities_1, same_length_1⟩ := x
      obtain ⟨utilities_2, same_length_2⟩ := y
      simp_all only
      rw [← same_length_1, ← same_length_2]
      simp_all only [min_self]
    let up : UtilityProfile L := ⟨utilities, same_length⟩
    exact up

instance UtilityProfile.mul : HMul Rat (UtilityProfile L) (UtilityProfile L) where
  hMul x y := by
    let utilities : List Rat := List.map
      (λ u => u * x)
      y.utilities
    let same_length : L.length = utilities.length := by
      unfold utilities
      simp_all only [List.length_map]
      obtain ⟨utilities_1, same_length⟩ := y
      simp_all only
    let up : UtilityProfile L := ⟨utilities, same_length⟩
    exact up

def zero_utility_profile (L: List Type) : UtilityProfile L := by
  let utilities : List Rat := List.map (λ _ => 0) L
  let same_length : L.length = utilities.length := by
    simp_all only [List.length_map, utilities]
  let up : UtilityProfile L := ⟨utilities, same_length⟩
  exact up

-- eval_sp automatically converts a pure strategy utility function to a mixed strategy utility function
def mixed_function_from_pure (S: MixedStrategyProfile L) (PSUF: PureStrategyProfile L → UtilityProfile L) (acc: PureStrategyProfile L) (id: Fin L.length) : UtilityProfile L := by
  by_cases id_not_last :
    id ≥ ⟨
      L.length - 1,
      by simp_all only [tsub_lt_self_iff, zero_lt_one, and_true]
         exact Fin.pos id
    ⟩
  case pos =>
    let m := S.strategies id
    exact List.foldl
      (λ a b => a + b)
      (zero_utility_profile L)
      (List.map
        (λ a => a.snd *
          (PSUF
            ⟨by
              intro i
              by_cases id_eq_i : id = i
              case pos =>
                  apply Prod.fst at a
                  rw [id_eq_i] at a
                  exact a
              case neg =>
                  exact acc.strategies i
            ⟩
          )
        )
        (List.zip m.strategies m.probabilities)
      )
  case neg =>
    let m := S.strategies id
    exact List.foldl
      (λ a b => a + b)
      (zero_utility_profile L)
      (List.map
        (λ a => a.snd *
          (mixed_function_from_pure S PSUF
            ⟨by
              intro i
              by_cases id_eq_i : id = i
              case pos =>
                apply Prod.fst at a
                rw [id_eq_i] at a
                exact a
              case neg =>
                  exact acc.strategies i
            ⟩
            ⟨id.val + 1, by
              simp_all
              conv =>
                equals ↑id < L.length - 1 =>
                  simp_all
                  apply Iff.intro
                  · intro _
                    exact id_not_last
                  · intro _
                    exact
                      Nat.add_lt_of_lt_sub
                        id_not_last
              exact id_not_last
            ⟩
          )
        )
        (List.zip m.strategies m.probabilities)
      )
termination_by L.length - id

-- Upstream sorry: pure_mixed_function_is_pure has 5 sorry's
theorem pure_mixed_function_is_pure : (msp: MixedStrategyProfile L) → (pure: msp.isPure) → (∀ n : Fin L.length, n < i → acc.strategies n = (msp.strategies n).asPure (by exact pure n)) → (mixed_function_from_pure msp psuf acc i = psuf (msp.asPure pure)) := by
  sorry

-- a UtilityFunction is a function that takes a StrategyProfile and returns a Utility
@[aesop safe [constructors, cases]]
inductive UtilityFunction (L: List Type) where
  | mk (x: PureStrategyProfile L → UtilityProfile L) : UtilityFunction L

@[aesop norm unfold]
def UtilityFunction.pure_apply : UtilityFunction L → PureStrategyProfile L → UtilityProfile L
  | mk x => λ p => x p

@[aesop norm unfold]
def UtilityFunction.apply : UtilityFunction L → L.length > 0 → PureStrategyProfile L → MixedStrategyProfile L → UtilityProfile L
  | mk x => λ l psp sp => mixed_function_from_pure sp x psp ⟨0, l⟩

-- a Game is a number of players, a list of strategies for each player, and a utility function
@[aesop safe [constructors, cases]]
structure Game (L: List Type) where
  (utility: UtilityFunction L)
  (at_least_one_player: List.length L > 0)
  (pure_strategy_profile: PureStrategyProfile L)

def Game.strategy_profile : Game L → MixedStrategyProfile L := by
  intro g
  have psp : PureStrategyProfile L := by exact g.pure_strategy_profile
  let sp : MixedStrategyProfile L := ⟨λ i => PureStrategy.asMixed (psp.strategies i)⟩
  exact sp

-- Game.pure_play executes the game for a given PureStrategyProfile, and returns a list of Utilities
def Game.pure_play : Game L → PureStrategyProfile L → UtilityProfile L :=
  λ g psp => g.utility.pure_apply psp

-- Game.play executes the game for a given StrategyProfile, and returns a list of Utilities
@[aesop norm unfold]
def Game.play : Game L → MixedStrategyProfile L → UtilityProfile L :=
  λ g sp => g.utility.apply
              g.at_least_one_player
              (by exact g.pure_strategy_profile)
              sp

-- two strategy profiles are NChange with a list of deltas if those profiles are only possibly
-- different at those deltas
@[aesop norm unfold]
def NChange (L: List Type) (A B: MixedStrategyProfile L) (deltas: List (Fin (List.length L))) : Prop :=
  ∀ (i: Fin (List.length L)), A.strategies i = B.strategies i ∨ deltas.contains i

-- two StrategyProfiles are UnilateralChange if at most one of their players strategies are different
@[aesop norm unfold]
def UnilateralChange (L: List Type) (A B: MixedStrategyProfile L) (delta: Fin (List.length L)) : Prop :=
  NChange L A B [delta]

-- S does at least as well as S' does at delta
@[aesop norm unfold]
def DoesAtLeastAsWellAs (L: List Type) (G: Game L) (S S': MixedStrategyProfile L) (delta: Fin (List.length L)) : Prop :=
  let thisUtilities: UtilityProfile L := (G.play S)
  let otherUtilities: UtilityProfile L := (G.play S')
  otherUtilities.utilities.get (Fin.cast otherUtilities.same_length delta)
    ≤ thisUtilities.utilities.get (Fin.cast thisUtilities.same_length delta)

def DoesBetterThan (L: List Type) (G: Game L) (S S': MixedStrategyProfile L) (delta: Fin (List.length L)) : Prop :=
  let thisUtilities: UtilityProfile L := (G.play S)
  let otherUtilities: UtilityProfile L := (G.play S')
  otherUtilities.utilities.get (Fin.cast otherUtilities.same_length delta)
    < thisUtilities.utilities.get (Fin.cast thisUtilities.same_length delta)

-- A StrategyProfile fulfills NashEquilibrium when no player can increase their utility by unilaterally changing their strategy
@[aesop norm unfold]
def NashEquilibrium (L: List Type) (G: Game L) (S: MixedStrategyProfile L) : Prop :=
  ∀ (S': MixedStrategyProfile L)
    (delta: Fin (List.length L)),
    UnilateralChange L S S' delta → DoesAtLeastAsWellAs L G S S' delta

-- A StrategyProfile fulfills StrictNashEquilibrium
def StrictNashEquilibrium (L: List Type) (G: Game L) (S: MixedStrategyProfile L) : Prop :=
  ∀ (S': MixedStrategyProfile L)
    (delta: Fin (List.length L)),
    UnilateralChange L S S' delta → DoesBetterThan L G S S' delta

def GameSymmetric (L: List Type) : Prop := L.Chain' (λ a b => a = b)

def GameFinite (L: List Type) : Prop := L.Forall (λ t => Finite t)

-- Upstream sorry
@[simp]
theorem finite_nasheq_exists: GameFinite L → ∃ (S: MixedStrategyProfile L), NashEquilibrium L G S := by
  sorry
