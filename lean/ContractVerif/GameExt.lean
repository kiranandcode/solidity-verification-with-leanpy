/-
  Game theory extensions for 2×2 cooperation/defection games.

  Builds on the vendored formalizing-game-theory library (FormalizingGameTheory.Basic)
  which provides the core N-player game types (Game, PureStrategyProfile,
  MixedStrategyProfile, UtilityProfile, NashEquilibrium).

  We add:
  - CoopDefectGame — type alias for Game [Bool, Bool]
  - mkTwoByTwo — convenience constructor from payoff tuples
  - purePayoff — extract utility profile from a pure strategy play

  Generic predicates (isNashAt, strictDomP1/P2, paretoAt, maxWelfareAt)
  are defined in ContractVerif.GamePure alongside deriveGame.
-/
import FormalizingGameTheory.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! ### Type aliases for 2-player, 2-strategy games -/

/-- Strategy types for a 2-player cooperate/defect game. -/
abbrev CDStrategies : List Type := [Bool, Bool]

/-- A cooperate/defect game is a Game over [Bool, Bool].
    Convention: `true` = Cooperate, `false` = Defect. -/
abbrev CoopDefectGame := Game CDStrategies

/-! ### Convenience constructor -/

/-- Build a 2×2 game from four payoff pairs.
    Each pair is (player1_payoff, player2_payoff). -/
def mkTwoByTwo (cc cd dc dd : ℚ × ℚ) : CoopDefectGame :=
  {
    utility := ⟨fun S =>
      match (S.strategies ⟨0, by decide⟩).val, (S.strategies ⟨1, by decide⟩).val with
      | true,  true  => { utilities := [cc.1, cc.2], same_length := rfl }
      | true,  false => { utilities := [cd.1, cd.2], same_length := rfl }
      | false, true  => { utilities := [dc.1, dc.2], same_length := rfl }
      | false, false => { utilities := [dd.1, dd.2], same_length := rfl }⟩
    at_least_one_player := by decide
    pure_strategy_profile := ⟨fun i =>
      match i with
      | ⟨0, _⟩ => ⟨true⟩
      | ⟨1, _⟩ => ⟨true⟩⟩
  }

/-! ### Pure-strategy payoff extraction -/

/-- Extract the utility profile from a pure strategy play of a 2×2 game. -/
def CoopDefectGame.purePayoff (g : CoopDefectGame) (p1 p2 : Bool) : UtilityProfile CDStrategies :=
  g.pure_play ⟨fun i =>
    match i with
    | ⟨0, _⟩ => ⟨p1⟩
    | ⟨1, _⟩ => ⟨p2⟩⟩

/-! ### Reduction lemmas for purePayoff on mkTwoByTwo

These let `simp` reduce `(mkTwoByTwo cc cd dc dd).purePayoff p1 p2` to concrete
scalar ℚ values without traversing `UtilityFunction.pure_apply`. -/

@[simp] theorem purePayoff_ff_0 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff false false).utilities[0]! = dd.1 := rfl
@[simp] theorem purePayoff_ff_1 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff false false).utilities[1]! = dd.2 := rfl
@[simp] theorem purePayoff_ft_0 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff false true).utilities[0]! = dc.1 := rfl
@[simp] theorem purePayoff_ft_1 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff false true).utilities[1]! = dc.2 := rfl
@[simp] theorem purePayoff_tf_0 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff true false).utilities[0]! = cd.1 := rfl
@[simp] theorem purePayoff_tf_1 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff true false).utilities[1]! = cd.2 := rfl
@[simp] theorem purePayoff_tt_0 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff true true).utilities[0]! = cc.1 := rfl
@[simp] theorem purePayoff_tt_1 (cc cd dc dd : ℚ × ℚ) :
    ((mkTwoByTwo cc cd dc dd).purePayoff true true).utilities[1]! = cc.2 := rfl
