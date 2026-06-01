# Verification Condition Generation

This document describes how `eth-verif` extracts game-theoretic
structure from Solidity contracts and generates formal verification
conditions in Lean 4. The pipeline is a translation from an imperative
smart contract into a 2×2 normal-form game, followed by the
generation of universally-quantified proof obligations over the
symbolic payoff matrix — each discharged by Lean's `linarith` tactic.

## Overview

The pipeline has three phases:

```
                     Slither               VCGen                  Lean 4
  contract.sol  ─────────────>  ExtractedGame  ──────────>  Proof Obligations
                  (symbolic                      (∀-quant.       │
                   execution)                     props)         │
                                                                 ▼
                                                            linarith / kernel
```

**Phase 1 (Extraction):** The contract author declares game structure
via `// @verif` NatSpec annotations — parameters, actions, players,
constraints, and the payoff function. Slither parses the Solidity
source into a CFG. We walk the CFG of the annotated payoff function,
tracking symbolic expressions through assignments and branches,
producing a payoff matrix parameterized by the declared parameters.

**Phase 2 (VCGen):** The symbolic payoff matrix is translated into 13
proof obligations (grouped into 6 properties) — each a
universally-quantified proposition over ℚ with the contract's
parameter constraints as hypotheses.

**Phase 3 (Discharge):** Each obligation is sent to the Lean 4 kernel
(via lean.py's `goal_create`/`try_tactic` API) and discharged by
`intro` + `linarith`.

## Phase 1: Extraction from Solidity

### Annotation syntax

The contract author declares game structure using `// @verif`
comment annotations. These are regular `//` comments (not `///`
NatSpec) so `solc` ignores them entirely.

| Directive | Attaches to | Purpose |
|-----------|-------------|---------|
| `param <sym>` | next state variable | Declares a symbolic parameter name |
| `action <strat>=<bool> ...` | next bool state variable | Declares strategy-to-value mapping |
| `player <name> = <var>` | free-standing | Maps player name to address variable |
| `constraint <expr>` | free-standing | Declares a constraint on parameters |
| `payoff(<p1>, <p2>)` | next function | Declares the payoff function and player ordering |

`param`, `action`, and `payoff` attach to the **next** Solidity
declaration (variable or function). `player` and `constraint` are
free-standing (no attachment needed).

Example:

```solidity
// @verif player alice = _alice
// @verif player bob = _bob
// @verif constraint s > 0
// @verif constraint b > 0
// @verif constraint b < s
contract PrisonersDilemmaMechanism {

    // @verif param s
    uint256 private immutable _stakeWei;

    // @verif param b
    uint256 private constant _BURN_UNILATERAL_WEI = ...;

    // @verif action cooperate=false defect=true
    bool private _aliceAction;

    // @verif action cooperate=false defect=true
    bool private _bobAction;

    // @verif payoff(alice, bob)
    function _entitlement(address who) internal view returns (uint256) { ... }
}
```

### Validation

The annotation parser enforces:
- Exactly 1 `payoff`, exactly 2 `action`, exactly 2 `player`, ≥1 `param`, ≥1 `constraint`
- All actions have the same strategy names
- Player names in `payoff(...)` match declared `player` annotations
- Symbols in constraints are declared via `param`
- No duplicate param symbols

### Extraction rules

We define the extraction judgement as:

```
  AnnotatedContract ⊢ (params, constraints, payoffs)
```

Where `params` is a list of symbolic parameter names (from `param`
annotations), `constraints` is a list of inequalities (from
`constraint` annotations), and `payoffs` is a 2×2 matrix of symbolic
expressions (from the CFG walk of the annotated payoff function).

#### Rule 1: Parameter identification

```
  @verif param <sym> on variable v
 ────────────────────────────────────[ExtractParam]
  v.name ↦ sym ∈ params
```

Parameters are identified by explicit `@verif param` annotations.
The author chooses the symbolic name directly (e.g., `s` for
`_stakeWei`, `b` for `_BURN_UNILATERAL_WEI`).

#### Rule 2: Constraint declaration

```
  @verif constraint <expr>
 ────────────────────────────────────[ExtractConstraint]
  expr ∈ constraints
```

Constraints are declared directly by the contract author using the
symbolic parameter names from `param` annotations.

#### Rule 3: Symbolic expression tracking

```
  ir : Assignment(lhs, rhs)
  rhs ∈ dom(env) ∨ rhs ∈ state_map
 ──────────────────────────────────────[SymAssign]
  env[lhs] := sym(rhs)

  ir : Binary(lhs, left, op, right)
  op ∈ {+, -, *, /}
 ──────────────────────────────────────[SymBinary]
  env[lhs] := sym(left) op sym(right)
```

We build a symbolic environment `env : VarName → SymExpr` by walking
the IR of the payoff function. Each assignment and binary operation
extends the environment. This propagates symbolic parameter names
through intermediate computations.

#### Rule 4: Payoff matrix construction

```
  path = DFS(payoff_func.entry, ∅)
  path.conditions ⊢ (alice_defects, bob_defects)
  path.conditions ⊢ player
  path.return_expr = e
 ──────────────────────────────────────[ExtractPayoff]
  payoffs[(strat(alice_defects), strat(bob_defects))][player] := e
```

A DFS over the CFG collects `(path_conditions, return_expr)` pairs.
Path conditions are branch outcomes on action variables (identified
by `@verif action` annotations). Each condition pattern maps to a
strategy profile using the annotation's `strategy_map`:

| CFG condition       | Alice | Bob   |
|---------------------|-------|-------|
| `!aD && !bD` = true | C     | C     |
| `aD && bD` = true   | D     | D     |
| `!aD && bD` = true  | C     | D     |
| `aD && !bD` = true  | D     | C     |

When the payoff function dispatches on `who == _alice`, the
`@verif player` annotations determine which player's payoff is
being returned.

### Concrete example

For `inmemory.sol` with `@verif param s` on `_stakeWei` and
`@verif param b` on `_BURN_UNILATERAL_WEI`:

```
Declared constraints (@verif constraint):
  s > 0, b > 0, b < s

Payoff matrix:
         Bob: C          Bob: D
Alice: C  (s, s)          (s + s - b, 0)
Alice: D  (0, s + s - b)  (s / 2, s / 2)
```

## Phase 2: Verification Condition Generation

Given an `ExtractedGame` with parameters `p₁ ... pₙ`, constraints
`C₁ ... Cₘ`, and payoff matrix entries `CC₁, CC₂, CD₁, CD₂, DC₁,
DC₂, DD₁, DD₂`, we generate the following 6 properties (decomposed
into 13 proof obligations).

Each obligation is a universally-quantified proposition:

```
∀ (p₁ ... pₙ : ℚ), C₁ → C₂ → ... → Cₘ → φ
```

### Property 1: Strict dominance of cooperation (Player 1)

Cooperation is a strictly dominant strategy for Player 1: regardless
of Player 2's action, Player 1 always strictly prefers to cooperate.

```
  payoffs = (CC, CD, DC, DD)
 ──────────────────────────────────────────────[StrictDomP1]
  ⊢ CC₁ > DC₁ ∧ CD₁ > DD₁

Decomposed:
  coop_dom_p1_a:  ∀ params, constraints → CC₁ > DC₁
  coop_dom_p1_b:  ∀ params, constraints → CD₁ > DD₁
```

### Property 2: Strict dominance of cooperation (Player 2)

Symmetric to Property 1 for Player 2.

```
  payoffs = (CC, CD, DC, DD)
 ──────────────────────────────────────────────[StrictDomP2]
  ⊢ CC₂ > CD₂ ∧ DC₂ > DD₂

Decomposed:
  coop_dom_p2_a:  ∀ params, constraints → CC₂ > CD₂
  coop_dom_p2_b:  ∀ params, constraints → DC₂ > DD₂
```

### Property 3: (C,C) is a pure-strategy Nash equilibrium

No player can improve their payoff by unilaterally deviating from
(C,C). Player 1 cannot gain by switching to D (holding Player 2 at
C), and symmetrically for Player 2.

```
  payoffs = (CC, CD, DC, DD)
 ──────────────────────────────────────────────[NashCC]
  ⊢ CC₁ ≥ DC₁ ∧ CC₂ ≥ CD₂

Decomposed:
  nash_p1:  ∀ params, constraints → CC₁ ≥ DC₁
  nash_p2:  ∀ params, constraints → CC₂ ≥ CD₂
```

Note: strict dominance (Property 1–2) implies Nash (Property 3),
but we verify both independently as they are distinct
game-theoretic concepts.

### Property 4: (C,C) is Pareto-optimal

No outcome Pareto-dominates (C,C). An outcome `X` Pareto-dominates
`Y` iff all players weakly prefer `X` and at least one strictly
prefers `X`:

```
  ParetoDominates(X, Y) ≜ X₁ ≥ Y₁ ∧ X₂ ≥ Y₂ ∧ (X₁ > Y₁ ∨ X₂ > Y₂)
```

Pareto-optimality of (C,C) is the negation of Pareto-dominance by
every other outcome:

```
  payoffs = (CC, CD, DC, DD)
 ──────────────────────────────────────────────[ParetoCC]
  ⊢ ¬ParetoDominates(CD, CC)
  ∧ ¬ParetoDominates(DC, CC)
  ∧ ¬ParetoDominates(DD, CC)

Decomposed:
  pareto_cc_vs_cd:  ∀ params, constraints →
    ¬(CD₁ ≥ CC₁ ∧ CD₂ ≥ CC₂ ∧ (CD₁ > CC₁ ∨ CD₂ > CC₂))
  pareto_cc_vs_dc:  ∀ params, constraints →
    ¬(DC₁ ≥ CC₁ ∧ DC₂ ≥ CC₂ ∧ (DC₁ > CC₁ ∨ DC₂ > CC₂))
  pareto_cc_vs_dd:  ∀ params, constraints →
    ¬(DD₁ ≥ CC₁ ∧ DD₂ ≥ CC₂ ∧ (DD₁ > CC₁ ∨ DD₂ > CC₂))
```

### Property 5: (D,D) is NOT Pareto-optimal

(C,C) Pareto-dominates (D,D), witnessing that mutual defection is
socially suboptimal:

```
  payoffs = (CC, DD)
 ──────────────────────────────────────────────[DDNotPareto]
  ⊢ CC₁ ≥ DD₁ ∧ CC₂ ≥ DD₂ ∧ (CC₁ > DD₁ ∨ CC₂ > DD₂)

  dd_not_pareto:  ∀ params, constraints →
    CC₁ ≥ DD₁ ∧ CC₂ ≥ DD₂ ∧ (CC₁ > DD₁ ∨ CC₂ > DD₂)
```

### Property 6: (C,C) maximizes social welfare

Social welfare is the sum of all players' payoffs. (C,C) achieves
weakly greater social welfare than every other outcome:

```
  SW(X) ≜ X₁ + X₂

  payoffs = (CC, CD, DC, DD)
 ──────────────────────────────────────────────[MaxWelfare]
  ⊢ SW(CC) ≥ SW(CD) ∧ SW(CC) ≥ SW(DC) ∧ SW(CC) ≥ SW(DD)

Decomposed:
  welfare_cc_cd:  ∀ params, constraints → CC₁ + CC₂ ≥ CD₁ + CD₂
  welfare_cc_dc:  ∀ params, constraints → CC₁ + CC₂ ≥ DC₁ + DC₂
  welfare_cc_dd:  ∀ params, constraints → CC₁ + CC₂ ≥ DD₁ + DD₂
```

### Concrete obligations for `inmemory.sol`

With `CC = (s, s)`, `CD = (s + s - b, 0)`, `DC = (0, s + s - b)`,
`DD = (s/2, s/2)` and constraints `s > 0, b > 0, b < s`:

| # | Obligation | Lean proposition |
|---|-----------|------------------|
| 1a | `coop_dom_p1_a` | `s > 0` |
| 1b | `coop_dom_p1_b` | `s + s - b > s / 2` |
| 2a | `coop_dom_p2_a` | `s > 0` |
| 2b | `coop_dom_p2_b` | `s + s - b > s / 2` |
| 3a | `nash_p1` | `s ≥ 0` |
| 3b | `nash_p2` | `s ≥ 0` |
| 4a | `pareto_cc_vs_cd` | `¬(s + s - b ≥ s ∧ 0 ≥ s ∧ ...)` |
| 4b | `pareto_cc_vs_dc` | `¬(0 ≥ s ∧ s + s - b ≥ s ∧ ...)` |
| 4c | `pareto_cc_vs_dd` | `¬(s/2 ≥ s ∧ s/2 ≥ s ∧ ...)` |
| 5  | `dd_not_pareto` | `s ≥ s/2 ∧ s ≥ s/2 ∧ (s > s/2 ∨ s > s/2)` |
| 6a | `welfare_cc_cd` | `s + s ≥ s + s - b + 0` |
| 6b | `welfare_cc_dc` | `s + s ≥ 0 + (s + s - b)` |
| 6c | `welfare_cc_dd` | `s + s ≥ s/2 + s/2` |

## Phase 3: Proof Discharge

### Primary: lean.py kernel

Each obligation is sent to the Lean 4 kernel via lean.py:

```python
state = kernel.goal_create("∀ (s b : ℚ), s > 0 → ... → CC₁ > DC₁")
result = state.try_tactic("intro s b h0 h1 h2 h3; linarith")
assert result.state.is_solved()
```

The tactic strategy for each obligation type:

| Property | Tactic |
|----------|--------|
| Dominance (1, 2) | `intro params hyps; linarith` |
| Nash (3) | `intro params hyps; linarith` |
| Pareto-optimal (4) | `intro params hyps; intro h; have := h.2.1; linarith` or `intro params hyps; intro h; have := h.1; linarith` |
| DD not Pareto (5) | `intro params hyps; exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩` |
| Social welfare (6) | `intro params hyps; linarith` |

The Pareto negation obligations require destructing the conjunction
hypothesis `h` to extract a contradictory inequality into the
context before `linarith` can close the goal. The DD-not-Pareto
obligation constructs a witness for the existential (disjunction)
via `Or.inl`.

### Soundness

The verification is sound in the following sense:

1. **Lean's kernel is trusted.** Every proof obligation is checked by
   Lean 4's type-theoretic kernel (the Calculus of Inductive
   Constructions). A theorem that type-checks is a valid derivation.

2. **The extraction is a model.** The symbolic payoff matrix is an
   abstract interpretation of the contract's payoff function. The
   model faithfully represents the contract's branching structure
   under the assumption that Slither's CFG is correct, that the
   `@verif` annotations correctly identify game structure, and that
   the payoff function's control flow depends only on the two action
   booleans.

3. **The properties are standard.** Strict dominance, Nash
   equilibrium, Pareto optimality, and social welfare maximization
   are standard solution concepts from game theory.

The gap between the model and the contract is the extraction phase.
The verification proves that *if* the payoff matrix is as extracted,
*then* the game-theoretic properties hold for all valid parameter
instantiations.

## Lean Formalization

The Lean side provides the type-theoretic scaffolding. The key
definitions live in `ContractVerif.GameExt` (extending the vendored
`FormalizingGameTheory.Basic` library):

- `CoopDefectGame := Game [Bool, Bool]` — a 2-player game where each
  player's strategy set is `Bool` (true = cooperate, false = defect).
- `mkTwoByTwo (cc cd dc dd : ℚ × ℚ) : CoopDefectGame` — constructs a
  game from four payoff pairs.
- `purePayoff (g) (p1 p2 : Bool) : UtilityProfile` — extracts the
  utility profile for a pure strategy play.
- `coopStrictlyDominatesP1/P2`, `ccIsNash`, `ccParetoOptimal`,
  `ddNotParetoOptimal`, `ccMaxSocialWelfare` — the six property
  definitions.

The `CooperationMechanismVerified` structure in
`ContractVerif.Obligations` bundles all six properties as a
dependent record — a contract is verified iff all fields can be
inhabited.

```lean
structure CooperationMechanismVerified (g : CoopDefectGame) where
  coop_dom_p1     : g.coopStrictlyDominatesP1
  coop_dom_p2     : g.coopStrictlyDominatesP2
  nash_cc         : g.ccIsNash
  pareto_cc       : g.ccParetoOptimal
  dd_not_pareto   : g.ddNotParetoOptimal
  social_welfare  : g.ccMaxSocialWelfare
```

## Settlement Mode: Auction Contracts

Settlement-mode contracts follow a different pattern from bool-action
contracts: players call an action function that writes shared state,
and a separate settlement function distributes value based on that
state.

Two verification approaches are available for settlement contracts:

1. **Game-model mode** (legacy): Builds a 2-player payoff matrix from
   action effects and settlement paths. Requires `player`, `value`,
   `assume`, and `check` annotations. See git history for details.

2. **Property mode** (recommended): Extracts constraints directly
   from the contract and verifies user-written logical properties.
   No game model, no payoff matrix.

### Property mode

Property mode drops the game model entirely. Instead of players,
strategies, and payoff matrices, it extracts what the contract
actually enforces (`require` constraints, state write equalities)
and lets the domain expert write properties directly against those.

#### Annotation syntax

| Directive | Purpose |
|-----------|---------|
| `param <sym>` | Declares a symbolic parameter |
| `constraint <expr>` | Declares a constraint on parameters |
| `action_fn <strategy> = <func>` | Map action strategy to its function |
| `settle <func>` | Settlement function (optional, informational) |
| `property <name>: <proposition>` | Logical property to verify |

The `property` directive's proposition can use:
- Declared param symbols (`v`, `r`)
- Action cost symbol (strategy name from `action_fn`, e.g. `bid`)
- State field names from extracted writes (e.g. `amount`)
- Lean arithmetic/logic operators (`>=`, `<=`, `>`, `<`, `=`, `->`)

ASCII operators `>=`, `<=`, `->` are converted to `≥`, `≤`, `→` for
Lean.

Conditionals go INSIDE the property (not as global assumptions):
```solidity
// @verif property buyer_surplus: bid <= v -> v - bid >= 0
```

#### Extraction

The extraction proceeds as follows:

1. **Action effect analysis.** The action function's CFG is walked to
   extract `require` constraints (e.g. `msg.value >= reservePrice`)
   and state writes (e.g. `auction.amount = msg.value`). The cost
   variable (`msg.value`) is symbolized to the action strategy name
   (`bid`).

2. **Constraint collection.** Require constraints become extracted
   hypotheses (e.g. `bid >= r`). Numeric state writes become
   definitions (e.g. `amount = bid`). Address writes are skipped.

3. **Settlement walk** (optional). If `@verif settle` is present,
   the settlement CFG is walked for informational path summaries.
   This does not affect the proof obligations.

#### Goal generation

Each property generates one Lean goal:

```
∀ (params action_vars state_vars : ℚ),
  constraints → extracted_constraints → definitions → proposition
```

All discharged by `intro ...; linarith`.

### The Nouns auction (property mode)

The Nouns auction (`NounsAuctionHouse.sol`) is annotated with
parameters `r` (reserve price, attached to `reservePrice`) and `p`
(bid increment percentage, attached to `minBidIncrementPercentage`),
constraints `r > 0`, `p >= 0`, and action function `createBid`
(strategy `bid`).

The extraction produces:

```
Parameters: r, p
Constraints: r > 0, p >= 0
Extracted (require): bid >= r
                     bid >= prev_amount + ((prev_amount * p) / 100)
Extracted (state):   amount = bid
```

The `prev_amount` variable is auto-introduced by symbolizing struct
field accesses: `_auction.amount` in the increment `require`
constraint becomes `prev_amount`, representing the auction state
*before* the current bid.

Seven properties are verified:

| Property | Lean Goal | Why non-trivial |
|----------|-----------|----------------|
| `bid_monotonicity` | `... → prev_amount ≥ 0 → bid ≥ prev_amount` | Nonlinear: must deduce `prev_amount * p / 100 ≥ 0` from product of non-negatives |
| `strict_increase` | `... → prev_amount > 0 → p > 0 → bid > prev_amount` | Nonlinear: `prev_amount * p / 100 > 0` from product of positives |
| `amount_monotonicity` | `... → prev_amount ≥ 0 → amount ≥ prev_amount` | Chains `amount = bid` through monotonicity |
| `revenue_at_least_reserve` | `... → amount ≥ r` | Chains `amount = bid ≥ r` (2 extracted facts) |
| `revenue_positive` | `... → amount > 0` | Chains `amount = bid ≥ r > 0` (3 facts) |
| `refund_no_loss` | `... → prev_amount ≥ 0 → bid - prev_amount ≥ 0` | Contract's net ETH change per bid is non-negative |
| `min_increment` | `... → prev_amount ≥ 0 → amount - prev_amount ≥ prev_amount * p / 100` | The minimum step size guarantee |

Properties `bid_monotonicity`, `strict_increase`, `refund_no_loss`,
and `min_increment` require nonlinear arithmetic (`nlinarith`) because
they reason about the product `prev_amount * p`. The increment check
`bid >= prev_amount + prev_amount * p / 100` with `p >= 0` and
`prev_amount >= 0` implies `bid >= prev_amount` — but this requires
recognizing that the product of two non-negative rationals is
non-negative, which `linarith` cannot do.

All seven goals are discharged by `intros; nlinarith`.
