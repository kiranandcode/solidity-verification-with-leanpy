# Design: Verification of Game-Theoretic Properties in Smart Contracts

## Overview

This tool formally verifies game-theoretic properties of Solidity smart
contracts. The user annotates a contract with a small DSL declaring the
game structure (players, strategies, payoffs), and the tool
automatically extracts a payoff matrix, generates proof obligations, and
discharges them in Lean 4. The whole pipeline runs in one command.

The architecture follows the weakest precondition generation (wpgen)
pattern from program verification. A wpgen walks a program's control
flow and produces, for each path, a verification condition (VC) that is
sufficient to guarantee the desired property holds. If all VCs are
provable, the property holds for all executions.

## The Annotation DSL

The annotations form a lightweight DSL embedded in Solidity comments.
They declare the game structure without specifying execution order or
proof strategy. The DSL abstracts over the details of how extraction
works and how proofs are constructed. The user focuses on what the game
*is*, and the tool handles the rest.

Two modes exist:

**Bool-action mode** (simple contracts like Prisoner's Dilemma):
```solidity
// @verif player alice = _alice
// @verif player bob = _bob
// @verif param s
// @verif constraint s > 0
// @verif action cooperate=false defect=true
// @verif payoff(alice, bob)
// @verif check strict_dominance(cooperate, alice)
```

**Settlement mode** (continuous-value contracts like auctions):
```solidity
// @verif player bidder1 = bidder
// @verif player bidder2 = bidder
// @verif param v
// @verif param r
// @verif constraint v > 0
// @verif action_fn bid = createBid
// @verif settle _settleAuction
// @verif value nounNFT = v
// @verif check nash(bid, bid)
```

The settlement annotations tell the extractor that payoff logic is
spread across two functions (action function writes state, settlement
function reads state and transfers value). The tool traces the state
link between them.

## The Extraction as a WPGen

### Bool-action path

For simple contracts, the payoff function has a single entry point and
returns a uint256 representing each player's entitlement. The CFG walk
is a classical symbolic execution:

1. Build a symbolic environment mapping IR variables to expressions
   over declared parameters.
2. DFS through the CFG. At each branch, record the path condition. At
   each return, record the symbolic return expression.
3. Map each (path_conditions, return_expr) pair to a cell in the payoff
   matrix using the annotation-derived strategy map.

Each path through the payoff function yields one entry in the matrix.
The path conditions partition the strategy space (which combination of
bool actions is true), and the return expression gives the payoff in
terms of the declared parameters.

This is the wpgen step. Walking the CFG and collecting (conditions,
expressions) pairs is structurally identical to computing weakest
preconditions over an imperative program. The "specification" is the
game-theoretic property, and the "verification conditions" are the Lean
goals produced from the extracted matrix.

### Settlement path

For continuous-value contracts, the payoff logic lives in value
transfers (ETH sends, NFT transfers) rather than return values. The
extraction traces state written by the action function and read by the
settlement function, then walks the settlement CFG collecting transfer
operations instead of return expressions.

The key difference is the introduction of continuous free variables. In
an English auction, if both players bid, the winning bid amount is a
free rational variable `a` constrained by `a >= r` (reserve) and
`a <= v` (rational bidder). The extracted game has payoff expressions
parameterised over this continuous variable, and the generated Lean
goals universally quantify over it.

## Verification Condition Generation

Given an extracted `ExtractedGame` and a list of `@verif check`
annotations, the tool generates proof obligations. Each property
(Nash equilibrium, Pareto optimality, strict dominance, welfare
maximisation) decomposes into a set of inequalities over the payoff
expressions.

For Nash equilibrium at profile `(s1, s2)`:
```
For each player i, for each alternative strategy s':
  payoff_i(s1, s2) >= payoff_i(profile with s' for player i)
```

Each inequality becomes a Lean goal of the form:
```lean
∀ (v r a : ℚ), v > 0 → r > 0 → v > r → a ≥ r → a ≤ v → v - a ≥ 0
```

The universal quantification over all parameters and constraints is the
"weakest precondition" that guarantees the property. The tactic
`linarith` discharges it, because all payoff expressions in our domain
reduce to linear arithmetic over rationals.

## Proof Discharge

The Lean bridge loads a pre-built kernel (via lean.py) with Mathlib's
rational arithmetic available. For each obligation:

1. `goal_create(goal_string)` creates an open proof state.
2. `try_tactic("intro v r a h0 h1 h2 h3; linarith")` attempts to
   close it.

If all obligations close, the property is verified. The proof is
machine-checked by the Lean kernel, so soundness reduces to Lean's
type theory.

## Design Principles (DSL Perspective)

The annotation DSL follows the principles from build-systems-style DSL
design:

1. **Underspecification as power.** The user declares *what* the game
   structure is, not *how* to verify it. The tool chooses the
   extraction strategy, the proof decomposition, and the tactic. Like
   Make inferring build order from dependencies.

2. **Domain-specific conciseness.** A `@verif check nash(bid, bid)`
   annotation expands into multiple universally-quantified Lean goals
   with appropriate intro/linarith tactics. The user never sees Lean
   syntax.

3. **Two modes, one interface.** Bool-action and settlement extraction
   are dispatched internally based on which annotations are present.
   The user writes annotations appropriate to their contract and the
   tool picks the right path. The `check` annotations work identically
   in both modes.

4. **Constructive rules.** Each property generator has a clear
   specification: given a game and arguments, produce a list of
   obligations such that if all obligations hold, the property is
   guaranteed. The decomposition rules correspond directly to the
   game-theoretic definitions.

## File Map

```
eth_verif/
  annotations.py     — DSL parser (regex-based, attaches to next decl)
  slither_extract.py — wpgen: CFG walk producing symbolic payoff matrix
  payoff_matrix.py   — ExtractedGame dataclass (the intermediate repr)
  properties.py      — VC generator: game + check → Lean obligations
  lean_bridge.py     — proof discharge via lean.py kernel
  cli.py             — one-command entry point
  report.py          — terminal output formatting
```

## Taxonomy of the Approach

Framing this tool within the program verification landscape:

| Aspect | This tool |
|--------|-----------|
| Program | Solidity smart contract |
| Specification | Game-theoretic property (Nash, Pareto, ...) |
| WPGen | Slither CFG walk collecting symbolic payoff exprs |
| Verification conditions | `∀ params, constraints → inequality` |
| Prover | Lean 4 kernel via lean.py (`linarith`) |
| Soundness | Lean's type theory (CIC) |
| Automation | Fully automatic (annotation → verified) |
| Domain restriction | Linear arithmetic over rationals |

The domain restriction to linear arithmetic is what makes full
automation possible. Payoff expressions in mechanism design are
typically linear combinations of stakes, bids, and values. By
restricting to this fragment, `linarith` can always decide the goals,
and we get push-button verification without user-written proofs.
