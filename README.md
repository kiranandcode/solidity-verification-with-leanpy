# eth-verif

Formal verification of game-theoretic and structural properties in
Solidity smart contracts. One command extracts a contract's execution
model via Slither, generates proof obligations, and discharges them
in the Lean 4 kernel using `native_decide` on concrete BitVec 256
values.

```
  contract.sol ──Slither──> IRFunc ──compileIR──> SolStmt ──exec──> native_decide ✓
                 (IR dump)          (verified      (EVM        (Lean kernel
                                     Lean)         model)       decides)
```

The tool handles two contract families. **Bool-action games** model
contracts where each player picks a boolean strategy and a view
function computes payoffs — prisoner's dilemma, stag hunt, chicken.
**Auction games** model contracts where players submit continuous bids
that modify shared state — English auctions with reserve prices,
increment requirements, and refund logic.

Both families go through the same trusted pipeline: Slither IR is
serialized to a Lean `IRFunc`, the verified `compileIR` compiler
translates it to `SolStmt`, and `execSolStmt` evaluates it against a
concrete world state. Properties are checked by Lean's kernel via
`native_decide` — no tactic scripts, no sorry, no gaps.

## Quick start

```bash
pip install -e .
verify-pd inmemory.sol          # 21/21
verify-pd staghunt.sol          # 19/19
verify-pd chicken.sol           # 19/19
verify-pd contracts/nouns/src/NounsAuctionHouse.sol  # 22/22
```

Example output for the Nouns auction:

```
  Extracting execution paths with Slither...
       Functions: initialize, settleCurrentAndCreateNewAuction, ...
         createBid: 8 path(s)
         _settleAuction: 4 path(s)

  Generating structural proof obligations...
       8 structural properties

  Analyzing auction contract with Slither...
       Action function: createBid

  Serializing Slither IR to Lean IRFunc...
  Translating to Lean SolStmt...

  Generating auction proof obligations...
       13 auction properties

  Verifying 22 properties in Lean...

=== Verification Report ===
  [+] Reentrancy protected: createBid, ...: VERIFIED
  [+] Access controlled (onlyOwner): pause, ...: VERIFIED
  [+] Overflow safe (solc >= 0.8): VERIFIED
  [+] CEI safe (guarded): createBid: VERIFIED
  [+] Translation validation: compileIR matches emitted SolStmt: VERIFIED
  [+] Bid monotonicity: new amount >= previous amount: VERIFIED
  [+] Revenue >= reserve: amount >= reservePrice: VERIFIED
  [+] Per-bid solvency: contract balance >= auction amount: VERIFIED
  [+] Amount updated: auction.amount = msg.value after bid: VERIFIED
  ...

  22/22 properties verified.
```

## How it works

### Trust chain

Every verified property bottoms out in the Lean 4 kernel. The trust
chain is:

```
Slither → Python (serialize IR) → IRFunc (data)
       → compileIR (verified Lean compiler) → SolStmt
       → execSolStmt (verified Lean evaluator) → concrete result
       → native_decide (Lean kernel) ✓
```

The Python side is split into a trusted serializer (`ir_serialize.py`,
~150 lines of field access) and an untrusted translator
(`sol_translate.py`). The translator's output is validated by
`compileIR` in Lean — if they disagree, the translation validation
obligation fails and the report shows it.

### Annotation-driven extraction

Contract authors declare verification targets using `// @verif`
annotations. These are regular Solidity comments invisible to `solc`.

Two extraction modes:

**Bool-action mode** — each player's action is a boolean state
variable, a single view function computes payoffs by branching on
those booleans. The tool derives a 2x2 game and checks Nash
equilibria, dominance, Pareto optimality, welfare maximisation.

**Auction mode** — players call an action function (e.g. `createBid`)
that modifies shared state. The tool executes the function's compiled
`SolStmt` with concrete bid values and checks monotonicity, solvency,
reserve enforcement, refund correctness via `AuctionGame` predicates.

### Structural verification

Independent of the game model, path-aware structural properties are
verified by extracting the contract's CFG into a Lean `ContractRepr`
and checking predicates with `native_decide`:

- **reentrancy_protected** — functions use nonReentrant modifier
- **access_controlled** — functions use onlyOwner or similar
- **overflow_safe** — solc >= 0.8 (built-in overflow checks)
- **cei_pattern** — checks-effects-interactions ordering
- **refund_integrity** — refund amount matches recorded bid
- **settlement_pays_amount** — settlement transfers auction amount
- **reserve_enforced** — bids below reserve price are rejected

Protocol properties (only_func_transfers, phase_guarded,
calls_before_transfer) are auto-injected when the contract structure
warrants them.

## Annotation reference

| Directive | Purpose |
|-----------|---------|
| `player <name> = <var>` | Map player name to address variable |
| `param <sym>` | Declare symbolic parameter (attaches to next state var) |
| `constraint <expr>` | Parameter constraint (hypothesis) |
| `action <s1>=<bool> <s2>=<bool>` | Map strategies to booleans (bool-action mode) |
| `payoff(<p1>, <p2>)` | Declare payoff function (bool-action mode) |
| `action_fn <strategy> = <func>` | Map strategy to action function (auction mode) |
| `settle <func>` | Declare settlement function (auction mode) |
| `check <property>(args...)` | Request game property verification |
| `property <name>: <proposition>` | Declare arithmetic property (auction mode) |
| `structural <check>: <funcs>` | Request structural property verification |

## Verified properties by contract

| Contract | Properties | Result |
|----------|-----------|--------|
| inmemory.sol (Prisoner's Dilemma) | 2 structural + 6 protocol + 3 well-formedness + 1 translation + 6 game + 1 solvency + 2 user-stated | 21/21 |
| staghunt.sol | 2 structural + 6 protocol + 3 well-formedness + 1 translation + 4 game + 1 solvency + 2 user-stated | 19/19 |
| chicken.sol | 2 structural + 6 protocol + 3 well-formedness + 1 translation + 5 game + 1 solvency + 1 user-stated | 19/19 |
| NounsAuctionHouse.sol | 8 structural + 1 protocol + 1 translation + 12 auction game | 22/22 |
| **Total** | | **81/81** |

## Project structure

```
eth_verif/
  cli.py                 CLI entry point (verify-pd command)
  annotations.py         @verif annotation parser and validator
  ir_serialize.py        Slither IR → Lean IRFunc (trusted serializer)
  sol_translate.py       Slither IR → Lean SolStmt (untrusted, validated by compileIR)
  evm_properties.py      Game property generation (translation + game + solvency)
  auction_properties.py  Auction property generation (AuctionGame predicates)
  structural_extract.py  CFG DFS → Lean ContractRepr
  structural_properties.py  Structural proof obligation generation
  storage_layout.py      Storage slot computation (with struct field offsets)
  lean_bridge.py         Lean 4 kernel interface via lean.py
  report.py              Terminal output formatting

lean/
  ContractVerif/
    IRData.lean          Slither IR data types (IRFunc, IROp, IRVarRef)
    CompileIR.lean       Verified IR→SolStmt compiler
    SolTypes.lean        EVM value types (UInt256, Address, SolVal)
    SolState.lean        World state, storage, balances, transfers
    SolExpr.lean         Expression evaluator + statement executor
    EVMGame.lean         2x2 game derivation + Bool predicates
    AuctionGame.lean     Auction game execution + Bool predicates
    ContractModel.lean   Structural contract representation + predicates
    Arith.lean           Mathlib tactic imports

contracts/               Annotated Solidity contracts
```

## Requirements

- Python 3.10+
- [Slither](https://github.com/crytic/slither)
- [Lean 4](https://leanprover.github.io/) v4.29.1
- [Foundry](https://getfoundry.sh/) (solc)
- [lean.py](https://github.com/BasisResearch/lean.py)
