/-
  SolState — World state, call context, and execution monad.

  Models EVM storage as slot-addressed uint256 maps,
  accounts with balances, and a state monad with revert semantics.
-/
import ContractVerif.SolTypes
import Mathlib.Logic.Function.Basic

namespace SolState
open SolTypes

/-- Storage: maps slot (UInt256) to value (UInt256). -/
structure Storage where
  slots : UInt256 → UInt256
  deriving Inhabited

/-- Account: balance + storage. -/
structure Account where
  balance : UInt256
  storage : Storage
  deriving Inhabited

/-- World state: maps addresses to accounts. -/
structure WorldState where
  accounts : Address → Account
  deriving Inhabited

/-- Call context: caller, msg.value, contract address. -/
structure CallCtx where
  caller : Address
  value : UInt256
  thisAddr : Address

/-- Execution result: success with value and new state, or revert. -/
inductive ExecResult (α : Type) where
  | success (val : α) (state : WorldState)
  | revert
  deriving Inhabited

/-- Execution monad: WorldState → ExecResult. -/
def SolM (α : Type) := WorldState → ExecResult α

instance : Monad SolM where
  pure a := fun s => .success a s
  bind ma f := fun s =>
    match ma s with
    | .success a s' => f a s'
    | .revert => .revert

/-- Revert execution (require failure). -/
def revert_ : SolM α := fun _ => .revert

/-- Require: revert if condition is false. -/
def require_ (cond : Bool) : SolM Unit :=
  if cond then pure () else revert_

/-- Read a storage slot from the contract's account. -/
def sload (ctx : CallCtx) (slot : UInt256) : SolM UInt256 :=
  fun s => .success ((s.accounts ctx.thisAddr).storage.slots slot) s

/-- Write a storage slot in the contract's account. -/
def sstore (ctx : CallCtx) (slot : UInt256) (val : UInt256) : SolM Unit :=
  fun s =>
    let acct := s.accounts ctx.thisAddr
    let storage' := { acct.storage with slots := Function.update acct.storage.slots slot val }
    let acct' := { acct with storage := storage' }
    .success () { accounts := Function.update s.accounts ctx.thisAddr acct' }

/-- Transfer ETH from contract to recipient. -/
def transfer_ (ctx : CallCtx) (recipient : Address) (amount : UInt256) : SolM Unit :=
  fun s =>
    let contractAcct := s.accounts ctx.thisAddr
    if amount.toNat ≤ contractAcct.balance.toNat then
      let contractAcct' := { contractAcct with
        balance := contractAcct.balance - amount }
      let recipientAcct := s.accounts recipient
      -- Check for overflow on recipient balance
      if recipientAcct.balance.toNat + amount.toNat < 2 ^ 256 then
        let recipientAcct' := { recipientAcct with
          balance := recipientAcct.balance + amount }
        .success () {
          accounts := Function.update
            (Function.update s.accounts ctx.thisAddr contractAcct')
            recipient recipientAcct'
        }
      else .revert
    else .revert

/-- Helper: set a storage slot value (for building initial states). -/
def setSlot (s : WorldState) (addr : Address) (slot : UInt256) (val : UInt256) : WorldState :=
  let acct := s.accounts addr
  let storage' := { acct.storage with slots := Function.update acct.storage.slots slot val }
  let acct' := { acct with storage := storage' }
  { accounts := Function.update s.accounts addr acct' }

/-- Helper: set an account balance (for building initial states). -/
def setBalance (s : WorldState) (addr : Address) (bal : UInt256) : WorldState :=
  let acct := s.accounts addr
  let acct' := { acct with balance := bal }
  { accounts := Function.update s.accounts addr acct' }

end SolState
