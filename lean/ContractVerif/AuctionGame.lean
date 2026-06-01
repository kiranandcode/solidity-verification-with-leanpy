/-
  AuctionGame — Revert-aware auction verification over EVM execution.

  Models an English auction (e.g. NounsAuctionHouse) by executing
  createBid via execSolStmt with concrete bid values, then checking
  properties with native_decide.

  Analogous to EVMGame but for continuous-value auctions rather than
  2x2 bool-action games.
-/
import ContractVerif.SolExpr

namespace AuctionGame
open SolTypes SolState SolExpr

/-- Execute createBid with concrete parameters. -/
def executeBid (stmt : SolStmt) (contract : Address)
    (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256)
    (initState : WorldState) (fuel : Nat) : StmtResult :=
  let ctx : CallCtx := { caller := bidder, value := bidAmount, thisAddr := contract }
  let locals : LocalEnv := fun n =>
    if n == "block.timestamp" then some (.uint256 blockTime)
    else if n == "nounId" then some (.uint256 nounId)
    else none
  execSolStmt stmt locals ctx initState fuel

/-- After successful bid, auction.amount = msg.value -/
def amountUpdatedBool (stmt : SolStmt) (contract : Address)
    (amountSlot : UInt256) (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' => (s'.accounts contract).storage.slots amountSlot == bidAmount
  | .returned _ s' => (s'.accounts contract).storage.slots amountSlot == bidAmount
  | .reverted => true  -- reverted: vacuously true

/-- After successful bid, new amount >= old amount -/
def bidMonotonicityBool (stmt : SolStmt) (contract : Address)
    (amountSlot : UInt256) (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  let prevAmount := (s0.accounts contract).storage.slots amountSlot
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' =>
    let newAmount := (s'.accounts contract).storage.slots amountSlot
    decide (newAmount.toNat >= prevAmount.toNat)
  | .returned _ s' =>
    let newAmount := (s'.accounts contract).storage.slots amountSlot
    decide (newAmount.toNat >= prevAmount.toNat)
  | .reverted => true

/-- Bid below reserve reverts -/
def reserveEnforcedBool (stmt : SolStmt) (contract : Address)
    (bidder : Address) (lowBid : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  match executeBid stmt contract bidder lowBid blockTime nounId s0 fuel with
  | .continued _ _ | .returned _ _ => false  -- should have reverted
  | .reverted => true

/-- After successful bid, amount >= reservePrice -/
def revenueAtLeastReserveBool (stmt : SolStmt) (contract : Address)
    (amountSlot reserveSlot : UInt256)
    (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  let reserve := (s0.accounts contract).storage.slots reserveSlot
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' =>
    let newAmount := (s'.accounts contract).storage.slots amountSlot
    decide (newAmount.toNat >= reserve.toNat)
  | .returned _ s' =>
    let newAmount := (s'.accounts contract).storage.slots amountSlot
    decide (newAmount.toNat >= reserve.toNat)
  | .reverted => true

/-- Previous bidder gets refunded their bid -/
def refundCorrectBool (stmt : SolStmt) (contract : Address)
    (amountSlot : UInt256) (prevBidder : Address) (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  let prevAmount := (s0.accounts contract).storage.slots amountSlot
  let prevBidderBalBefore := (s0.accounts prevBidder).balance
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' =>
    let prevBidderBalAfter := (s'.accounts prevBidder).balance
    decide (prevBidderBalAfter.toNat >= prevBidderBalBefore.toNat + prevAmount.toNat)
  | .returned _ s' =>
    let prevBidderBalAfter := (s'.accounts prevBidder).balance
    decide (prevBidderBalAfter.toNat >= prevBidderBalBefore.toNat + prevAmount.toNat)
  | .reverted => true

/-- Contract solvency: after bid, contract balance >= auction amount -/
def auctionSolvencyBool (stmt : SolStmt) (contract : Address)
    (amountSlot : UInt256) (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' =>
    let amount := (s'.accounts contract).storage.slots amountSlot
    decide ((s'.accounts contract).balance.toNat >= amount.toNat)
  | .returned _ s' =>
    let amount := (s'.accounts contract).storage.slots amountSlot
    decide ((s'.accounts contract).balance.toNat >= amount.toNat)
  | .reverted => true

/-- After successful bid, bidder field is updated to msg.sender -/
def bidderUpdatedBool (stmt : SolStmt) (contract : Address)
    (bidderSlot : UInt256) (bidder : Address) (bidAmount : UInt256)
    (blockTime nounId : UInt256) (s0 : WorldState) (fuel : Nat) : Bool :=
  match executeBid stmt contract bidder bidAmount blockTime nounId s0 fuel with
  | .continued _ s' =>
    let storedBidder := (s'.accounts contract).storage.slots bidderSlot
    -- bidder address is stored as uint256 in the slot
    storedBidder == BitVec.zeroExtend 256 bidder
  | .returned _ s' =>
    let storedBidder := (s'.accounts contract).storage.slots bidderSlot
    storedBidder == BitVec.zeroExtend 256 bidder
  | .reverted => true

end AuctionGame
