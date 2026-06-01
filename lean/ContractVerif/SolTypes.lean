/-
  SolTypes — EVM value types and checked arithmetic.

  Models uint256 as BitVec 256, address as BitVec 160.
  Checked arithmetic returns `none` on overflow/underflow,
  matching Solidity 0.8+ revert-on-overflow semantics.
-/
-- BitVec is a Lean stdlib type; no Mathlib needed for basic ops

namespace SolTypes

abbrev UInt256 := BitVec 256
abbrev Address := BitVec 160

inductive SolVal where
  | uint256 (v : UInt256)
  | bool (v : Bool)
  | address (v : Address)
  deriving DecidableEq, Repr, BEq

def checkedAdd (a b : UInt256) : Option UInt256 :=
  if a.toNat + b.toNat < 2 ^ 256 then some (a + b) else none

def checkedSub (a b : UInt256) : Option UInt256 :=
  if b.toNat ≤ a.toNat then some (a - b) else none

def checkedMul (a b : UInt256) : Option UInt256 :=
  if a.toNat * b.toNat < 2 ^ 256 then some (a * b) else none

def checkedDiv (a b : UInt256) : Option UInt256 :=
  if b = 0 then none else some (BitVec.udiv a b)

def checkedMod (a b : UInt256) : Option UInt256 :=
  if b = 0 then none else some (BitVec.umod a b)

/-- Convert a Bool to UInt256 (true = 1, false = 0). -/
def boolToUInt (b : Bool) : UInt256 :=
  if b then 1 else 0

/-- Convert a UInt256 to Bool (0 = false, nonzero = true). -/
def uintToBool (v : UInt256) : Bool :=
  v != 0

end SolTypes
