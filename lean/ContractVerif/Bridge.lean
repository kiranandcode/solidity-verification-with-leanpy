/-
  Bridge — uint256 ↔ ℚ theorems for connecting EVM execution to game theory.

  When the checked arithmetic succeeds (no overflow/underflow), the uint256
  result matches the corresponding natural number operation. These lemmas
  let us bridge between `omega`-based uint256 proofs and `linarith`-based
  game theory proofs.
-/
import ContractVerif.SolTypes

namespace Bridge
open SolTypes

theorem checkedAdd_val {a b r : UInt256}
    (h : checkedAdd a b = some r) :
    r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd at h
  split at h
  · simp at h; subst h; simp [BitVec.toNat_add]; omega
  · simp at h

theorem checkedSub_val {a b r : UInt256}
    (h : checkedSub a b = some r) :
    r.toNat = a.toNat - b.toNat := by
  unfold checkedSub at h
  split at h
  · simp at h; subst h; simp [BitVec.toNat_sub]; omega
  · simp at h

theorem checkedMul_val {a b r : UInt256}
    (h : checkedMul a b = some r) :
    r.toNat = a.toNat * b.toNat := by
  unfold checkedMul at h
  split at h
  · simp at h; subst h; simp [BitVec.toNat_mul]; omega
  · simp at h

theorem checkedAdd_some {a b : UInt256}
    (h : a.toNat + b.toNat < 2 ^ 256) :
    checkedAdd a b = some (a + b) := by
  simp [checkedAdd, h]

theorem checkedSub_some {a b : UInt256}
    (h : b.toNat ≤ a.toNat) :
    checkedSub a b = some (a - b) := by
  simp [checkedSub, h]

theorem checkedMul_some {a b : UInt256}
    (h : a.toNat * b.toNat < 2 ^ 256) :
    checkedMul a b = some (a * b) := by
  simp [checkedMul, h]

end Bridge
