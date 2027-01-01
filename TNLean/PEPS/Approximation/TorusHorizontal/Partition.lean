/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Cells

/-!
# Absorbing the final fragment

Divide the circumference by eight buffer widths. The remainder
is appended to the last cell. All intervals below are half open.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

private theorem residue_iff {a l : ℕ} {x : ZMod m} (h : a + l ≤ m) :
    (x - ↑a).val < l ↔ a ≤ x.val ∧ x.val < a + l := by
  simpa using (advance_iff (a := (0 : ZMod m)) (x := x) (by omega : a ≤ m) h)

/-- The actual tiling has `⌊m/(8h)⌋` cells, including in
the nondivisible case. -/
theorem partition (hh : 0 < h) (hm : 8 * h ≤ m) :
    Nonempty (Cells m h (Fin (m / (8 * h)))) := by
  let p := 8 * h
  let k := m / p
  have hp : 0 < p := by unfold p; omega
  have hk : 0 < k := Nat.div_pos hm hp
  let L (i : Fin k) := if i.val + 1 < k then p else m - i.val * p
  have hs (i : Fin k) : i.val * p + p ≤ m := by
    rw [← Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le hp).mp i.isLt
  have he (i : Fin k) : i.val * p + L i ≤ m := by
    have := hs i
    unfold L
    split <;> omega
  have hlt (i : Fin k) : p ≤ L i := by
    have := hs i
    unfold L
    split <;> omega
  have hup (i : Fin k) : L i ≤ 16 * h := by
    unfold L
    split
    · unfold p; omega
    · have h₁ : k = i.val + 1 := by omega
      have h₂ : m - p < k * p := Nat.lt_div_mul_self hp hm
      rw [h₁, Nat.succ_mul] at h₂
      have h₃ : p = 8 * h := rfl
      omega
  let j (i : Fin k) : Fin k := if a : i.val + 1 < k then ⟨_, a⟩ else ⟨0, hk⟩
  refine ⟨⟨fun i ↦ ↑(i.val * p), L, j, hlt, hup, fun i ↦ le_trans
    (Nat.le_add_left _ _) (he i), ?_, ?_, ?_⟩⟩
  · intro i
    change (↑((j i).val * p) : ZMod m) = ↑(i.val * p) + ↑(L i)
    rw [← Nat.cast_add]
    have := hs i
    unfold j L
    split
    · simp [Nat.succ_mul]
    · rw [Nat.add_sub_of_le (by omega : i.val * p ≤ m), ZMod.natCast_self]
      simp
  · intro x
    let i : Fin k := ⟨min (x.val / p) (k - 1), by omega⟩
    refine ⟨i, (residue_iff (he i)).mpr ?_⟩
    have h₁ : i.val = min (x.val / p) (k - 1) := rfl
    have h₂ : i.val * p ≤ x.val := (Nat.le_div_iff_mul_le hp).mp (by omega)
    refine ⟨h₂, ?_⟩
    unfold L
    split
    · rw [← Nat.succ_mul]
      exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    · have := x.val_lt
      omega
  · intro i j x h₁ h₂
    obtain ⟨hi, hi'⟩ := (residue_iff (he i)).mp h₁
    obtain ⟨hj, hj'⟩ := (residue_iff (he j)).mp h₂
    have hor (a b : Fin k) (hab : a.val < b.val) :
        a.val * p + L a ≤ b.val * p := by
      rw [show L a = p from ite_eq_left (by omega), ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hab
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (not_lt.mpr ((hor i j h).trans hj) hi').elim
    · exact Fin.ext h
    · exact (not_lt.mpr ((hor j i h).trans hi) hj').elim

end TNLean.PEPS.TorusHorizontal
