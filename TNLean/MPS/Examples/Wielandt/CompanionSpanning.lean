/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.CompanionMatrix
public import QICLean.Kraus.WordSpan
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Kraus.Wielandt.RectangularSpan.UniversalityAux.Basic

/-!
# Spanning at length `D(D-1)+1`

The two returns of the rank-one letter give all the sandwiches
`B^k A B^l`, with `k,l<D`, at one common length. After cancelling the
fixed right factor `B^D` they are matrix units up to a single column
addition.

Project result on the full-rank index of arXiv:0909.5347, Section II.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.CompanionWielandt

variable {D : ℕ} [NeZero D]

private theorem mul_mem {p q : ℕ} {X Y : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ Kraus.wordSpan (tensor D) p)
    (hY : Y ∈ Kraus.wordSpan (tensor D) q) :
    X * Y ∈ Kraus.wordSpan (tensor D) (p + q) := by
  rw [Kraus.wordSpan_add]
  exact Submodule.mul_mem_mul hX hY

private theorem pow_mem (k : ℕ) : companion D ^ k ∈ Kraus.wordSpan (tensor D) k := by
  simpa using Kraus.pow_mem_wordSpan (tensor D) 0 k

private theorem reset_one : reset D ∈ Kraus.wordSpan (tensor D) 1 := by
  simpa using Kraus.pow_mem_wordSpan (tensor D) 1 1

private theorem extend_reset (hD : 2 ≤ D) {n : ℕ}
    (hn : reset D ∈ Kraus.wordSpan (tensor D) n) (k : ℕ) (hk : k = D - 2 ∨ k = D - 1) :
    reset D ∈ Kraus.wordSpan (tensor D) (n + k + 1) := by
  have h := mul_mem (mul_mem hn (pow_mem k)) reset_one
  rw [reset_pow_reset] at h
  refine (Submodule.smul_mem_iff _ ?_).mp h
  rw [pow_add, pow_dim hD, Matrix.add_mul, Matrix.one_mul, ← pow_succ', Matrix.add_apply,
    pow_last_zero k (by omega)]
  rcases hk with rfl | rfl
  · rw [pow_last_zero _ (by omega)]
    simp [show D - 2 + 1 = D - 1 by omega, show D - 2 ≠ D - 1 by omega]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ D), pow_dim hD, Matrix.add_apply,
      ← pow_zero (companion D), pow_last_zero 0 (by omega), ← pow_one (companion D),
      pow_last_zero 1 (by omega)]
    simp only [ite_true]
    split_ifs <;> norm_num

/-- The rank-one letter can be padded by any combination of the two returns. -/
theorem reset_mem_wordSpan (hD : 2 ≤ D) (a b : ℕ) :
    reset D ∈ Kraus.wordSpan (tensor D) (1 + a * (D - 1) + b * D) := by
  induction b with
  | zero =>
    simp only [zero_mul, add_zero]
    induction a with
    | zero => simpa using (reset_one (D := D))
    | succ a ih =>
      rw [Nat.add_mul, one_mul, show 1 + (a * (D - 1) + (D - 1)) =
        1 + a * (D - 1) + (D - 2) + 1 by omega]
      exact extend_reset hD ih _ (Or.inl rfl)
  | succ b ih =>
    rw [Nat.add_mul, one_mul, show 1 + a * (D - 1) + (b * D + D) =
      1 + a * (D - 1) + b * D + (D - 1) + 1 by omega]
    exact extend_reset hD ih _ (Or.inr rfl)

omit [NeZero D] in
private theorem padding (hD : 2 ≤ D) {k l : ℕ} (hk : k < D) (hl : l < D) :
    ∃ a b : ℕ, D * (D - 1) + 1 = k + (1 + a * (D - 1) + b * D) + l := by
  have hd : D - 1 + 1 = D := by omega
  by_cases hs : k + l < D
  · refine ⟨k + l, D - 1 - (k + l), ?_⟩
    have : D - 1 - (k + l) + (k + l) = D - 1 := by omega
    nlinarith
  · refine ⟨k + l - D, 2 * D - 2 - (k + l), ?_⟩
    have ha : k + l - D + D = k + l := by omega
    have hb : 2 * D - 2 - (k + l) + (k + l) + 2 = 2 * D := by omega
    nlinarith

/-- All `D²` shifted rank-one letters occur in the same exact word span. -/
theorem sandwich_mem_wordSpan (hD : 2 ≤ D) {k l : ℕ} (hk : k < D) (hl : l < D) :
    companion D ^ k * reset D * companion D ^ l ∈
      Kraus.wordSpan (tensor D) (D * (D - 1) + 1) := by
  obtain ⟨a, b, he⟩ := padding hD hk hl
  rw [he]
  exact mul_mem (mul_mem (pow_mem k) (reset_mem_wordSpan hD a b)) (pow_mem l)

/-- Shifting the last row backwards gives one extra summand only
on the very last step. -/
theorem single_mul_pow (hD : 2 ≤ D) (i : Fin D) (l : ℕ) (hl : l < D) :
    single i ((D - 1 : ℕ) : Fin D) 1 * companion D ^ l =
      single i (((D - 1 : ℕ) : Fin D) - (l : Fin D)) 1 +
        if l = D - 1 then single i ((D - 1 : ℕ) : Fin D) 1 else 0 := by
  induction l with
  | zero => simp [show 0 ≠ D - 1 by omega]
  | succ l ih =>
    let j : Fin D := ((D - 1 : ℕ) : Fin D) - (l : Fin D)
    have hs : single i j 1 * CyclicWielandt.shift D = single i (j - 1) 1 := by
      simpa using CyclicWielandt.single_mul_shift_pow 1 i j 1
    have hc : j = 1 ↔ l = D - 2 := by
      dsimp only [j]
      rw [sub_eq_iff_eq_add, eq_comm]
      exact CyclicWielandt.return_coordinate_iff hD l (by omega)
    rw [pow_succ, ← Matrix.mul_assoc, ih (by omega), ite_eq_right (by omega), add_zero,
      companion, Matrix.mul_add, hs, Nat.cast_succ, ← sub_sub, CyclicWielandt.jump]
    change single i (j - 1) 1 + single i j 1 * single 1 ((D - 1 : ℕ) : Fin D) 1 =
      single i (j - 1) 1 + _
    by_cases he : l = D - 2
    · rw [ite_eq_left (by omega : l + 1 = D - 1), hc.mpr he, single_mul_single_same, one_mul]
    · rw [ite_eq_right (by omega : l + 1 ≠ D - 1), single_mul_single_of_ne _ _ _ _ (mt hc.mp he)]

/-- Full matrix span at the successor of the cyclic example's index. -/
theorem wordSpan_full_length (hD : 2 ≤ D) :
    Kraus.wordSpan (tensor D) (D * (D - 1) + 1) = ⊤ := by
  let T := Kraus.wordSpan (tensor D) (D * (D - 1) + 1)
  let V := T.comap (LinearMap.mulRight ℂ (companion D ^ D))
  have hmem (i : Fin D) (l : ℕ) (hl : l < D) :
      single i ((D - 1 : ℕ) : Fin D) 1 * companion D ^ l ∈ V := by
    have hm := sandwich_mem_wordSpan hD i.isLt hl
    rw [reset, ← Matrix.mul_assoc, pow_mul_single _ i.isLt, Fin.cast_val_eq_self,
      Matrix.mul_assoc, ← pow_add, Nat.add_comm D l, pow_add, ← Matrix.mul_assoc] at hm
    exact hm
  have he : V = ⊤ := by
    apply V.eq_top_of_forall_single_mem
    intro i j
    have hlast : single i ((D - 1 : ℕ) : Fin D) 1 ∈ V := by simpa using hmem i 0 (by omega)
    let l := D - 1 - j.val
    have hl : l < D := by dsimp [l]; omega
    have hcol : ((D - 1 : ℕ) : Fin D) - (l : Fin D) = j := by
      rw [sub_eq_iff_eq_add, ← Fin.cast_val_eq_self j, ← Nat.cast_add]
      congr 1
      dsimp [l]
      omega
    have hm := hmem i l hl
    rw [single_mul_pow hD _ _ hl, hcol] at hm
    split at hm
    · simpa using V.sub_mem hm hlast
    · simpa using hm
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hm : X * (companion D ^ D)⁻¹ ∈ V := by rw [he]; exact Submodule.mem_top
  change X * (companion D ^ D)⁻¹ * companion D ^ D ∈ T at hm
  rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp ((companion_isUnit hD).pow D)), Matrix.mul_one] at hm

end MPSTensor.CompanionWielandt
