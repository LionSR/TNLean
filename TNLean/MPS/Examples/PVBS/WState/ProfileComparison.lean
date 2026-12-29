/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalTrial
public import TNLean.MPS.Examples.PVBS.WState.GeneralPairTrial

/-!
# Upper bounds by symmetric relative profiles

Cut the ring at the exterior site. The rows of the resulting
rectangular array record all the translates missing that site.
A scalar moment test now gives the cubic bound for every
Hamiltonian realizing a W gap.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

open IntervalTrial

variable {f : ℕ → ℝ} {δ : ℝ}

/-- Evaluate a relative profile at the clockwise separation. -/
def pairProfile (N : ℕ) (f : ℕ → ℝ) (x y : Fin N) : ℝ := f (x - y).val

theorem pairProfile_comm (hf : IntervalTrial.Symmetric N f) (x y : Fin N) :
    pairProfile N f x y = pairProfile N f y x := by
  by_cases h : x = y
  · rw [h]
  have hx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [pairProfile, pairProfile, ← neg_sub y x, Fin.val_neg, ite_eq_right hx, hf.2 _ (Fin.isLt _).le]

theorem sum_sq_pairProfile (N : ℕ) [NeZero N] (f : ℕ → ℝ) :
    ∑ y, ∑ x, pairProfile N f x y ^ 2 = N * ∑ i : Fin N, f i.val ^ 2 := by
  have he (y : Fin N) : (∑ x, pairProfile N f x y ^ 2) = ∑ i : Fin N, f i.val ^ 2 :=
    Equiv.sum_comp (Equiv.subRight y) (fun i ↦ f i.val ^ 2)
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Sum any real-valued functional of the restricted pair rows. -/
theorem sum_pairProfile_windows (hL : L ≤ N) (f : ℕ → ℝ) (Φ : (Fin L → ℝ) → ℝ) :
    ∑ y, ∑ a ∈ missingStarts hL y, Φ (fun j ↦ pairProfile N f (ringWindow hL a j) y) =
      N * ∑ i, Φ (IntervalTrial.row L (N - L) f i) := by
  have he (y : Fin N) :
      ∑ a ∈ missingStarts hL y, Φ (fun j ↦ pairProfile N f (ringWindow hL a j) y) =
        ∑ i, Φ (IntervalTrial.row L (N - L) f i) := by
    rw [← map_missingStart hL y, sum_map]
    refine (sum_congr rfl ?_).trans
      (Equiv.sum_comp Fin.revPerm (fun i ↦ Φ (IntervalTrial.row L (N - L) f i)))
    intro i _
    congr 1
    funext j
    rw [pairProfile, val_missingStart_window, IntervalTrial.row, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The profile inequality with all dependence on the exterior
coordinate removed. -/
theorem exists_profile_bound (h : AdmitsGap N 1 L δ) (hL : L ≤ N)
    (hf : IntervalTrial.Symmetric N f) :
    ∃ X : Matrix (Fin L) (Fin L) ℂ, 0 ≤ X ∧ X ≤ 1 ∧
      2 * L * (∑ i, X.realForm (IntervalTrial.row L (N - L) f i)) ≤
        (X.realForm (fun _ ↦ 1) - δ) * IntervalTrial.mass L (N - L) f := by
  obtain ⟨X, hp, hu, _, ht⟩ := exists_pair_contraction_boundary h hL
  have hz (i : Fin N) : pairProfile N f i i = 0 := by simp [pairProfile, hf.1]
  have hs := ht (pairProfile N f) (pairProfile_comm hf) hz
  have hb : boundaryMass hL (pairProfile N f) =
      N * ∑ i, ∑ j, IntervalTrial.row L (N - L) f i j ^ 2 :=
    sum_pairProfile_windows hL f (fun g ↦ ∑ i, g i ^ 2)
  rw [sum_sq_pairProfile, hb, sum_pairProfile_windows hL f X.realForm] at hs
  refine ⟨X, hp, hu, ?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos N) : 0 < (N : ℝ))
  rw [IntervalTrial.mass, Nat.add_sub_of_le hL]
  linarith only [hs]

/-- A passing profile proves the strict cubic estimate for every
admissible gap of the specified range. -/
theorem gap_lt_cubic_of_profile (h : AdmitsGap N 1 L δ) (hL : 0 < L) (hN : L < N)
    {b : Fin (N - L) → ℝ} (hf : IntervalTrial.Symmetric N f)
    (ht : Passes L (N - L) f b) :
    δ < (L : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  obtain ⟨X, hp, hu, hr⟩ := exists_profile_bound h hN.le hf
  simpa only [Nat.cast_sub hN.le, add_sub_cancel] using
    ht.lt_cubic hL (by omega) hp hu hr

end MPSTensor.WState
