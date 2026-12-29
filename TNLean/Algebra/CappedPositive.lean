/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CappedMoments

/-!
# Positivity for the long-interval trial

After inserting the two edge moments, translate by `d-1` and
`L-2d`. All coefficients of the determinant become nonnegative
and the constant coefficient is strictly positive.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

/-- The profile with a flat middle passes the strengthened test when
at most one third of the sites are omitted. -/
theorem capped_passes (hd : 0 < d) (hl : 2 * d ≤ L) :
    Passes L d (capped L d) (fun _ ↦ 1) ((L : ℝ) ^ 2 - 36 / 25)
      (((L : ℝ) + d) ^ 2 - 36 / 25 + (d : ℝ) ^ 2 / 25) := by
  have h₁ : 0 < L := by omega
  have h₂ : d ≤ L := by omega
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hl' : 2 * (d : ℝ) ≤ L := by exact_mod_cast hl
  have h₃ : 2 ≤ (L : ℝ) := by linarith
  refine ⟨by nlinarith, by nlinarith, by simpa using hd,
    mass_pos h₁ (by omega) (capped_one_pos hd h₁), ?_⟩
  rw [sum_mix_capped h₂, sum_sq_mix_capped hl, mass, sum_sq_capped h₁ h₂,
    sum_sq_row_capped h₂, ← sub_pos]
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  generalize (d : ℝ) = x at *
  generalize (L : ℝ) = y at *
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hd'
  obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le hl'
  ring_nf
  positivity

end IntervalTrial
