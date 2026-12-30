/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalSineBound

/-!
# Fourier intensity of the uniform window

On the first lobe, cosine differences show monotonicity. Beyond
the first lobe use the exact sine quotient to bound the intensity
by the value at the end of that lobe.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalDispersion

variable {L N : ℕ} {t u : ℝ}

/-- Squared modulus of the unnormalized interval sum. -/
def intensity (L : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, cos (t * (coord i - coord j))

theorem intensity_mul (L : ℕ) (t : ℝ) :
    intensity L t * sin (t / 2) ^ 2 = sin (t * L / 2) ^ 2 := sum_cos_sub_mul_sq_sin L t

theorem intensity_reflect (L : ℕ) (t : ℝ) : intensity L (2 * π - t) = intensity L t := by
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  exact cos_coord_reflect i j t

private theorem intensity_first (L : ℕ) (ht : 0 ≤ t) (h : t ≤ u) (hu : u * L ≤ π) :
    intensity L u ≤ intensity L t := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  exact cos_coord_le i j ht h hu

/-- No higher frequency improves on a given frequency in the first lobe. -/
theorem intensity_le (hL : 0 < L) (ht : 0 ≤ t) (hl : t * L ≤ π)
    (h : t ≤ u) (hu : u ≤ π) : intensity L u ≤ intensity L t := by
  rcases le_total (u * L) π with hv | hv
  · exact intensity_first L ht h hv
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  let b := π / (L : ℝ)
  have he : b * L = π := div_mul_cancel₀ _ hp.ne'
  have hb : 0 < b := by unfold b; positivity
  have hbu : b ≤ u := (div_le_iff₀ hp).mpr hv
  have hs := sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith [pi_pos])
  refine le_trans ?_ (intensity_first L ht ((le_div_iff₀ hp).mpr hl) he.le)
  have hb' : intensity L b * sin (b / 2) ^ 2 = 1 := by
    rw [intensity_mul, he, sin_pi_div_two, one_pow]
  have hi : 0 ≤ intensity L b :=
    nonneg_of_mul_nonneg_left (hb'.symm ▸ zero_le_one) (pow_pos hs _)
  have hs' := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ b / 2)
    (by linarith : u / 2 ≤ π / 2) (by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos (hs.trans_le hs') 2)
  rw [intensity_mul]
  exact (sin_sq_le_one _).trans (hb'.symm.le.trans (by gcongr))

theorem uniformWeight_mul (hN : 0 < N) (hL : 0 < L) :
    (L : ℝ) ^ 2 * uniformWeight N L = intensity L (π / N) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hs : 0 < sin (π / N / 2) := sin_pos_of_pos_of_lt_pi
    (by have : 0 < (N : ℝ) := by linarith
        positivity)
    (by linarith [div_le_self pi_pos.le hn, pi_pos])
  unfold uniformWeight
  rw [← intensity_mul L (π / N)]
  rw [div_div] at hs
  field_simp

end IntervalDispersion
