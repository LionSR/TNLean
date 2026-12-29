/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleDirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform error bounds for a filled cosine band

The equally spaced momenta of the lowest `k`-particle state can be
written symmetrically about a single residual phase `a`. We evaluate
their cosine sum and second moment by finite differences. The relative
error in the parabolic approximation is quadratic in the filling `k/N`.
-/

@[expose] public section

noncomputable section

namespace Real

/-- Centred momentum numerator. Divide by the volume for the angle. -/
def filledMomentum (a : ℝ) (k j : ℕ) : ℝ := a + (2 * (j : ℝ) + 1 - k) * π

/-- Half the sum of squared momentum numerators, in closed form. -/
def filledKinetic (a : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (a ^ 2 + ((k : ℝ) ^ 2 - 1) * π ^ 2 / 3) / 2

private theorem sum_filled_diff (G f : ℝ → ℝ) (a : ℝ) (k : ℕ)
    (h : ∀ t, G (t + π) - G (t - π) = f t) :
    ∑ j ∈ Finset.range k, f (filledMomentum a k j) = G (a + k * π) - G (a - k * π) := by
  let g (j : ℕ) := G (a + (2 * (j : ℝ) - k) * π)
  have he (j : ℕ) : f (filledMomentum a k j) = g (j + 1) - g j := by
    rw [← h, filledMomentum, show a + (2 * (j : ℝ) + 1 - k) * π + π =
        a + (2 * ((j + 1 : ℕ) : ℝ) - k) * π by push_cast; ring,
      show a + (2 * (j : ℝ) + 1 - k) * π - π = a + (2 * (j : ℝ) - k) * π by ring]
  simp_rw [he]
  rw [Finset.sum_range_sub, show g k = G (a + k * π) by unfold g; congr 1; ring,
    show g 0 = G (a - k * π) by unfold g; push_cast; congr 1; ring]

/-- The exact second moment, including the half-step at even filling. -/
theorem sum_sq_filledMomentum (a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (filledMomentum a k j) ^ 2 / 2 = filledKinetic a k := by
  let G (t : ℝ) := (t ^ 3 - π ^ 2 * t) / (12 * π)
  rw [sum_filled_diff G (fun t ↦ t ^ 2 / 2) a k (by
    intro t
    unfold G
    field_simp
    ring)]
  unfold G filledKinetic
  field_simp
  ring

theorem filledKinetic_nonneg (a : ℝ) (k : ℕ) : 0 ≤ filledKinetic a k := by
  rw [← sum_sq_filledMomentum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Cosine sum for a consecutive set of momenta centred at `a / N`. -/
theorem sum_cos_filledMomentum (a : ℝ) (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range k, cos (filledMomentum a k j / N) =
      sin (k * (π / N)) * cos (a / N) / sin (π / N) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := (sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / (N : ℝ))
    (div_lt_self pi_pos hn)).ne'
  let G (t : ℝ) := sin (t / N) / (2 * sin (π / N))
  rw [sum_filled_diff G (fun t ↦ cos (t / N)) a k (by
    intro t
    unfold G
    rw [add_div, sub_div, sin_add, sin_sub]
    field_simp
    ring)]
  unfold G
  rw [add_div, sub_div, mul_div_assoc, sin_add, sin_sub]
  ring

theorem abs_filledMomentum_le {a : ℝ} (ha : |a| ≤ π) {k j : ℕ} (hj : j < k) :
    |filledMomentum a k j| ≤ k * π := by
  have h₁ : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k from hj)
  have h₂ : (0 : ℝ) ≤ j := by positivity
  rw [filledMomentum, abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2,
    mul_le_mul_of_nonneg_right h₁ pi_pos.le, mul_nonneg h₂ pi_pos.le]

private theorem kinetic_one {x b n : ℝ} (hx : |x| ≤ b) (hn : 0 < n) :
    x ^ 2 / 2 - n ^ 2 * (1 - cos (x / n)) ≤ (b / n) ^ 2 / 12 * (x ^ 2 / 2) := by
  refine (one_sub_cos_scaled_error x hn).2.trans ?_
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg x)]

/-- The relative error estimate is uniform in the residual phase and
in the particle count. No division by a possibly zero energy occurs. -/
theorem filledKinetic_error {a : ℝ} (ha : |a| ≤ π) (k : ℕ) {n : ℝ} (hn : 0 < n) :
    let D := filledKinetic a k - n ^ 2 *
      ∑ j ∈ Finset.range k, (1 - cos (filledMomentum a k j / n))
    0 ≤ D ∧ D ≤ (k * π / n) ^ 2 / 12 * filledKinetic a k := by
  dsimp only
  rw [← sum_sq_filledMomentum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun j _ ↦ (one_sub_cos_scaled_error _ hn).1,
    Finset.sum_le_sum fun j hj ↦ kinetic_one (abs_filledMomentum_le ha (Finset.mem_range.mp hj)) hn⟩

/-- The quadratic lower bound remains positive at every physical
filling, even when a relative Taylor bound would be coarse. -/
theorem filledKinetic_lower {a : ℝ} (ha : |a| ≤ π) {k N : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    4 / π ^ 2 * filledKinetic a k ≤ (N : ℝ) ^ 2 *
      ∑ j ∈ Finset.range k, (1 - cos (filledMomentum a k j / N)) := by
  have hn : (0 : ℝ) < N := by positivity
  rw [← sum_sq_filledMomentum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hpi : |filledMomentum a k j / N| ≤ π := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm π]
    exact (abs_filledMomentum_le ha (Finset.mem_range.mp hj)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pi_pos.le)
  have hl := Real.cos_le_one_sub_mul_cos_sq hpi
  calc
    _ = (N : ℝ) ^ 2 * (2 / π ^ 2 * (filledMomentum a k j / N) ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hl]) (sq_nonneg _)

/-- Uniform endpoint and denominator error in the continuum energy
density of a filled band. -/
theorem cos_div_scaled_sin_error {a n : ℝ} (ha : |a| ≤ π) (hn : 2 ≤ n) :
    |cos (a / n) / (n * sin (π / n)) - 1 / π| ≤ (π / n) ^ 2 / 4 := by
  have hn' : 0 < n := by linarith
  have hp : 0 < π / n := by positivity
  have hs : 2 ≤ n * sin (π / n) := by
    have ht := mul_le_sin hp.le (div_le_div_of_nonneg_left pi_pos.le zero_lt_two hn)
    exact le_trans (by field_simp; exact le_rfl : 2 ≤ n * (2 / π * (π / n)))
      (mul_le_mul_of_nonneg_left ht hn'.le)
  have hl : π - π * (π / n) ^ 2 / 6 ≤ n * sin (π / n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sin_ge_sub_cube hp.le) hn'.le)
    field_simp
    linarith
  have hu : n * sin (π / n) ≤ π := (mul_le_mul_of_nonneg_left (sin_le hp.le) hn'.le).trans_eq
    (mul_div_cancel₀ _ hn'.ne')
  have hc : 1 - (π / n) ^ 2 / 2 ≤ cos (a / n) := by
    have he : (a / n) ^ 2 ≤ (π / n) ^ 2 := by
      rw [div_pow, div_pow, ← sq_abs a]
      gcongr
    linarith only [he, one_sub_sq_div_two_le_cos (x := a / n)]
  have hs' : 0 < n * sin (π / n) := zero_lt_two.trans_le hs
  rw [div_sub_div _ _ hs'.ne' pi_ne_zero, abs_div, abs_of_pos (mul_pos hs' pi_pos),
    div_le_iff₀ (mul_pos hs' pi_pos)]
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ π * (π / n) ^ 2)
  rw [abs_le]
  constructor <;> linarith only [h₁, hu, hl, mul_le_mul_of_nonneg_left hc pi_pos.le,
    mul_le_mul_of_nonneg_left (cos_le_one (a / n)) pi_pos.le,
    show 0 ≤ π * (π / n) ^ 2 by positivity]

end Real
