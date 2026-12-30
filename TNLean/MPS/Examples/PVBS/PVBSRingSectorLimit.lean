/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingKinetic

/-!
# Three scaling regimes for the PVBS ring

The exact sector energies imply a discrete tower for fixed particle
number, a cubic equation of state at diverging but dilute filling, and a
sine law for macroscopic filling. The hopping parameters and the number
of particles can both vary with the volume.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace MPSTensor

private theorem tendsto_velocity {q : ℕ → ℂ} {r : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ ‖q n‖) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ ↦ 2 * ‖q n‖ / (1 + ‖q n‖ ^ 2)) atTop (𝓝 (2 * r / (1 + r ^ 2))) :=
  (hr.const_mul 2).div ((hr.pow 2).const_add 1) (by positivity)

/-- Fixed particle number, with arbitrary phase winding and a radial
deviation of order the inverse length. Exact resonances are included. -/
theorem tendsto_sq_mul_pvbsRingSectorEnergy {q : ℕ → ℂ} {c a : ℝ} (k : ℕ)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖q n‖ - 1)) atTop (𝓝 c))
    (ha : Tendsto (fun n : ℕ ↦ |(q n ^ n).arg|) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingSectorEnergy (q n) n k)
      atTop (𝓝 (k * c ^ 2 / 2 + filledKinetic a k)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr : Tendsto (fun n : ℕ ↦ ‖q n‖) atTop (𝓝 1) := by
    have h := (hc.div_atTop hn).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne'), sub_add_cancel]
  let v (n : ℕ) := 2 * ‖q n‖ / (1 + ‖q n‖ ^ 2)
  have hv : Tendsto v atTop (𝓝 1) := by
    have h := tendsto_velocity hr
    norm_num at h
    exact h
  have hk : Tendsto (fun n : ℕ ↦ v n * filledKinetic (q n ^ n).arg k)
      atTop (𝓝 (filledKinetic a k)) := by
    have he : Continuous fun t ↦ filledKinetic t k := by unfold filledKinetic; fun_prop
    simpa only [Function.comp_def, filledKinetic, one_mul, sq_abs] using
      hv.mul ((he.tendsto a).comp ha)
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingKinetic (q n) n k)
      atTop (𝓝 (filledKinetic a k)) := by
    have ht := (((hn.const_div_atTop (k * π)).pow 2).div_const 12).mul hk
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at ht
    apply hk.congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ht
    filter_upwards [eventually_ge_atTop 2] with n h
    have he := pvbsRingKinetic_error (q n) h k
    rw [Real.dist_eq, abs_of_nonneg he.1]
    exact he.2
  have ht := (((hc.pow 2).const_mul (k : ℝ)).div ((hr.pow 2).const_add 1) (by norm_num)).add hb
  convert ht using 2
  · simp only [Pi.div_apply, pvbsRingKinetic]
    ring
  · ring

/-- Cubic law at diverging, subextensive particle count. Only the
modulus needs a limit. In particular the phase can vary arbitrarily. -/
theorem tendsto_pvbsRingKinetic_dilute {q : ℕ → ℂ} {r : ℝ} {k : ℕ → ℕ}
    (hr : Tendsto (fun n : ℕ ↦ ‖q n‖) atTop (𝓝 r)) (hk : Tendsto k atTop atTop)
    (hρ : Tendsto (fun n : ℕ ↦ k n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingKinetic (q n) n (k n) / (k n : ℝ) ^ 3)
      atTop (𝓝 (2 * r / (1 + r ^ 2) * (π ^ 2 / 6))) := by
  have hv := tendsto_velocity hr
  apply (hv.mul_const (π ^ 2 / 6)).congr_dist
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h₁ := (hk'.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)).const_div_atTop (π ^ 2 / 3)
  have ht := hv.mul (h₁.add ((hρ.pow 2).mul_const (π ^ 4 / 24)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop 2, hk.eventually (eventually_ge_atTop 1)] with n hn hk
  rw [dist_comm, Real.dist_eq]
  exact pvbsRingKinetic_cubic_error (q n) hn hk

/-- The critical window for a dilute gas has width `k/N`. The limiting
energy includes both the radial mass and the Fermi pressure. -/
theorem tendsto_pvbsRingSectorEnergy_dilute {q : ℕ → ℂ} {c : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hρ : Tendsto (fun n : ℕ ↦ k n / (n : ℝ)) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖q n‖ - 1) / k n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingSectorEnergy (q n) n (k n) / (k n : ℝ) ^ 3)
      atTop (𝓝 (c ^ 2 / 2 + π ^ 2 / 6)) := by
  have hpos := hk.eventually (eventually_gt_atTop 0)
  have hr : Tendsto (fun n : ℕ ↦ ‖q n‖) atTop (𝓝 1) := by
    have ht := (hc.mul hρ).add_const 1
    rw [mul_zero, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hk
    field_simp
    ring
  have ht := ((hc.pow 2).div ((hr.pow 2).const_add 1) (by norm_num)).add
    (tendsto_pvbsRingKinetic_dilute hr hk hρ)
  rw [show 1 + (1 : ℝ) ^ 2 = 2 by norm_num, show 2 * (1 : ℝ) / 2 = 1 by norm_num, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with n hk
  simp only [Pi.div_apply, pvbsRingKinetic]
  field_simp
  ring

/-- The energy per site has a uniform inverse-square error at fixed
density. The estimate is independent of the phase and filling. -/
theorem pvbsRingSectorEnergy_density_error (q : ℂ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    |pvbsRingSectorEnergy q N k / N -
      (k / (N : ℝ) - 2 * ‖q‖ / (1 + ‖q‖ ^ 2) * sin (k / (N : ℝ) * π) / π)| ≤
        (π / N) ^ 2 / 4 := by
  let v := 2 * ‖q‖ / (1 + ‖q‖ ^ 2)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := by
    unfold v
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (‖q‖ - 1)]
  have h := cos_div_scaled_sin_error (Complex.abs_arg_le_pi (q ^ N))
    (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have he : k * (π / (N : ℝ)) = k / (N : ℝ) * π := by ring
  have htrig : |v * sin (k / (N : ℝ) * π)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_right hv (abs_sin_le_one _)).trans hv'
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (abs_nonneg _) htrig).trans h)
  rw [← abs_mul, pvbsRingSectorEnergy, he, ← abs_neg]
  unfold v
  congr 1
  ring

/-- The exact limiting equation of state. Only convergence of the
density and modulus is needed, even when hopping phases oscillate. -/
theorem tendsto_pvbsRingSectorEnergy_density {q : ℕ → ℂ} {k : ℕ → ℕ} {ρ r : ℝ}
    (hr : Tendsto (fun n ↦ ‖q n‖) atTop (𝓝 r))
    (hρ : Tendsto (fun n ↦ k n / (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n ↦ pvbsRingSectorEnergy (q n) n (k n) / n)
      atTop (𝓝 (ρ - 2 * r / (1 + r ^ 2) * sin (ρ * π) / π)) := by
  have ht := hρ.sub (((tendsto_velocity hr).mul
    ((continuous_sin.tendsto _).comp (hρ.mul_const π))).div_const π)
  apply ht.congr_dist
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop π
  have hz : Tendsto (fun n : ℕ ↦ (π / n) ^ 2 / 4) atTop (𝓝 0) := by
    simpa using (hn.pow 2).div_const 4
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hz
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [dist_comm, Real.dist_eq]
  exact pvbsRingSectorEnergy_density_error (q n) hn (k n)

end MPSTensor
