/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Fourier sampling on circles

A triangular-array form of Weyl's criterion. Averages of any continuous
observable converge to normalized Haar measure if nontrivial characters
average to zero. Two instances describe irrational windings and momentum
grids with arbitrary volume-dependent twists. They apply to critical
finite-size spectra and to thermodynamic averages, respectively.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

private def samples (s : ℕ → ℕ → AddCircle T) (n : ℕ) (f : C(AddCircle T, ℂ)) : ℂ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (s n k)

private theorem circle_integrable (f : C(AddCircle T, ℂ)) :
    Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem samples_dist_le (s : ℕ → ℕ → AddCircle T) {n : ℕ} (hn : 0 < n)
    (f g : C(AddCircle T, ℂ)) :
    dist (samples s n f) (samples s n g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, samples, samples, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  apply le_trans (norm_sum_le _ _)
  simpa only [Finset.card_range, nsmul_eq_mul] using Finset.sum_le_card_nsmul
    (Finset.range n) (fun k ↦ ‖f (s n k) - g (s n k)‖) ‖f - g‖
    (fun k _ ↦ (f - g).norm_coe_le_norm (s n k))

private theorem integral_dist_le (f g : C(AddCircle T, ℂ)) :
    dist (∫ x, f x ∂haarAddCircle) (∫ x, g x ∂haarAddCircle) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (circle_integrable f) (circle_integrable g)]
  simpa using norm_integral_le_of_norm_le_const (μ := haarAddCircle)
    (f := fun x ↦ f x - g x) (C := ‖f - g‖)
    (Eventually.of_forall fun x ↦ (f - g).norm_coe_le_norm x)

private theorem tendsto_samples_span (s : ℕ → ℕ → AddCircle T)
    (h : ∀ j : ℤ, j ≠ 0 → Tendsto (fun n ↦ samples s n (fourier j)) atTop (𝓝 0))
    (f : C(AddCircle T, ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range (@fourier T))) :
    Tendsto (fun n ↦ samples s n f) atTop (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    by_cases hj : j = 0
    · subst j
      simp only [samples, fourier_zero, integral_const, probReal_univ, one_smul]
      exact (tendsto_const_nhds (x := (1 : ℂ))).cesaro_smul
    have hi : ∫ x : AddCircle T, fourier j x ∂haarAddCircle = 0 := by
      simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul,
        Pi.single_eq_of_ne (Ne.symm hj)] using
        congrFun (fourierCoeff_fourier (T := T) j) 0
    rw [hi]
    exact h j hj
  | zero =>
    simp [samples]
  | add f g _ _ ihf ihg =>
    simp only [samples, add_apply, integral_add (circle_integrable f)
      (circle_integrable g), Finset.sum_add_distrib, smul_add]
    exact ihf.add ihg
  | smul a f _ ih =>
    simp only [samples, smul_apply, integral_smul, ← Finset.smul_sum,
      smul_comm (α := ℂ) (_ : ℝ) a]
    exact ih.const_smul a

/-- Weyl's character test for real observables on a circle. The points
in the row of length `n` may depend on `n` in an arbitrary way. -/
theorem tendsto_average_of_fourier (s : ℕ → ℕ → AddCircle T)
    (h : ∀ j : ℤ, j ≠ 0 → Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
      ∑ k ∈ Finset.range n, fourier j (s n k)) atTop (𝓝 0))
    {f : AddCircle T → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (s n k))
      atTop (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  let F : C(AddCircle T, ℂ) := ⟨fun x ↦ (f x : ℂ), hf.ofReal⟩
  have ht : Tendsto (fun n ↦ samples s n F) atTop (𝓝 (∫ x, F x ∂haarAddCircle)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd : F ∈ closure (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ)) := by
      change F ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure
      rw [span_fourier_closure_eq_top]
      exact Submodule.mem_top
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
    have hg := tendsto_samples_span s h G hG
    filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp hg (ε / 3)
      (by positivity)] with n hn h₁
    refine lt_of_le_of_lt (dist_triangle4 _ (samples s n G) (∫ x, G x ∂haarAddCircle) _) ?_
    have h₂ := integral_dist_le G F
    rw [dist_comm G F] at h₂
    linarith only [h₁, h₂, hFG, samples_dist_le s hn F G]
  have hr := (Complex.continuous_re.tendsto _).comp ht
  simpa [Function.comp_def, samples, F, integral_complex_ofReal, Complex.real_smul,
    ← Complex.ofReal_sum] using hr

private theorem fourier_ne_one {x : AddCircle T} {j : ℤ}
    (h : ¬ (addOrderOf x : ℤ) ∣ j) : fourier j x ≠ 1 := by
  intro he
  apply h
  rw [addOrderOf_dvd_iff_zsmul_eq_zero]
  apply injective_toCircle hT.out.ne'
  rw [toCircle_zero]
  exact Subtype.ext he

omit hT in
private theorem fourier_nsmul (j : ℤ) (x : AddCircle T) (k : ℕ) :
    fourier j (k • x) = (fourier j x) ^ k := by
  rw [fourier_apply, smul_comm, toCircle_nsmul, Circle.coe_pow, fourier_apply]

/-- Irrational rotations sample every continuous observable with its
Haar mean. No Diophantine condition beyond infinite order is needed. -/
theorem tendsto_average_rotation {x : AddCircle T} (hx : addOrderOf x = 0)
    {f : AddCircle T → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (k • x))
      atTop (𝓝 (∫ y, f y ∂haarAddCircle)) := by
  refine tendsto_average_of_fourier (fun _ k ↦ k • x) (fun j hj ↦ ?_) hf
  have hne : fourier j x ≠ 1 := fourier_ne_one (by simp [hx, hj])
  have hnorm : ‖fourier j x‖ = 1 := Circle.norm_coe _
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (2 / ‖fourier j x - 1‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht
  simp_rw [fourier_nsmul]
  rw [geom_sum_eq hne, norm_smul, Real.norm_of_nonneg (by positivity), norm_div,
    div_eq_inv_mul (2 / _) (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hnorm, one_pow, norm_one]; norm_num)

/-- The finite grid average of every nontrivial Fourier mode is
exactly zero whenever the mesh size does not divide the frequency. -/
theorem sum_fourier_grid_eq_zero {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : ¬ (n : ℤ) ∣ j)
    (θ : AddCircle T) :
    ∑ k ∈ Finset.range n, fourier j (θ + k • ((T / n : ℝ) : AddCircle T)) = 0 := by
  let x : AddCircle T := ↑(T / (n : ℝ))
  have horder : addOrderOf x = n := addOrderOf_period_div hn
  have hne : fourier j x ≠ 1 := fourier_ne_one (by rwa [horder])
  have hpow : (fourier j x) ^ n = 1 := by
    rw [← fourier_nsmul, ← horder, addOrderOf_nsmul_eq_zero, fourier_eval_zero]
  have he (k : ℕ) : fourier j (θ + k • x) = fourier j θ * (fourier j x) ^ k := by
    rw [← fourier_nsmul, fourier_apply, smul_add, toCircle_add]
    rfl
  change ∑ k ∈ Finset.range n, fourier j (θ + k • x) = 0
  simp_rw [he]
  rw [← Finset.mul_sum, geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-- The empirical measures of equally spaced momenta converge to Haar
measure, with arbitrary shifts at every length. -/
theorem tendsto_average_grid (θ : ℕ → AddCircle T)
    {f : AddCircle T → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (θ n + k • ((T / n : ℝ) : AddCircle T)))
      atTop (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  refine tendsto_average_of_fourier (fun n k ↦ θ n + k • ((T / n : ℝ) : AddCircle T))
    (fun j hj ↦ ?_) hf
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [eventually_gt_atTop j.natAbs] with n hn
  have hnd : ¬ (n : ℤ) ∣ j := fun hd ↦ hn.not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natCast_dvd.mp hd))
  rw [sum_fourier_grid_eq_zero (by omega) hnd, smul_zero]

end AddCircle
