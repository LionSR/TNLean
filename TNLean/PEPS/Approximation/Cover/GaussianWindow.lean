/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.TwoSidedEvolution
public import QICLean.Spectral.Filter.Gaussian.MatrixIntegral

/-!
# Gaussian averaging of the two-sided estimate

One linear functional reads an overlap, another a residual vector.
The same tail estimate controls both.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    {Q R : EuclideanSpace ℂ n} {T δ : ℝ}

open MeasureTheory ProbabilityTheory GaussianFilter
open scoped NNReal

/-- Filter centered at zero. The Hamiltonian already has the proposed
energy subtracted. -/
noncomputable def window (G : Matrix n n ℂ) (s : ℝ≥0) :=
  gaussianIntertwiner s G 0 1

private theorem path_zero_generator (t : ℝ) :
    hermitianUnitaryPath (0 : Matrix n n ℂ) t = 1 := by
  simp [hermitianUnitaryPath]

theorem window_eq_integral (G : Matrix n n ℂ) (s : ℝ≥0) :
    window G s = ∫ t : ℝ, hermitianUnitaryPath G t ∂gaussianReal 0 s := by
  simp [window, gaussianIntertwiner, path_zero_generator]

theorem integrable_path (hG : G.IsHermitian) (s : ℝ≥0) :
    Integrable (hermitianUnitaryPath G) (gaussianReal 0 s) := by
  simpa [path_zero_generator] using
    integrable_intertwinerIntegrand s hG isHermitian_zero (1 : Matrix n n ℂ)

theorem norm_window_le (hG : G.IsHermitian) (s : ℝ≥0) : ‖window G s‖ ≤ 1 :=
  (norm_gaussianIntertwiner_le s hG isHermitian_zero 1).trans
    (CStarRing.norm_le_one_of_mem_unitary (one_mem _))

theorem window_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hG : G.IsHermitian) (s : ℝ≥0) (L : Matrix n n ℂ →L[ℂ] E) {x : E} {K : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hall : ∀ t, ‖L (hermitianUnitaryPath G t) - x‖ ≤ K)
    (hnear : ∀ t : ℝ, |t| ≤ T → ‖L (hermitianUnitaryPath G t) - x‖ ≤ δ) :
    ‖L (window G s) - x‖ ≤ δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * K := by
  let μ := gaussianReal 0 s
  let f := fun t : ℝ ↦ L (hermitianUnitaryPath G t) - x
  have h := integrable_path hG s
  have hi : Integrable f μ := (L.integrable_comp h).sub (integrable_const _)
  have he : L (window G s) - x = ∫ t, f t ∂μ := by
    rw [window_eq_integral, ← L.integral_comp_comm h]
    unfold f μ
    rw [integral_sub (L.integrable_comp h) (integrable_const _)]
    simp
  have ht := norm_integral_sub_setIntegral_le
    (Filter.Eventually.of_forall hall) (measurableSet_Icc (a := -T) (b := T)) hi
  have hb : ‖∫ t in Set.Icc (-T) T, f t ∂μ‖ ≤ δ :=
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun t ht ↦ hnear t (abs_le.mpr ht))).trans (mul_le_of_le_one_right hδ measureReal_le_one)
  rw [he]
  rw [norm_sub_rev] at ht
  exact (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add hb (ht.trans (mul_le_mul_of_nonneg_right (measure_compl_Icc_le s hT) hK)))

theorem window_preserved (hG : G.IsHermitian) (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (s : ℝ≥0)
    (h : ∀ t : ℝ, |t| ≤ T → ‖amplitude Q R (hermitianUnitaryPath G t) - ⟪Q, R⟫_ℂ‖ ≤ δ) :
    ‖amplitude Q R (window G s) - ⟪Q, R⟫_ℂ‖ ≤
      δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 := by
  refine window_estimate hG s _ (by norm_num) hT hδ ?_ h
  intro t
  have h₁ := (norm_amplitude_le hQ hR _).trans (path_norm_le hG t)
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) Q R).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans hR)
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

theorem window_amplitude_le {ι : Type*} [Fintype ι] (hG : G.IsHermitian)
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) {M : ι → Matrix n n ℂ} (hs : ∑ i, M i = G)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (h : ∀ i, SmallOnOneSide G (M i) Q R T δ) (s : ℝ≥0) :
    ‖amplitude Q R (window G s) - ⟪Q, R⟫_ℂ‖ ≤
      Fintype.card ι * δ * T + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 := by
  exact window_preserved hG hQ hR hT (by positivity) s
    fun _ ht ↦ amplitude_evolution_le hG hQ hR hs hδ h ht

end TNLean.PEPS.TorusCover
