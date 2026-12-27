/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.LowEnergyPerturbation

/-!
# Operator-norm approximation to the whole ground projector

Two directions of subspace closeness and a uniform approximation on every
eigenvalue of the clipped Hamiltonian suffice. No sum over ground vectors
occurs. This transfers the restricted residual estimates from ALVV,
arXiv:1602.08828v2, Corollary 4.6 to an operator-norm estimate.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix ComplexOrder

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι]

private theorem norm_missing_le {S T : Submodule ℂ E}
    {δ ε : ℝ} (hST : Submodule.IsCloseTo δ S T) (hε : 0 ≤ ε) (hδ : δ ≤ ε ^ 2) :
    ‖(1 - S.starProjection) * T.starProjection‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
  have h1 := Submodule.isCloseTo_iff.mp hST _ (T.starProjection_apply_mem x)
  have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (T.starProjection x) S
  rw [Submodule.starProjection_orthogonal_val] at h2
  change ‖T.starProjection x - S.starProjection (T.starProjection x)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ δ * ‖T.starProjection x‖ ^ 2 := by linarith only [h1, h2]
    _ ≤ ε ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul hδ (pow_le_pow_left₀ (norm_nonneg _) (T.norm_starProjection_apply_le x) _)
        (sq_nonneg _) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- Two-sided subspace closeness estimates control the operator-norm
distance of the orthogonal projections, independently of their rank. -/
theorem projection_distance_le {S T : Submodule ℂ E}
    {δ ε : ℝ} (hST : Submodule.IsCloseTo δ S T) (hTS : Submodule.IsCloseTo δ T S)
    (hε : 0 ≤ ε) (hδ : δ ≤ ε ^ 2) :
    ‖S.starProjection - T.starProjection‖ ≤ 2 * ε := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hr := norm_missing_le hST hε hδ
  have hl : ‖S.starProjection * (1 - T.starProjection)‖ ≤ ε := by
    rw [← norm_star, star_mul, star_sub, star_one, (isSelfAdjoint_starProjection T).star_eq,
      (isSelfAdjoint_starProjection S).star_eq]
    exact norm_missing_le hTS hε hδ
  have hdiff : S.starProjection - T.starProjection =
      S.starProjection * (1 - T.starProjection) - (1 - S.starProjection) * T.starProjection := by
    rw [mul_sub, sub_mul, one_mul, mul_one]
    abel
  rw [hdiff, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hl hr)

private theorem spectral_span_eval (v : OrthonormalBasis ι ℂ E) (a : ι → ℝ)
    (c : ℝ) (j : ι) :
    (Submodule.spectralSpanLE v a c).starProjection (v j) =
      (↑(if a j ≤ c then (1 : ℝ) else 0) : ℂ) • v j := by
  classical
  by_cases hj : a j ≤ c
  · have hm : v j ∈ Submodule.spectralSpanLE v a c := Submodule.subset_span ⟨j, hj, rfl⟩
    rw [ite_eq_left hj, Complex.ofReal_one, one_smul, Submodule.starProjection_eq_self_iff.mpr hm]
  · have h := Submodule.starProjection_orthogonal_spectralSpanLE v a c (v j)
    rw [Submodule.starProjection_orthogonal_val] at h
    have heq : (WithLp.toLp 2 fun i ↦ if c < a i then v.repr (v j) i else 0) =
        v.repr (v j) := by
      ext i
      by_cases hij : i = j
      · subst i
        simp [lt_of_not_ge hj]
      · simp [OrthonormalBasis.repr_self, hij]
    rw [heq, LinearIsometryEquiv.symm_apply_apply] at h
    rw [ite_eq_right hj, Complex.ofReal_zero, zero_smul]
    exact sub_eq_self.mp h

/-- A filter close to one on the low band and to zero on the rest
approximates the low-band projection, uniformly in the multiplicity. -/
theorem norm_filter_sub_projection_le (v : OrthonormalBasis ι ℂ E)
    (a : ι → ℝ) (c : ℝ) (F : E →L[ℂ] E) (f : ℝ → ℝ)
    (he : ∀ j, F (v j) = (f (a j) : ℂ) • v j)
    {ε : ℝ} (hε : 0 ≤ ε) (hl : ∀ j, a j ≤ c → |1 - f (a j)| ≤ ε)
    (hh : ∀ j, c < a j → |f (a j)| ≤ ε) :
    ‖(Submodule.spectralSpanLE v a c).starProjection - F‖ ≤ ε := by
  let M := (Submodule.spectralSpanLE v a c).starProjection - F
  let r : ι → ℝ := fun j ↦ (if a j ≤ c then 1 else 0) - f (a j)
  have heig (j : ι) : M.toLinearMap (v j) = (r j : ℂ) • v j := by
    change (Submodule.spectralSpanLE v a c).starProjection (v j) - F (v j) = _
    rw [spectral_span_eval, he, ← sub_smul, ← Complex.ofReal_sub]
  have hsmall (j : ι) : |r j| ≤ ε := by
    by_cases hj : a j ≤ c
    · simpa [r, hj] using hl j hj
    · simpa [r, hj] using hh j (lt_of_not_ge hj)
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
  apply le_of_sq_le_sq _ (by positivity)
  change ‖M.toLinearMap x‖ ^ 2 ≤ _
  rw [← v.repr.norm_map (M.toLinearMap x), EuclideanSpace.norm_sq_eq,
    mul_pow, ← v.repr.norm_map x, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have h : v.repr (M.toLinearMap x) j = (r j : ℂ) * v.repr x j :=
    v.repr_apply_of_eigen r heig x j
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsmall j) _) (sq_nonneg _)

end TNLean.MPS.AreaLaw.MixedProjector
