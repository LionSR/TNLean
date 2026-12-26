/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Gap transport for projection sums on a reducing subspace

Let `P_i` and `P'_i` be two finite families of orthogonal projections that all commute with an
orthogonal projection `Π`. If an invertible `F` preserves the range of `Π` and carries `ker P_i`
to `ker P'_i` there, and if `∑ P'_i ≥ 1` on the kernel of `Π`, then a gap of `∑ P_i` passes to
`∑ P'_i`, with a constant that depends only on the norms of `F` and `F⁻¹`.

This is the form in which a frustration-free gap survives an invertible on-site deformation that
acts nontrivially only on boundedly many sites of every configuration of low energy.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ComplexOrder Matrix

namespace LinearMap.IsSymmetricProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two symmetric projections with the same kernel are equal. -/
theorem eq_of_ker_eq [FiniteDimensional ℂ E] {P Q : E →ₗ[ℂ] E}
    (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (h : ∀ v, P v = 0 ↔ Q v = 0) : P = Q := by
  refine hP.ext hQ ?_
  have hrange (R : E →ₗ[ℂ] E) (hR : R.IsSymmetricProjection) :
      LinearMap.range R = (LinearMap.ker R)ᗮ := by
    rw [← hR.isSymmetric.orthogonal_range, Submodule.orthogonal_orthogonal]
  rw [hrange P hP, hrange Q hQ, Submodule.ext (p := LinearMap.ker P) (q := LinearMap.ker Q) h]

/-- **Gap transport on a reducing subspace.** See the module docstring. -/
theorem forall_hasEigenvalue_sum_of_reducing [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι]
    {P P' : ι → E →ₗ[ℂ] E} {R : E →ₗ[ℂ] E}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hP' : ∀ i, (P' i).IsSymmetricProjection)
    (hR : R.IsSymmetricProjection)
    (hc : ∀ i, Commute (P i) R) (hc' : ∀ i, Commute (P' i) R)
    (F : E ≃ₗ[ℂ] E) (hF : ∀ v, F (R v) = R (F v))
    (hker : ∀ i v, R v = v → (P i v = 0 ↔ P' i (F v) = 0))
    (hoff : ∀ v, R v = 0 → ‖v‖ ^ 2 ≤ (⟪v, (∑ i, P' i) v⟫_ℂ).re)
    {B C δ : ℝ} (hB : 0 < B) (hC : 0 < C) (hδ : 0 < δ)
    (hFwd : ∀ v, ‖F v‖ ≤ C * ‖v‖) (hInv : ∀ v, ‖F.symm v‖ ≤ B * ‖v‖)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P' i) μ →
      μ = 0 ∨ ((min (δ / (B ^ 2 * C ^ 2)) 1 : ℝ) : ℂ) ≤ μ := by
  have hRR (v : E) : R (R v) = R v := LinearMap.congr_fun hR.isIdempotentElem v
  have hcv (i : ι) (v : E) : P i (R v) = R (P i v) := LinearMap.congr_fun (hc i) v
  have hcv' (i : ι) (v : E) : P' i (R v) = R (P' i v) := LinearMap.congr_fun (hc' i) v
  have hQ (i : ι) : (P i * R).IsSymmetricProjection :=
    ⟨(hP i).isIdempotentElem.mul_of_commute (hc i) hR.isIdempotentElem,
      (hP i).isSymmetric.mul_of_commute hR.isSymmetric (hc i)⟩
  have hQ' (i : ι) : (P' i * R).IsSymmetricProjection :=
    ⟨(hP' i).isIdempotentElem.mul_of_commute (hc' i) hR.isIdempotentElem,
      (hP' i).isSymmetric.mul_of_commute hR.isSymmetric (hc' i)⟩
  have hsum : (∑ i, P i * R) = (∑ i, P i) * R := (Finset.sum_mul ..).symm
  have hsum' : (∑ i, P' i * R) = (∑ i, P' i) * R := (Finset.sum_mul ..).symm
  have hcs : ∀ v, (∑ i, P i) (R v) = R ((∑ i, P i) v) := fun v ↦ by
    simp only [LinearMap.sum_apply, hcv, map_sum]
  have hcs' : ∀ v, (∑ i, P' i) (R v) = R ((∑ i, P' i) v) := fun v ↦ by
    simp only [LinearMap.sum_apply, hcv', map_sum]
  have hGapR : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i * R) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
    intro μ hμ
    by_cases h0 : μ = 0
    · exact .inl h0
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hev : (∑ i, P i) (R v) = μ • v := by
      have := hv.apply_eq_smul
      rwa [hsum] at this
    have hRv : R v = v := by
      have h := congrArg R hev
      rw [← hcs, hRR, hev, map_smul] at h
      exact (smul_right_injective E h0 h).symm
    exact hGap μ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rwa [hRv] at hev), hv.2⟩)
  have hdef (i : ι) : F.symm.deformedConstraintProjection (P i * R) = P' i * R := by
    refine eq_of_ker_eq (F.symm.deformedConstraintProjection_isSymmetricProjection _) (hQ' i)
      fun w ↦ ?_
    have h₁ : F.symm.deformedConstraintProjection (P i * R) w = 0 ↔
        P i (R (F.symm w)) = 0 := by
      rw [← LinearMap.mem_ker, LinearEquiv.ker_deformedConstraintProjection]
      rfl
    rw [h₁, hker i _ (hRR _), hF, F.apply_symm_apply]
    rfl
  have hG := F.symm.forall_hasEigenvalue_sum_deformedConstraintProjection
    (fun i ↦ P i * R) hQ hB hC hδ hInv hFwd hGapR
  simp only [hdef] at hG
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  by_cases hRv : R v = 0
  · right
    have hle := hoff v hRv
    rw [hv.apply_eq_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at hle
    have hsymm : (∑ i, P' i).IsSymmetric := by
      intro x y
      simp only [LinearMap.sum_apply, sum_inner, inner_sum, (hP' _).isSymmetric x y]
    have him : (starRingEnd ℂ) μ = μ := hsymm.conj_eigenvalue_eq_self hμ
    have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv.2) 2
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, μ = t := Complex.conj_eq_iff_real.mp him
    have ht : ‖v‖ ^ 2 ≤ t * ‖v‖ ^ 2 := by
      have hcast : ((t : ℂ) * ((‖v‖ : ℂ)) ^ 2).re = t * ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact hle.trans_eq hcast
    have : (1 : ℝ) ≤ t := by nlinarith
    exact Complex.real_le_real.mpr ((min_le_right _ _).trans this)
  · have hev : (∑ i, P' i * R) (R v) = μ • R v := by
      rw [hsum']
      change (∑ i, P' i) (R (R v)) = _
      rw [hRR, hcs', hv.apply_eq_smul, map_smul]
    exact (hG μ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hev, hRv⟩)).imp_right
        (Complex.real_le_real.mpr (min_le_left _ _)).trans

end LinearMap.IsSymmetricProjection

/-- Two orthogonal projection matrices that annihilate the same vectors are equal. -/
theorem IsStarProjection.eq_of_mulVec_eq_zero_iff {n : Type*} [Fintype n] {P Q : Matrix n n ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : ∀ v, P *ᵥ v = 0 ↔ Q *ᵥ v = 0) : P = Q := by
  classical
  refine Matrix.toEuclideanLin.injective (LinearMap.IsSymmetricProjection.eq_of_ker_eq
    (Matrix.isSymmetricProjection_toEuclideanLin_iff.mpr hP)
    (Matrix.isSymmetricProjection_toEuclideanLin_iff.mpr hQ) fun v ↦ ?_)
  simpa only [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using h v.ofLp
