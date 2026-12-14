/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.IsometricCompressionGap
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# Norm-gap comparisons for parent Hamiltonians

A positive weighted sum gives a norm-gap estimate for the unweighted
sum on the common kernel complement. A reducing isometry transfers a
norm-gap estimate to the compressed operator.
-/

open scoped BigOperators ComplexOrder InnerProductSpace

namespace ManyBody

/-- The gap comparison for the positively weighted blocked sum in
Rozmán–Molnár–Schuch, arXiv:2607.19078v1, Lemma `block-obc`, lines 795–811. -/
theorem norm_gap_parentSum_of_weightedSum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i ≤ 1)
    {P : ι → E →ₗ[ℂ] E} (hP : ∀ i, (P i).IsPositive) {γ : ℝ}
    (hGap : ∀ v ∈ (LinearMap.ker (∑ i, (w i : ℂ) • P i))ᗮ,
      γ * ‖v‖ ≤ ‖(∑ i, (w i : ℂ) • P i) v‖) :
    ∀ v ∈ (LinearMap.ker (∑ i, P i))ᗮ, γ * ‖v‖ ≤ ‖(∑ i, P i) v‖ :=
  (WeightedPositiveKernel.isPositive_weighted_sum (fun i ↦ (hw i).le) hP).norm_gap_of_le_of_ker_eq
    (WeightedPositiveKernel.weighted_sum_le_sum hw₁ hP)
    (WeightedPositiveKernel.ker_weighted_sum_eq_sum hw hP) hGap

/-- The restriction to a reducing image in arXiv:2203.12563v3, Section 5,
lines 1695–1777 preserves the norm gap above the kernel. -/
theorem norm_gap_parentCompression_of_commute {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : E →ₗᵢ[ℂ] F) (H : F →ₗ[ℂ] F)
    (hComm : Commute (U.toLinearMap ∘ₗ U.toLinearMap.adjoint) H) {δ : ℝ}
    (hGap : ∀ w ∈ (LinearMap.ker H)ᗮ, δ * ‖w‖ ≤ ‖H w‖)
    (v : E) (hv : v ∈ (LinearMap.ker (U.compression H))ᗮ) :
    δ * ‖v‖ ≤ ‖U.compression H v‖ := by
  have h := hGap (U v) (U.map_mem_orthogonal_ker_compression_of_commute H hComm hv)
  rwa [← U.apply_compression_of_commute H hComm, U.norm_map, U.norm_map] at h

end ManyBody
