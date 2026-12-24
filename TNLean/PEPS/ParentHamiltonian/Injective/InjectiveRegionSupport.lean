/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Region.RegionReducedDensity
public import TNLean.PEPS.Injectivity.Region.RegionKernelDescent
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockedRegionLeftInverse

/-!
# Regional supports of ordinary injective PEPS

The actual open-region map differs from the globally indexed blocked map
only by the number of exterior virtual assignments. Injectivity of the
blocked map therefore implies injectivity of the actual map, even without
nonzero bond dimensions. With nonzero bonds their ranges coincide.

Across a physical cut, injectivity of the complementary open-region map
identifies the reduced-density support with the regional PEPS space.

Source: CPGSV21, arXiv:2011.12127, Section IV.C.1, lines 2003–2044;
the complementary-block Schmidt-span argument is also in
arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254–582.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond
spaces as nonzero (arXiv:1804.04964, lines 582 and 1037 of
`Papers/1804.04964/paper_normal.tex`) without listing this among the
hypotheses. The site-injective consequences here take `Tensor.IsInjective`,
whose field `bondDim_pos` carries the convention; the passage from vertex
injectivity to injectivity of a blocked region uses it. The complementary-map support
theorem does not need it. Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
- [arXiv:1804.04964](https://arxiv.org/abs/1804.04964) -- *Normal projected entangled pair
  states generating the same state*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The globally indexed blocked map counts every exterior virtual assignment.
Source: the finite-region contraction of CPGSV21, Section IV.C.1,
lines 2003–2008. -/
theorem regionBlockedTensorMap_eq_exterior_smul_openRegionMap
    (A : Tensor Γ d) (R : Finset V) :
    regionBlockedTensorMap A R = (regionExteriorMultiplicity A R : ℂ) • openRegionMap A R := by
  refine LinearMap.ext fun x => funext fun σ => ?_
  simp only [regionBlockedTensorMap_apply, regionBlockedWeight_eq_exterior_mul_openRegionWeight,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, openRegionMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

/-- Injectivity of the globally indexed region family implies injectivity of
the genuine contraction. Source: ordinary regional injectivity in
arXiv:1804.04964, Section 3, lines 205–250 and 1205–1210. -/
theorem openRegionMap_injective_of_regionBlockedTensorInjective
    (A : Tensor Γ d) (R : Finset V) (hR : RegionBlockedTensorInjective A R) :
    Function.Injective (openRegionMap A R) := by
  have h := hR.fintypeLinearCombination_injective
  change Function.Injective (regionBlockedTensorMap A R) at h
  intro x y hxy
  apply h
  rw [regionBlockedTensorMap_eq_exterior_smul_openRegionMap]
  exact congrArg (fun ψ => (regionExteriorMultiplicity A R : ℂ) • ψ) hxy

/-- Contracting ordinary injective sites gives an injective actual region map.
Source: arXiv:1804.04964, Section 3, lines 205–250 and 1205–1210. -/
theorem openRegionMap_injective_of_isInjective
    (A : Tensor Γ d) (R : Finset V) (hA : A.IsInjective) :
    Function.Injective (openRegionMap A R) :=
  openRegionMap_injective_of_regionBlockedTensorInjective A R
    (regionBlockedTensorInjective_of_isVertexInjective A R hA.isVertexInjective hA.bondDim_pos)

/-- An injective open-region map realizes the full boundary dimension.
Source: the boundary-parameter count for ordinary injective PEPS in
CPGSV21, Section IV.C.1, lines 2003–2044. -/
theorem finrank_regionGroundSpace_of_injective_openRegionMap
    (A : Tensor Γ d) (R : Finset V) (hR : Function.Injective (openRegionMap A R)) :
    Module.finrank ℂ (regionGroundSpace A R) =
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, A.bondDim e.val := by
  change Module.finrank ℂ (openRegionMap A R).range = _
  rw [LinearMap.finrank_range_of_inj hR, Module.finrank_pi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun e _ => Fintype.card_fin _

/-- Nonzero virtual spaces remove the exterior multiplicity from the range.
Source: actual regional contraction in CPGSV21, Section IV.C.1,
lines 2003–2008. -/
theorem range_regionBlockedTensorMap_eq_regionGroundSpace
    (A : Tensor Γ d) (R : Finset V) (hA : ∀ e, A.bondDim e ≠ 0) :
    (regionBlockedTensorMap A R).range = regionGroundSpace A R := by
  rw [regionBlockedTensorMap_eq_exterior_smul_openRegionMap]
  exact LinearMap.range_smul _ _ (by
    exact_mod_cast regionExteriorMultiplicity_ne_zero A R hA)

/-- An injective complementary open-region map makes the physical reduced
support exactly the original regional space. No injectivity of the region
itself is needed. Source: the Schmidt-span argument in arXiv:1804.04964,
Section 3, Lemma `inj_isomorph`, lines 254–582, for the actual contraction. -/
theorem range_regionReducedDensity_eq_regionGroundSpace_of_injective_complement
    (A : Tensor Γ d) (R : Finset V)
    (hC : Function.Injective (openRegionMap A (Finset.univ \ R))) :
    (Matrix.mulVecLin (regionReducedDensity A R)).range = regionGroundSpace A R := by
  classical
  let T := openRegionCoefficientMatrix A R
  let S : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (RegionBoundaryConfig A R) ℂ :=
    fun τ μ => openRegionWeight A (Finset.univ \ R)
      (regionComplementBoundaryConfig A R μ) τ
  have hSC : Matrix.mulVecLin S = Fintype.linearCombination ℂ
      (fun μ => openRegionWeight A (Finset.univ \ R)
        (regionComplementBoundaryConfig A R μ)) := by
    refine LinearMap.ext fun x => funext fun τ => ?_
    change (∑ μ, S τ μ * x μ) = _
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hS : Function.Injective (Matrix.mulVecLin S) := by
    rw [hSC]
    have hli : LinearIndependent ℂ (openRegionWeight A (Finset.univ \ R)) :=
      linearIndependent_iff_injective_fintypeLinearCombination.mpr hC
    exact (hli.comp (regionComplementBoundaryConfigEquiv A R)
      (regionComplementBoundaryConfigEquiv A R).injective).fintypeLinearCombination_injective
  have hsurj : Function.Surjective (Matrix.mulVecLin S.transpose) :=
    (show LinearIndependent ℂ S.transpose.row from
      Matrix.mulVec_injective_iff.mp hS).mulVec_surjective
  have hM : (fun σ τ => stateCoeff A (assembleRegionσ R σ τ)) = T * S.transpose := by
    funext σ τ
    rw [stateCoeff_eq_openRegionComplement_unconditional, Matrix.mul_apply]
    rfl
  rw [range_regionReducedDensity_eq_cutRange, hM, Matrix.mulVecLin_mul,
    LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  change (Matrix.mulVecLin (openRegionCoefficientMatrix A R)).range = _
  rw [← toMatrix_openRegionMap, LinearMap.mulVecLin_toMatrix']
  rfl

/-- Every cut of an injective PEPS has the full regional support.
No connectedness of either side is required. Source: the injective
Schmidt-span argument in arXiv:1804.04964, Lemma `inj_isomorph`,
lines 254–582, and CPGSV21, Section IV.C.1, lines 2003–2044. -/
theorem range_regionReducedDensity_eq_regionGroundSpace_of_isInjective
    (A : Tensor Γ d) (R : Finset V) (hA : A.IsInjective) :
    (Matrix.mulVecLin (regionReducedDensity A R)).range = regionGroundSpace A R :=
  range_regionReducedDensity_eq_regionGroundSpace_of_injective_complement A R
    (openRegionMap_injective_of_isInjective A (Finset.univ \ R) hA)

/-- Two injective actual region maps saturate the Schmidt boundary rank.
No site injectivity or connectedness hypothesis is imposed.
Source: the complementary-block Schmidt-span argument in arXiv:1804.04964,
Section 3, Lemma `inj_isomorph`, lines 254–582. -/
theorem rank_regionReducedDensity_of_injective_open_cut
    (A : Tensor Γ d) (R : Finset V)
    (hR : Function.Injective (openRegionMap A R))
    (hC : Function.Injective (openRegionMap A (Finset.univ \ R))) :
    (regionReducedDensity A R).rank =
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, A.bondDim e.val := by
  rw [← Matrix.finrank_range_mulVecLin]
  rw [range_regionReducedDensity_eq_regionGroundSpace_of_injective_complement A R hC]
  exact finrank_regionGroundSpace_of_injective_openRegionMap A R hR

/-- Equal physical coefficient vectors determine equal regional spaces
whenever both complementary actual region maps are injective.
Source: the physical-support argument of arXiv:1804.04964,
Section 3, Lemma `inj_isomorph`, lines 254–582, applied to the genuine contraction. -/
theorem SameState.regionGroundSpace_eq_of_injective_complements
    {A B : Tensor Γ d} (hAB : SameState A B) (R : Finset V)
    (hA : Function.Injective (openRegionMap A (Finset.univ \ R)))
    (hB : Function.Injective (openRegionMap B (Finset.univ \ R))) :
    regionGroundSpace A R = regionGroundSpace B R := by
  rw [← range_regionReducedDensity_eq_regionGroundSpace_of_injective_complement A R hA,
    hAB.regionReducedDensity_eq R,
    range_regionReducedDensity_eq_regionGroundSpace_of_injective_complement B R hB]

/-- The exact Schmidt rank across an arbitrary injective cut is the product
of its crossing-bond dimensions. Source: the injective boundary count of
CPGSV21, Section IV.C.1, lines 2003–2044. -/
theorem rank_regionReducedDensity_of_isInjective
    (A : Tensor Γ d) (R : Finset V) (hA : A.IsInjective) :
    (regionReducedDensity A R).rank =
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, A.bondDim e.val :=
  rank_regionReducedDensity_of_injective_open_cut A R
    (openRegionMap_injective_of_isInjective A R hA)
    (openRegionMap_injective_of_isInjective A (Finset.univ \ R) hA)

end TNLean.PEPS
