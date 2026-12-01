/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.CZX.CZXSimpleRegionSupport
import TNLean.PEPS.Examples.CZX.CZXRectangleDensity
import TNLean.PEPS.Examples.CZX.CZXBoundaryAnomaly

/-!
# Reduced density and anomalous boundary MPU for simple-dual-boundary CZX regions

For any torus region `R` equipped with a `SimpleDualBoundary R P` (not restricted to rectangles):
1. The actual unnormalized and trace-normalized reduced densities have exact support
   `(openRegionMap (czxPEPS width height) R).range`, rank `2 ^ P`, and nonzero trace.
2. Since `P` is even (`B.even_perimeter`), the physical on-site CZX symmetry intertwines
   `B.boundaryMatrix` with the review's printed CZX matrix product operator `O_P(reviewCZXTensor)`
   with sign `+1`, and equivalently with the `P / 2`-site blocked generator of `czxBoundaryFamily`,
   whose anomaly class in `H³(ℤ₂, ℂˣ)` is nontrivial (`czxBoundaryFamily_anomalyClass_ne_zero`).

See `CZXSimpleRegionLShape` for the explicit nonrectangular perimeter-8 L-shape witness.

**Scope restriction (simple torus graph):** both periods are at least three; see
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

**Local fix (two-site blocking):** the boundary `ℤ₂` representation and its 3-cocycle anomaly
are realized via two-site blocking on `P / 2` blocked sites (always integral because `Even P`);
see `docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`.

## Main results

* `TNLean.PEPS.SimpleDualBoundary.range_regionReducedDensity`,
  `TNLean.PEPS.SimpleDualBoundary.rank_regionReducedDensity`,
  `TNLean.PEPS.SimpleDualBoundary.trace_regionReducedDensity_ne_zero`,
  `TNLean.PEPS.SimpleDualBoundary.range_normalizedRegionReducedDensity`,
  `TNLean.PEPS.SimpleDualBoundary.rank_normalizedRegionReducedDensity`
* `TNLean.PEPS.SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_review`,
  `TNLean.PEPS.SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_czxBoundaryFamily`

## References

* [arXiv:1106.4752](https://arxiv.org/abs/1106.4752), Section IV, CZX model boundary,
  lines 330–385.
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127), Appendix A, CZX PEPS and CZX MPU,
  lines 2502–2605.
-/

noncomputable section

open ManyBody (Edge)
open MPOTensor MPOTensor.GroupFamily
open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩

namespace SimpleDualBoundary

variable {R : Finset (TorusVertex width height)} {P : ℕ} [NeZero P]
variable (B : SimpleDualBoundary R P)

/-! ### Actual reduced-density support and rank -/

/-- The actual reduced density on any simple-dual-boundary CZX region has exact support equal to
the physical open-region image. -/
theorem range_regionReducedDensity (B : SimpleDualBoundary R P) :
    (Matrix.mulVecLin (regionReducedDensity (czxPEPS width height) R)).range =
      (openRegionMap (czxPEPS width height) R).range := by
  classical
  apply le_antisymm
  · exact range_regionReducedDensity_le _ _
  · rw [B.range_openRegionMap]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    obtain ⟨q, hq⟩ := B.exists_plaquetteBoundary c
    rw [range_regionReducedDensity_eq_cutRange]
    refine ⟨Pi.single (fun v ↦ czxPlaquettePhysical q v.1) 1, ?_⟩
    let M : Matrix (RegionPhysicalConfig (d := 16) R)
        (RegionPhysicalConfig (d := 16) (Finset.univ \ R)) ℂ :=
      fun σ τ ↦ stateCoeff (czxPEPS width height) (assembleRegionσ R σ τ)
    calc
      _ = M.col (fun v ↦ czxPlaquettePhysical q v.1) := Matrix.mulVec_single_one M _
      _ = _ := by
        funext σ
        change stateCoeff (czxPEPS width height)
          (assembleRegionσ R σ (fun v ↦ czxPlaquettePhysical q v.1)) = _
        rw [stateCoeff_czxPlaquetteComplement]
        exact congrArg (fun μ ↦ openRegionWeight (czxPEPS width height) R μ σ) hq

/-- The actual reduced density on any simple-dual-boundary CZX region has rank `2 ^ P`. -/
theorem rank_regionReducedDensity (B : SimpleDualBoundary R P) :
    (regionReducedDensity (czxPEPS width height) R).rank = 2 ^ P := by
  change Module.finrank ℂ (Matrix.mulVecLin _).range = _
  rw [B.range_regionReducedDensity]
  exact B.finrank_range_openRegionMap

/-- The actual reduced density on any simple-dual-boundary CZX region has nonzero trace. -/
theorem trace_regionReducedDensity_ne_zero (B : SimpleDualBoundary R P) :
    (regionReducedDensity (czxPEPS width height) R).trace ≠ 0 := by
  intro hz
  have hzero := (regionReducedDensity_posSemidef (czxPEPS width height) R).trace_eq_zero_iff.mp hz
  have hr := B.rank_regionReducedDensity
  rw [hzero, Matrix.rank_zero] at hr
  exact (pow_ne_zero P (by norm_num : (2 : ℕ) ≠ 0)) hr.symm

/-- Dividing the actual reduced density by its nonzero trace preserves the physical support. -/
theorem range_normalizedRegionReducedDensity (B : SimpleDualBoundary R P) :
    let ρ := regionReducedDensity (czxPEPS width height) R
    (Matrix.mulVecLin (ρ.trace⁻¹ • ρ)).range =
      (openRegionMap (czxPEPS width height) R).range := by
  classical
  dsimp only
  have htr := B.trace_regionReducedDensity_ne_zero
  let ρ := regionReducedDensity (czxPEPS width height) R
  have hsmul : Matrix.mulVecLin (ρ.trace⁻¹ • ρ) = ρ.trace⁻¹ • Matrix.mulVecLin ρ := by
    ext x i
    exact congrFun (Matrix.smul_mulVec _ _ _) i
  rw [hsmul, LinearMap.range_smul _ _ (inv_ne_zero htr)]
  exact B.range_regionReducedDensity

/-- The trace-normalized physical reduced density has rank `2 ^ P`. -/
theorem rank_normalizedRegionReducedDensity (B : SimpleDualBoundary R P) :
    let ρ := regionReducedDensity (czxPEPS width height) R
    (ρ.trace⁻¹ • ρ).rank = 2 ^ P := by
  change Module.finrank ℂ (Matrix.mulVecLin _).range = _
  rw [B.range_normalizedRegionReducedDensity]
  exact B.finrank_range_openRegionMap

/-! ### Printed CZX MPU intertwiner and anomalous `ℤ₂` boundary family -/

private theorem regionPhysicalProductMatrix_boundaryMatrix_czxTensor :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * B.boundaryMatrix =
      B.boundaryMatrix * MPOTensor.mpo CZXCompression.czxTensor P := by
  change @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (regionPhysicalProductMatrix R (fun _ ↦ czxOnSite)) B.boundaryMatrix =
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      B.boundaryMatrix (MPOTensor.mpo CZXCompression.czxTensor P)
  rw [B.regionPhysicalProductMatrix_boundaryMatrix_monomial, CZXCompression.mpo_czxTensor]
  apply congrArg (fun M ↦ B.boundaryMatrix * M)
  change Matrix.monomial (CZXCompression.spinFlip P) _ =
    Matrix.monomial (CZXCompression.spinFlip P) _
  apply congrArg (Matrix.monomial (CZXCompression.spinFlip P))
  funext c
  simp only [czxBoundaryLegs, czxLegPhase_czxBond, CZXCompression.czExponent,
    Finset.prod_pow_eq_pow_sum]

/-- **Printed CZX MPU on any simple-dual-boundary region:** because `P` is automatically even
(`B.even_perimeter`), the physical on-site CZX symmetry intertwines `B.boundaryMatrix` with the
review's printed CZX matrix product operator `O_P(reviewCZXTensor)` with sign `+1`.

Source: arXiv:1106.4752, lines 330–345 and 377–385; arXiv:2011.12127, Appendix A,
lines 2582–2591. -/
theorem regionPhysicalProductMatrix_boundaryMatrix_review :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * B.boundaryMatrix =
      B.boundaryMatrix * MPOTensor.mpo CZXCompression.reviewCZXTensor P := by
  change @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (regionPhysicalProductMatrix R (fun _ ↦ czxOnSite)) B.boundaryMatrix =
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      B.boundaryMatrix (MPOTensor.mpo CZXCompression.reviewCZXTensor P)
  rw [CZXCompression.mpo_reviewCZXTensor_eq_smul]
  obtain ⟨k, hk⟩ := B.even_perimeter
  have hsign : (-1 : ℂ) ^ P = 1 := by
    rw [hk, ← two_mul, pow_mul]
    norm_num
  rw [hsign, one_smul]
  exact B.regionPhysicalProductMatrix_boundaryMatrix_czxTensor

/-- **Anomalous `ℤ₂` boundary representation on any simple-dual-boundary region:** pairing
consecutive boundary plaquette spins into `P / 2` blocked sites realizes the generator of
`czxBoundaryFamily` (whose 3-cocycle anomaly class is nonzero by
`czxBoundaryFamily_anomalyClass_ne_zero`).

Source: arXiv:2011.12127, Appendix A, lines 2584–2591. -/
theorem regionPhysicalProductMatrix_boundaryMatrix_czxBoundaryFamily :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * B.boundaryMatrix =
      B.boundaryMatrix *
        Matrix.reindex
          (czxBoundaryPairing (P / 2) P (by obtain ⟨k, hk⟩ := B.even_perimeter; omega))
          (czxBoundaryPairing (P / 2) P (by obtain ⟨k, hk⟩ := B.even_perimeter; omega))
          (mpo (czxBoundaryFamily.tensor orderTwoGen) (P / 2)) := by
  rw [← mpo_reviewCZXTensor_eq_reindex]
  exact B.regionPhysicalProductMatrix_boundaryMatrix_review

end SimpleDualBoundary

end TNLean.PEPS
