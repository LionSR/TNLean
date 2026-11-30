/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.CZX.CZXSimpleRegionSupport
import TNLean.PEPS.Examples.CZX.CZXRectangleDensity
import TNLean.PEPS.Examples.CZX.CZXBoundaryAnomaly

/-!
# Reduced density, anomalous boundary MPU, and L-shape witness for simple-dual-boundary CZX regions

For any torus region `R` equipped with a `SimpleDualBoundary R P` (not restricted to rectangles):
1. The actual unnormalized and trace-normalized reduced densities have exact support
   `(openRegionMap (czxPEPS width height) R).range`, rank `2 ^ P`, and nonzero trace.
2. Since `P` is even (`B.even_perimeter`), the physical on-site CZX symmetry intertwines
   `B.boundaryMatrix` with the review's printed CZX matrix product operator `O_P(reviewCZXTensor)`
   with sign `+1`, and equivalently with the `P / 2`-site blocked generator of `czxBoundaryFamily`,
   whose anomaly class in `H³(ℤ₂, ℂˣ)` is nontrivial (`czxBoundaryFamily_anomalyClass_ne_zero`).
3. Non-vacuity beyond rectangles: on every torus with `width, height ≥ 3`, the three-site L-shape
   `czxLShape = {(0, 0), (1, 0), (0, 1)}` is provably not any coordinate rectangle
   (`czxLShape_ne_torusArcRectangle`) and carries an explicit `SimpleDualBoundary czxLShape 8`
   with a genuine concave corner at plaquette `(1, 1)`.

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
* `TNLean.PEPS.czxLShape`, `TNLean.PEPS.czxLShape_ne_torusArcRectangle`,
  `TNLean.PEPS.czxLShapeSimpleDualBoundary`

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

/-! ### Nonrectangular witness: the three-site L-shape on every torus (`width, height ≥ 3`) -/

/-- The three-site L-shape `{(0, 0), (1, 0), (0, 1)}` on the discrete torus. -/
def czxLShape : Finset (TorusVertex width height) :=
  {(0, 0), (1, 0), (0, 1)}

private theorem zmod_zero_ne_one {n : ℕ} [Fact (2 < n)] : (0 : ZMod n) ≠ 1 := by
  have : Fact (1 < n) := ⟨by have := Fact.out (p := 2 < n); omega⟩
  exact zero_ne_one

private theorem zmod_zero_ne_two {n : ℕ} [Fact (2 < n)] : (0 : ZMod n) ≠ 2 := by
  intro h
  have hcast : ((0 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by simpa using h
  have hval := congrArg ZMod.val hcast
  have hn : 2 < n := Fact.out
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hn] at hval
  omega

private theorem zmod_one_ne_two {n : ℕ} [Fact (2 < n)] : (1 : ZMod n) ≠ 2 := by
  intro h
  have hcast : ((1 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by simpa using h
  have hval := congrArg ZMod.val hcast
  have hn : 2 < n := Fact.out
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hn] at hval
  omega

private theorem zmod_neg_one_ne_zero {n : ℕ} [Fact (2 < n)] : (-1 : ZMod n) ≠ 0 :=
  neg_ne_zero.mpr (zmod_zero_ne_one.symm)

private theorem zmod_neg_one_ne_one {n : ℕ} [Fact (2 < n)] : (-1 : ZMod n) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    have := congrArg (fun x : ZMod n ↦ x + 1) h
    simpa [one_add_one_eq_two] using this.symm
  exact zmod_zero_ne_two h2.symm

/-- `czxLShape` is not a coordinate rectangle (neither bounded nor wrapping). -/
theorem czxLShape_ne_torusArcRectangle (s : TorusVertex width height) (xLen yLen : ℕ) :
    czxLShape (width := width) (height := height) ≠ torusArcRectangle s xLen yLen := by
  intro h
  have h10 : ((1 : ZMod width), (0 : ZMod height)) ∈ torusArcRectangle s xLen yLen := by
    rw [← h]; simp [czxLShape]
  have h01 : ((0 : ZMod width), (1 : ZMod height)) ∈ torusArcRectangle s xLen yLen := by
    rw [← h]; simp [czxLShape]
  rw [mem_torusArcRectangle] at h10 h01
  have h11 : ((1 : ZMod width), (1 : ZMod height)) ∈ torusArcRectangle s xLen yLen :=
    (mem_torusArcRectangle s xLen yLen _).mpr ⟨h10.1, h01.2⟩
  rw [← h] at h11
  simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h11
  rcases h11 with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
  · exact zmod_zero_ne_one hx.symm
  · exact zmod_zero_ne_one hy.symm
  · exact zmod_zero_ne_one hx.symm

private def czxLShapeEdge : Fin 8 → Edge (torusGraph width height)
  | 0 => torusRightEdge (-1, 0)
  | 1 => torusRightEdge (-1, 1)
  | 2 => torusUpEdge (0, 1)
  | 3 => torusRightEdge (0, 1)
  | 4 => torusUpEdge (1, 0)
  | 5 => torusRightEdge (1, 0)
  | 6 => torusUpEdge (1, -1)
  | 7 => torusUpEdge (0, -1)

private def czxLShapePlaquette : Fin 8 → TorusVertex width height
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 2)
  | 4 => (1, 1)
  | 5 => (2, 1)
  | 6 => (2, 0)
  | 7 => (1, 0)

private theorem czxLShapeEdge_isBoundary (i : Fin 8) :
    ManyBody.IsRegionBoundaryEdge (czxLShape (width := width) (height := height))
      (czxLShapeEdge i) := by
  fin_cases i
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (-1, 0))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (-1, 1))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (0, 1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, one_add_one_eq_two, zmod_zero_ne_two.symm, zmod_one_ne_two.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (0, 1))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, zmod_zero_ne_one.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (1, 0))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, zmod_zero_ne_one.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge (1, 0))
    rw [isRegionBoundaryEdge_torusRightEdge_iff]
    exact Or.inl ⟨by simp [czxLShape],
      by simp [czxLShape, one_add_one_eq_two, zmod_zero_ne_two.symm, zmod_one_ne_two.symm]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (1, -1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge (0, -1))
    rw [isRegionBoundaryEdge_torusUpEdge_iff]
    exact Or.inr ⟨by simp [czxLShape, zmod_neg_one_ne_one], by simp [czxLShape]⟩

private theorem czxLShapeEdge_injective :
    Function.Injective (czxLShapeEdge (width := width) (height := height)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [czxLShapeEdge] at h
  all_goals first
    | rfl
    | exact absurd h (torusRightEdge_ne_torusUpEdge _ _)
    | exact absurd h.symm (torusRightEdge_ne_torusUpEdge _ _)
    | (have hv := torusRightEdge_injective h
       simp only [Prod.mk.injEq] at hv
       rcases hv with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_neg_one_ne_zero
         | exact absurd h1 zmod_neg_one_ne_one
         | exact absurd h1.symm zmod_neg_one_ne_zero
         | exact absurd h1.symm zmod_neg_one_ne_one
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h2 zmod_zero_ne_one
         | exact absurd h2.symm zmod_zero_ne_one)
    | (have hv := torusUpEdge_injective h
       simp only [Prod.mk.injEq] at hv
       rcases hv with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h2 zmod_neg_one_ne_zero
         | exact absurd h2.symm zmod_neg_one_ne_zero
         | exact absurd h2 zmod_neg_one_ne_one
         | exact absurd h2.symm zmod_neg_one_ne_one)

private theorem czxLShapeEdge_surjective
    (e : {e : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (czxLShape (width := width) (height := height)) e}) :
    ∃ i : Fin 8, czxLShapeEdge i = e.1 := by
  rcases e with ⟨e, he⟩
  dsimp only
  obtain ⟨c, rfl⟩ := torusEdgeEquiv.surjective e
  rcases c with v | v
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusRightEdge v) at he
    change ∃ i : Fin 8, czxLShapeEdge i = torusRightEdge v
    rw [isRegionBoundaryEdge_torusRightEdge_iff] at he
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (by simp [czxLShape]) hw
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (-1, 0) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact ⟨0, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, 0) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact absurd (by rw [hv_eq]; simp [czxLShape]) hv
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (-1, 1) :=
          Prod.ext (by rw [← add_sub_cancel_right v.1 1, h1]; ring) h2
        exact ⟨1, by rw [hv_eq]; rfl⟩
  · change ManyBody.IsRegionBoundaryEdge czxLShape (torusUpEdge v) at he
    change ∃ i : Fin 8, czxLShapeEdge i = torusUpEdge v
    rw [isRegionBoundaryEdge_torusUpEdge_iff] at he
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd (by simp [czxLShape]) hw
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
    · simp only [czxLShape, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, -1) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact ⟨7, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (1, -1) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact ⟨6, by rw [hv_eq]; rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hv_eq : v = (0, 0) :=
          Prod.ext h1 (by rw [← add_sub_cancel_right v.2 1, h2]; ring)
        exact absurd (by rw [hv_eq]; simp [czxLShape]) hv

omit [NeZero width] [NeZero height] in
private theorem czxLShapePlaquette_injective :
    Function.Injective (czxLShapePlaquette (width := width) (height := height)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [czxLShapePlaquette, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (rcases h with ⟨h1, h2⟩
       first
         | exact absurd h1 zmod_zero_ne_one
         | exact absurd h1.symm zmod_zero_ne_one
         | exact absurd h1 zmod_zero_ne_two
         | exact absurd h1.symm zmod_zero_ne_two
         | exact absurd h1 zmod_one_ne_two
         | exact absurd h1.symm zmod_one_ne_two
         | exact absurd h2 zmod_zero_ne_one
         | exact absurd h2.symm zmod_zero_ne_one
         | exact absurd h2 zmod_zero_ne_two
         | exact absurd h2.symm zmod_zero_ne_two
         | exact absurd h2 zmod_one_ne_two
         | exact absurd h2.symm zmod_one_ne_two)

/-- Explicit `SimpleDualBoundary` of perimeter `8` for the nonrectangular three-site L-shape
`czxLShape = {(0, 0), (1, 0), (0, 1)}` on every torus with `width, height ≥ 3`, exercising
convex corners, straight edges, and the concave corner at plaquette `(1, 1)`. -/
def czxLShapeSimpleDualBoundary :
    SimpleDualBoundary (czxLShape (width := width) (height := height)) 8 where
  edgeEquiv := Equiv.ofBijective
    (fun i ↦ ⟨czxLShapeEdge i, czxLShapeEdge_isBoundary i⟩)
    ⟨fun i j h ↦ czxLShapeEdge_injective (congrArg Subtype.val h),
      fun e ↦ by
        obtain ⟨i, hi⟩ := czxLShapeEdge_surjective e
        exact ⟨i, Subtype.ext hi⟩⟩
  plaquette := ⟨czxLShapePlaquette, czxLShapePlaquette_injective⟩
  tail_eq i := by
    change czxBoundaryTailPlaquette czxLShape (czxLShapeEdge i) = czxLShapePlaquette i
    fin_cases i <;>
      simp [czxLShapeEdge, czxLShapePlaquette, czxLShape, one_add_one_eq_two, zmod_neg_one_ne_one]
  head_eq i := by
    change czxBoundaryHeadPlaquette czxLShape (czxLShapeEdge i) = czxLShapePlaquette (i + 1)
    fin_cases i <;>
      simp [czxLShapeEdge, czxLShapePlaquette, czxLShape, one_add_one_eq_two, zmod_neg_one_ne_one]

/-- Instantiation of the anomalous boundary MPU theorem on the nonrectangular L-shape
`czxLShape`: the physical on-site CZX symmetry acts on the `2 ^ 8`-dimensional reduced-density
support as the 4-site blocked generator of `czxBoundaryFamily`. -/
theorem regionPhysicalProductMatrix_czxLShape_czxBoundaryFamily :
    regionPhysicalProductMatrix (czxLShape (width := width) (height := height))
        (fun _ ↦ czxOnSite) *
      (czxLShapeSimpleDualBoundary (width := width) (height := height)).boundaryMatrix =
    (czxLShapeSimpleDualBoundary (width := width) (height := height)).boundaryMatrix *
      Matrix.reindex (czxBoundaryPairing 4 8 (by norm_num))
        (czxBoundaryPairing 4 8 (by norm_num))
        (mpo (czxBoundaryFamily.tensor orderTwoGen) 4) :=
  SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_czxBoundaryFamily
    (czxLShapeSimpleDualBoundary (width := width) (height := height))

end TNLean.PEPS
