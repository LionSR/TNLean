/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.CZX.CZXSimpleRegionBoundary
public import TNLean.PEPS.Examples.CZX.CZXBoundaryChain
public import TNLean.PEPS.Examples.CZX.CZXRegionSymmetry
public import TNLean.Algebra.QubitBasics

/-!
# Faithful effective boundary map for arbitrary simple-dual-boundary CZX regions

For any torus region `R` equipped with a `SimpleDualBoundary R P` (including nonrectangular
regions with concave corners), every nonzero coefficient of the actual open-region contraction
forces consecutive clockwise boundary bonds to carry the same qubit at their shared boundary
plaquette. Convex corners (1 site in `R`), straight edges (2 sites in `R`), and concave corners
(3 sites in `R`) are all handled uniformly via the local plaquette-connectivity lemma
`czx_plaquette_qubit_eq_of_not_checkerboard`.

Conversely, any assignment of `P` independent boundary plaquette spins extends to a global
plaquette configuration witnessing a physical selector for the corresponding column of
`B.boundaryMatrix`. Hence `B.boundaryMatrix` is injective, its columns span the exact image of
`openRegionMap (czxPEPS width height) R` of dimension `2 ^ P`, and the physical on-site CZX
symmetry intertwines with the cyclic boundary monomial operator.

**Scope restriction (simple torus graph):** both periods are at least three; see
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

**Local fix (CZX bond orientation):** bottom and left crossing bonds reverse their native bond
pairs; see `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`.

## Main definitions

* `TNLean.PEPS.SimpleDualBoundary.boundaryLabels`, `TNLean.PEPS.SimpleDualBoundary.coordinatesEquiv`
* `TNLean.PEPS.SimpleDualBoundary.effectiveBoundaryConfig`,
  `TNLean.PEPS.SimpleDualBoundary.boundaryMatrix`

## Main results

* `TNLean.PEPS.SimpleDualBoundary.boundaryLabels_mem_range_of_openRegionWeight_ne_zero`
* `TNLean.PEPS.SimpleDualBoundary.exists_plaquetteBoundary`
* `TNLean.PEPS.SimpleDualBoundary.exists_boundaryMatrix_selector`
* `TNLean.PEPS.SimpleDualBoundary.boundaryMatrix_mulVec_injective`
* `TNLean.PEPS.SimpleDualBoundary.range_openRegionMap`
* `TNLean.PEPS.SimpleDualBoundary.finrank_range_openRegionMap`
* `TNLean.PEPS.SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_monomial`

## References

* [arXiv:1106.4752](https://arxiv.org/abs/1106.4752), Section IV, CZX model boundary,
  lines 330–345.
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127), Appendix A, CZX PEPS and CZX MPU,
  lines 2502–2605.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ}
variable [Fact (2 < width)] [Fact (2 < height)]

/-! ### Local plaquette-qubit equality around convex, straight, and concave corners -/

private theorem czx_component_constraints'
    (ζ : Edge (torusGraph width height) → Fin 4) (v : TorusVertex width height) (s : Fin 16)
    (hn : (czxPEPS width height).component v (fun e ↦ ζ e.val) s ≠ 0) :
    ζ (torusUpEdge v) = Fin.twoProdEquiv (czxTopLeft s, czxTopRight s) ∧
      ζ (torusRightEdge v) = Fin.twoProdEquiv (czxTopRight s, czxBottomRight s) ∧
      ζ (torusDownEdge v) = Fin.twoProdEquiv (czxBottomLeft s, czxBottomRight s) ∧
      ζ (torusLeftEdge v) = Fin.twoProdEquiv (czxTopLeft s, czxBottomLeft s) := by
  change czxSiteTensor (ζ (torusUpEdge v)) (ζ (torusRightEdge v))
    (czxBondSwap (ζ (torusDownEdge v))) (czxBondSwap (ζ (torusLeftEdge v))) s ≠ 0 at hn
  simp only [czxSiteTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hn
  refine ⟨hn.1, hn.2.1, ?_, ?_⟩
  · apply czxBondSwap.injective
    simpa only [czxBondSwap_czxBond] using hn.2.2.1
  · apply czxBondSwap.injective
    simpa only [czxBondSwap_czxBond] using hn.2.2.2

private theorem czx_horizontal_qubits'
    (ζ : Edge (torusGraph width height) → Fin 4)
    (v : TorusVertex width height) (s t : Fin 16)
    (hs : (czxPEPS width height).component v (fun e ↦ ζ e.val) s ≠ 0)
    (ht : (czxPEPS width height).component (v.1 + 1, v.2) (fun e ↦ ζ e.val) t ≠ 0) :
    czxTopRight s = czxTopLeft t ∧ czxBottomRight s = czxBottomLeft t := by
  have hr := (czx_component_constraints' ζ v s hs).2.1
  have hl := (czx_component_constraints' ζ (v.1 + 1, v.2) t ht).2.2.2
  rw [torusLeftEdge_add_one] at hl
  exact Prod.mk.inj (Fin.twoProdEquiv.injective (hr.symm.trans hl))

private theorem czx_vertical_qubits'
    (ζ : Edge (torusGraph width height) → Fin 4)
    (v : TorusVertex width height) (s t : Fin 16)
    (hs : (czxPEPS width height).component v (fun e ↦ ζ e.val) s ≠ 0)
    (ht : (czxPEPS width height).component (v.1, v.2 + 1) (fun e ↦ ζ e.val) t ≠ 0) :
    czxTopLeft s = czxBottomLeft t ∧ czxTopRight s = czxBottomRight t := by
  have hu := (czx_component_constraints' ζ v s hs).1
  have hd := (czx_component_constraints' ζ (v.1, v.2 + 1) t ht).2.2.1
  rw [torusDownEdge_add_one] at hd
  exact Prod.mk.inj (Fin.twoProdEquiv.injective (hu.symm.trans hd))

/-- The value `x` is the qubit at plaquette `p` of one of the sites of `R` around `p`. -/
private def IsPlaquetteQubit (R : Finset (TorusVertex width height))
    (σ : TorusVertex width height → Fin 16) (p : TorusVertex width height) (x : Fin 2) : Prop :=
  ((p.1 - 1, p.2) ∈ R ∧ x = czxBottomRight (σ (p.1 - 1, p.2))) ∨
    (p ∈ R ∧ x = czxBottomLeft (σ p)) ∨
    ((p.1, p.2 - 1) ∈ R ∧ x = czxTopLeft (σ (p.1, p.2 - 1))) ∨
    ((p.1 - 1, p.2 - 1) ∈ R ∧ x = czxTopRight (σ (p.1 - 1, p.2 - 1)))

/-- The two qubits of a clockwise-oriented crossing bond are the qubits of its inner site at the
tail plaquette and at the head plaquette. -/
private theorem czx_oriented_qubits
    (R : Finset (TorusVertex width height))
    (ζ : Edge (torusGraph width height) → Fin 4)
    (σ : TorusVertex width height → Fin 16)
    (hn : ∀ v ∈ R, (czxPEPS width height).component v (fun e ↦ ζ e.val) (σ v) ≠ 0)
    (e : Edge (torusGraph width height)) (he : ManyBody.IsRegionBoundaryEdge R e) :
    IsPlaquetteQubit R σ (czxBoundaryTailPlaquette R e)
        (Fin.twoProdEquiv.symm (czxOrientBoundaryBond R e (ζ e))).1 ∧
      IsPlaquetteQubit R σ (czxBoundaryHeadPlaquette R e)
        (Fin.twoProdEquiv.symm (czxOrientBoundaryBond R e (ζ e))).2 := by
  obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
  · rw [show torusEdgeEquiv (Sum.inl v) = torusRightEdge v from rfl] at he ⊢
    rcases (isRegionBoundaryEdge_torusRightEdge_iff ..).mp he with ⟨hv, _⟩ | ⟨hv, hw⟩
    · have hc := (czx_component_constraints' ζ v (σ v) (hn _ hv)).2.1
      simp [IsPlaquetteQubit, czxOrientBoundaryBond, hv, hc]
    · have hc := (czx_component_constraints' ζ _ _ (hn _ hw)).2.2.2
      rw [torusLeftEdge_add_one] at hc
      simp [IsPlaquetteQubit, czxOrientBoundaryBond, hv, hw, hc]
  · rw [show torusEdgeEquiv (Sum.inr v) = torusUpEdge v from rfl] at he ⊢
    rcases (isRegionBoundaryEdge_torusUpEdge_iff ..).mp he with ⟨hv, _⟩ | ⟨hv, hw⟩
    · have hc := (czx_component_constraints' ζ v (σ v) (hn _ hv)).1
      simp [IsPlaquetteQubit, czxOrientBoundaryBond, hv, hc]
    · have hc := (czx_component_constraints' ζ _ _ (hn _ hw)).2.2.1
      rw [torusDownEdge_add_one] at hc
      simp [IsPlaquetteQubit, czxOrientBoundaryBond, hv, hw, hc]

/-- At any plaquette `p` free of checkerboard pinches, all sites of `R` incident to `p` carry the
exact same corner qubit at `p`. Hence an incoming boundary edge and an outgoing boundary edge at
`p` agree on their shared plaquette qubit (covering convex corners, straight edges, and concave
corners uniformly). -/
theorem czx_plaquette_qubit_eq_of_not_checkerboard
    (R : Finset (TorusVertex width height))
    (ζ : Edge (torusGraph width height) → Fin 4)
    (σ : TorusVertex width height → Fin 16)
    (hn : ∀ v ∈ R, (czxPEPS width height).component v (fun e ↦ ζ e.val) (σ v) ≠ 0)
    (p : TorusVertex width height)
    (hnc₁ : ¬ ((p.1 - 1, p.2) ∈ R ∧ p ∉ R ∧ (p.1, p.2 - 1) ∈ R ∧ (p.1 - 1, p.2 - 1) ∉ R))
    (hnc₂ : ¬ ((p.1 - 1, p.2) ∉ R ∧ p ∈ R ∧ (p.1, p.2 - 1) ∉ R ∧ (p.1 - 1, p.2 - 1) ∈ R))
    (eIn eOut : Edge (torusGraph width height))
    (heIn : ManyBody.IsRegionBoundaryEdge R eIn) (heOut : ManyBody.IsRegionBoundaryEdge R eOut)
    (hpIn : czxBoundaryHeadPlaquette R eIn = p) (hpOut : czxBoundaryTailPlaquette R eOut = p) :
    (Fin.twoProdEquiv.symm (czxOrientBoundaryBond R eIn (ζ eIn))).2 =
      (Fin.twoProdEquiv.symm (czxOrientBoundaryBond R eOut (ζ eOut))).1 := by
  let vTL : TorusVertex width height := (p.1 - 1, p.2)
  let vTR : TorusVertex width height := p
  let vBR : TorusVertex width height := (p.1, p.2 - 1)
  let vBL : TorusVertex width height := (p.1 - 1, p.2 - 1)
  have hN : vTL ∈ R → vTR ∈ R → czxBottomRight (σ vTL) = czxBottomLeft (σ vTR) := by
    intro h1 h2
    have hv : (vTL.1 + 1, vTL.2) = vTR := Prod.ext (sub_add_cancel _ _) rfl
    have h := czx_horizontal_qubits' ζ vTL (σ vTL) (σ vTR) (hn _ h1) (hv.symm ▸ hn _ h2)
    exact h.2
  have hE : vBR ∈ R → vTR ∈ R → czxTopLeft (σ vBR) = czxBottomLeft (σ vTR) := by
    intro h1 h2
    have hv : (vBR.1, vBR.2 + 1) = vTR := Prod.ext rfl (sub_add_cancel _ _)
    have h := czx_vertical_qubits' ζ vBR (σ vBR) (σ vTR) (hn _ h1) (hv.symm ▸ hn _ h2)
    exact h.1
  have hS : vBL ∈ R → vBR ∈ R → czxTopRight (σ vBL) = czxTopLeft (σ vBR) := by
    intro h1 h2
    have hv : (vBL.1 + 1, vBL.2) = vBR := Prod.ext (sub_add_cancel _ _) rfl
    have h := czx_horizontal_qubits' ζ vBL (σ vBL) (σ vBR) (hn _ h1) (hv.symm ▸ hn _ h2)
    exact h.1
  have hW : vBL ∈ R → vTL ∈ R → czxTopRight (σ vBL) = czxBottomRight (σ vTL) := by
    intro h1 h2
    have hv : (vBL.1, vBL.2 + 1) = vTL := Prod.ext rfl (sub_add_cancel _ _)
    have h := czx_vertical_qubits' ζ vBL (σ vBL) (σ vTL) (hn _ h1) (hv.symm ▸ hn _ h2)
    exact h.2
  have hDiag1 : vTL ∈ R → vBR ∈ R → czxBottomRight (σ vTL) = czxTopLeft (σ vBR) := by
    intro h1 h3
    by_cases h2 : vTR ∈ R
    · exact (hN h1 h2).trans (hE h3 h2).symm
    · by_cases h4 : vBL ∈ R
      · exact (hW h4 h1).symm.trans (hS h4 h3)
      · exact absurd ⟨h1, h2, h3, h4⟩ hnc₁
  have hDiag2 : vTR ∈ R → vBL ∈ R → czxBottomLeft (σ vTR) = czxTopRight (σ vBL) := by
    intro h2 h4
    by_cases h1 : vTL ∈ R
    · exact (hN h1 h2).symm.trans (hW h4 h1).symm
    · by_cases h3 : vBR ∈ R
      · exact (hE h3 h2).symm.trans (hS h4 h3).symm
      · exact absurd ⟨h1, h2, h3, h4⟩ hnc₂
  have hIn := hpIn ▸ (czx_oriented_qubits R ζ σ hn eIn heIn).2
  have hOut := hpOut ▸ (czx_oriented_qubits R ζ σ hn eOut heOut).1
  rcases hIn with ⟨a1, ha⟩ | ⟨a2, ha⟩ | ⟨a3, ha⟩ | ⟨a4, ha⟩ <;>
    rcases hOut with ⟨b1, hb⟩ | ⟨b2, hb⟩ | ⟨b3, hb⟩ | ⟨b4, hb⟩ <;>
    rw [ha, hb]
  · exact hN a1 b2
  · exact hDiag1 a1 b3
  · exact (hW b4 a1).symm
  · exact (hN b1 a2).symm
  · exact (hE b3 a2).symm
  · exact hDiag2 a2 b4
  · exact (hDiag1 b1 a3).symm
  · exact hE a3 b2
  · exact (hS b4 a3).symm
  · exact hW a4 b1
  · exact (hDiag2 b2 a4).symm
  · exact hS a4 b3

/-! ### Faithful boundary map on a `SimpleDualBoundary` -/

namespace SimpleDualBoundary

variable {R : Finset (TorusVertex width height)} {P : ℕ} [NeZero P]
variable (B : SimpleDualBoundary R P)

/-- Clockwise-oriented boundary bond labels of `R` along `B`. -/
noncomputable def boundaryLabels (μ : RegionBoundaryConfig (czxPEPS width height) R) :
    Fin P → Fin 4 :=
  fun i ↦ czxOrientBoundaryBond R (B.edgeEquiv i).val (μ (B.edgeEquiv i))

/-- Bijective change of coordinates from native crossing-bond labels to clockwise-oriented
labels. -/
noncomputable def coordinatesEquiv :
    RegionBoundaryConfig (czxPEPS width height) R ≃ (Fin P → Fin 4) :=
  (Equiv.arrowCongr B.edgeEquiv.symm (Equiv.refl (Fin 4))).trans
    (Equiv.piCongrRight fun i ↦ czxOrientBoundaryBond R (B.edgeEquiv i).val)

@[simp] theorem coordinatesEquiv_apply (μ : RegionBoundaryConfig (czxPEPS width height) R) :
    B.coordinatesEquiv μ = B.boundaryLabels μ := rfl

/-- Native virtual boundary configuration carrying the effective plaquette spins
`c : Fin P → Fin 2`. -/
noncomputable def effectiveBoundaryConfig (c : Fin P → Fin 2) :
    RegionBoundaryConfig (czxPEPS width height) R :=
  B.coordinatesEquiv.symm (czxBoundaryLegs P c)

/-- Matrix of literal open-region columns indexed by the `P` independent boundary plaquette
spins. -/
noncomputable def boundaryMatrix :
    Matrix (RegionPhysicalConfig (d := 16) R) (Fin P → Fin 2) ℂ :=
  fun σ c ↦ openRegionWeight (czxPEPS width height) R (B.effectiveBoundaryConfig c) σ

theorem effectiveBoundaryConfig_injective : Function.Injective B.effectiveBoundaryConfig :=
  B.coordinatesEquiv.symm.injective.comp (czxBoundaryLegs_injective P)

/-- Every supported boundary configuration of `openRegionWeight (czxPEPS width height) R` lies in
the cyclic adjacent-plaquette image `Set.range (czxBoundaryLegs P)`. -/
theorem boundaryLabels_mem_range_of_openRegionWeight_ne_zero
    (μ : RegionBoundaryConfig (czxPEPS width height) R)
    (σ : RegionPhysicalConfig (d := 16) R)
    (h : openRegionWeight (czxPEPS width height) R μ σ ≠ 0) :
    ∃ c : Fin P → Fin 2, B.boundaryLabels μ = czxBoundaryLegs P c := by
  classical
  rw [openRegionWeight_czxPEPS] at h
  have hex : ∃ η : RegionIncidentConfig (czxPEPS width height) R,
      regionIncidentBoundaryLabel (czxPEPS width height) R η = μ ∧
        regionIncidentWeight (czxPEPS width height) R η σ ≠ 0 := by
    by_contra hc
    simp [hc] at h
  obtain ⟨η, hημ, hηw⟩ := hex
  let ζ : Edge (torusGraph width height) → Fin 4 :=
    fun e ↦ if he : ManyBody.IsRegionIncidentEdge R e then η ⟨e, he⟩ else 0
  let σext : TorusVertex width height → Fin 16 :=
    fun v ↦ if hv : v ∈ R then σ ⟨v, hv⟩ else 0
  have hcomp : ∀ v ∈ R, (czxPEPS width height).component v (fun e ↦ ζ e.val) (σext v) ≠ 0 := by
    intro v hv
    have hv' := (Finset.prod_ne_zero_iff.mp hηw) ⟨v, hv⟩ (Finset.mem_univ _)
    have hζ : (fun e : IncidentEdge (torusGraph width height) v ↦ ζ e.val) =
        fun e ↦ η ⟨e.val, isRegionIncidentEdge_of_regionVertex R ⟨v, hv⟩ e⟩ := by
      funext e
      exact dite_eq_left (isRegionIncidentEdge_of_regionVertex R ⟨v, hv⟩ e)
    simpa [σext, hv, hζ] using hv'
  have hζμ : ∀ i : Fin P, ζ (B.edgeEquiv i).val = μ (B.edgeEquiv i) := fun i ↦ by
    have htouch := ManyBody.isRegionBoundaryEdge_touches R (B.edgeEquiv i).property
    have h1 : ζ (B.edgeEquiv i).val = η ⟨(B.edgeEquiv i).val, htouch⟩ := dite_eq_left htouch
    exact h1.trans (congrFun hημ (B.edgeEquiv i))
  let c : Fin P → Fin 2 := fun i ↦ (Fin.twoProdEquiv.symm (B.boundaryLabels μ i)).1
  refine ⟨c, funext fun i ↦ ?_⟩
  have hnc := B.not_checkerboard (i + 1)
  have hq := czx_plaquette_qubit_eq_of_not_checkerboard R ζ σext hcomp (B.plaquette (i + 1))
    hnc.1 hnc.2 (B.edgeEquiv i).val (B.edgeEquiv (i + 1)).val (B.edgeEquiv i).property
      (B.edgeEquiv (i + 1)).property
    (B.head_eq i) (B.tail_eq (i + 1))
  rw [hζμ i, hζμ (i + 1)] at hq
  change B.boundaryLabels μ i = Fin.twoProdEquiv (c i, c (i + 1))
  rw [← Equiv.apply_symm_apply Fin.twoProdEquiv (B.boundaryLabels μ i)]
  apply congrArg Fin.twoProdEquiv
  exact Prod.ext rfl hq

/-- Any effective boundary spin configuration `c : Fin P → Fin 2` extends to a global plaquette
bit assignment realizing `B.effectiveBoundaryConfig c`. -/
theorem exists_plaquetteBoundary (c : Fin P → Fin 2) :
    ∃ q : TorusVertex width height → Fin 2,
      (fun e ↦ czxPlaquetteBondConfig q e.val) = B.effectiveBoundaryConfig c := by
  classical
  let q := Function.extend B.plaquette c (fun _ ↦ (0 : Fin 2))
  have hq : ∀ i, q (B.plaquette i) = c i := B.plaquette.injective.extend_apply c (fun _ ↦ 0)
  refine ⟨q, B.coordinatesEquiv.injective ?_⟩
  rw [effectiveBoundaryConfig, Equiv.apply_symm_apply]
  change B.boundaryLabels (fun e ↦ czxPlaquetteBondConfig q e.val) = czxBoundaryLegs P c
  funext i
  dsimp only [boundaryLabels]
  rw [czxBoundaryOrientedPlaquetteBond, B.tail_eq i, B.head_eq i, hq i, hq (i + 1)]
  rfl

/-- Every effective boundary spin column has a physical selector configuration. -/
theorem exists_boundaryMatrix_selector (c : Fin P → Fin 2) :
    ∃ σ, ∀ c', B.boundaryMatrix σ c' = if c' = c then 1 else 0 := by
  classical
  obtain ⟨q, hμ⟩ := B.exists_plaquetteBoundary c
  let σ : RegionPhysicalConfig (d := 16) R := fun v ↦ czxPlaquettePhysical q v.val
  have hself : openRegionWeight (czxPEPS width height) R (B.effectiveBoundaryConfig c) σ = 1 := by
    rw [← hμ]
    exact openRegionWeight_czxPlaquettePhysical R q
  refine ⟨σ, fun c' ↦ ?_⟩
  by_cases hc : c' = c
  · simpa [hc, boundaryMatrix] using hself
  · have hne : B.effectiveBoundaryConfig c ≠ B.effectiveBoundaryConfig c' :=
      fun he ↦ hc (B.effectiveBoundaryConfig_injective he).symm
    have hz := openRegionWeight_czxPEPS_disjoint R _ _ hne σ
    rw [hself, star_one, one_mul] at hz
    simpa only [boundaryMatrix, hc, ite_false] using hz

/-- The effective boundary map `B.boundaryMatrix` is injective. -/
theorem boundaryMatrix_mulVec_injective : Function.Injective B.boundaryMatrix.mulVec := by
  classical
  intro f g hfg
  funext c
  obtain ⟨σ, hσ⟩ := B.exists_boundaryMatrix_selector c
  have he := congrFun hfg σ
  simpa [Matrix.mulVec, dotProduct, hσ] using he

/-- The effective boundary columns span precisely the image of
`openRegionMap (czxPEPS width height) R`. -/
theorem range_openRegionMap :
    LinearMap.range (openRegionMap (czxPEPS width height) R) =
      Submodule.span ℂ (Set.range fun c σ ↦ B.boundaryMatrix σ c) := by
  classical
  rw [openRegionMap, Fintype.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨μ, rfl⟩
    by_cases hz : openRegionWeight (czxPEPS width height) R μ = 0
    · simp [hz]
    · obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hz
      obtain ⟨c, hc⟩ := B.boundaryLabels_mem_range_of_openRegionWeight_ne_zero μ σ hσ
      have hμ : μ = B.effectiveBoundaryConfig c := by
        apply B.coordinatesEquiv.injective
        rw [coordinatesEquiv_apply, effectiveBoundaryConfig, Equiv.apply_symm_apply]
        exact hc
      rw [hμ]
      exact Submodule.subset_span ⟨c, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact Submodule.subset_span ⟨B.effectiveBoundaryConfig c, rfl⟩

/-- The actual open-region image of any simple-dual-boundary CZX region has dimension `2 ^ P`. -/
theorem finrank_range_openRegionMap (B : SimpleDualBoundary R P) :
    Module.finrank ℂ (LinearMap.range (openRegionMap (czxPEPS width height) R)) = 2 ^ P := by
  classical
  rw [B.range_openRegionMap]
  have hlin := Matrix.mulVec_injective_iff.mp B.boundaryMatrix_mulVec_injective
  have hcol : B.boundaryMatrix.col = (fun c σ ↦ B.boundaryMatrix σ c) := rfl
  rw [hcol] at hlin
  simpa using finrank_span_eq_card hlin

/-! ### Physical symmetry intertwining on a `SimpleDualBoundary` -/

private theorem coordinatesEquiv_flip (μ : RegionBoundaryConfig (czxPEPS width height) R) :
    B.coordinatesEquiv (czxRegionBoundaryFlip R μ) =
      fun i ↦ czxLegFlip (B.coordinatesEquiv μ i) := by
  funext i
  simp only [coordinatesEquiv_apply, boundaryLabels, czxRegionBoundaryFlip, czxOrientBoundaryBond]
  by_cases h : czxBoundaryNeedsSwap R (B.edgeEquiv i).val = true
  · simp only [h, ↓reduceIte]
    exact (czxLegFlip_swap _).symm
  · simp [h]
    rfl

private theorem effectiveBoundaryConfig_flip (c : Fin P → Fin 2) :
    czxRegionBoundaryFlip R (B.effectiveBoundaryConfig c) =
      B.effectiveBoundaryConfig (fun i ↦ (c i).rev) := by
  apply B.coordinatesEquiv.injective
  rw [B.coordinatesEquiv_flip]
  simp only [effectiveBoundaryConfig, Equiv.apply_symm_apply]
  funext i
  simp [czxBoundaryLegs]

private theorem regionBoundaryPhase_coordinates
    (μ : RegionBoundaryConfig (czxPEPS width height) R) :
    czxRegionBoundaryPhase R μ = ∏ i : Fin P, czxLegPhase (B.coordinatesEquiv μ i) := by
  classical
  calc
    czxRegionBoundaryPhase R μ = ∏ i : Fin P, czxLegPhase (μ (B.edgeEquiv i)) :=
      (Fintype.prod_equiv B.edgeEquiv _ _ fun _ ↦ rfl).symm
    _ = ∏ i : Fin P, czxLegPhase (B.coordinatesEquiv μ i) := by
      apply Finset.prod_congr rfl
      intro i _
      change czxLegPhase (μ (B.edgeEquiv i)) =
        czxLegPhase (czxOrientBoundaryBond R (B.edgeEquiv i).val (μ (B.edgeEquiv i)))
      rw [czxOrientBoundaryBond]
      by_cases h : czxBoundaryNeedsSwap R (B.edgeEquiv i).val = true
      · simp only [h, ↓reduceIte]
        exact (czxLegPhase_swap _).symm
      · simp [h]
        rfl

/-- On any simple-dual-boundary region image, the physical on-site symmetry flips every effective
plaquette spin with one controlled phase per adjacent boundary pair. -/
theorem regionPhysicalMap_boundaryMatrix_column (c : Fin P → Fin 2) :
    regionPhysicalMap R (fun _ ↦ czxOnSite) (fun σ ↦ B.boundaryMatrix σ c) =
      (∏ i : Fin P, czxLegPhase (czxBoundaryLegs P c i)) •
        (fun σ ↦ B.boundaryMatrix σ (fun i ↦ (c i).rev)) := by
  have hphys := regionPhysicalMap_czxOnSite_openRegionWeight R (B.effectiveBoundaryConfig c)
  rw [B.regionBoundaryPhase_coordinates, B.effectiveBoundaryConfig_flip] at hphys
  simpa only [boundaryMatrix, effectiveBoundaryConfig, Equiv.apply_symm_apply] using hphys

/-- Physical on-site CZX symmetry intertwines `B.boundaryMatrix` with the cyclic boundary
monomial operator `(∏ X_i)(∏ CZ_{i,i+1})` on `P` effective plaquette spins. -/
theorem regionPhysicalProductMatrix_boundaryMatrix_monomial :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * B.boundaryMatrix =
      B.boundaryMatrix *
        Matrix.monomial (Equiv.piCongrRight fun _ : Fin P ↦ Fin.revPerm)
          (fun c ↦ ∏ i : Fin P, czxLegPhase (czxBoundaryLegs P c i)) := by
  classical
  ext σ c
  have hphys := congrFun (B.regionPhysicalMap_boundaryMatrix_column c) σ
  have hflip : (Equiv.piCongrRight fun _ : Fin P ↦ Fin.revPerm) c = (fun i ↦ (c i).rev) := rfl
  simpa [regionPhysicalMap_apply, regionPhysicalProductMatrix, Matrix.mul_apply,
    Matrix.monomial_apply, mul_ite, hflip, mul_comm] using hphys

end SimpleDualBoundary

end TNLean.PEPS
