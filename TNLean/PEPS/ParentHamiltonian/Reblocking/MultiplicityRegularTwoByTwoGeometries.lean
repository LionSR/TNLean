/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoUnitary

/-!
# Parent ground spaces, open rectangles, and twisted cylinders for `L_G^{⊕ r}`

Using the translation-invariant local block unitary `exists_localMultRegTwoByTwoAmbientUnitary`,
the generic four-valent open-network theorem `multRegOpenNet_renorm`, and the all-period torus
theorem `exists_multRegTwoByTwoAmbientUnitary_torus`, this module establishes the remaining
geometries for every faithful fixed point `U_r = L_G^{⊕ r}` (`r ≥ 1`):

1. **Parent ground-space and orthogonal-projector conjugation
   (`exists_multRegTwoByTwoAmbientUnitary_parentGroundSpace`, `w, h ≥ 2`):** for arbitrary complete
   positive four-spin labelled plaquette parent Hamiltonians `H_f, H_c`, `Uren` conjugates
   `ker H_f` onto `ker H_c ⊗ ℂ Ω` and `projF` onto `projC ⊗ |Ω⟩⟨Ω|`, yielding a Hilbert-space
   unitary isomorphism `Φ : ker H_f ≃ₗᵢ[ℂ] ker H_c` of dimension
   `|CommutingPairConjugacyClass G|`.
2. **Open-boundary rectangles (`exists_multRegTwoByTwoAmbientUnitary_openRect`, `w, h ≥ 1`):**
   the same `Uloc` extracts `(r |G|)`-dimensional interior Bell pairs and an orthonormal
   `(r |G|)^{2 (w + h)}`-dimensional boundary surplus subspace.
3. **Twisted cylinders (`exists_multRegTwoByTwoAmbientUnitary_cylinder`, `w, h ≥ 1`):**
   for every horizontal seam twist `g ∈ G`, the same `Uloc` extracts `(r |G|)`-dimensional interior
   Bell pairs and an orthonormal `(r |G|)^{2 w}`-dimensional boundary surplus subspace.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6,
Theorems 5.7, 5.9, and 6.9 (`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915). See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace TNLean.PEPS

section MultiplicityRegularParentGroundSpace
variable {G : Type*} [Group G] [Fintype G] {r : ℕ} [NeZero r]
variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
local instance : Fact (1 < w * 2) := ⟨by have := Fact.out (p := 1 < w); omega⟩
local instance : Fact (1 < h * 2) := ⟨by have := Fact.out (p := 1 < h); omega⟩

/-- **Parent ground-space and orthogonal-projector conjugation for `L_G^{⊕ r}` (`w, h ≥ 2`):**
the depth-1 ambient unitary `Uren` conjugates `ker H_f` onto `ker H_c ⊗ ℂ Ω` and `projF` onto
`projC ⊗ |Ω⟩⟨Ω|` for arbitrary complete positive four-spin labelled plaquette parent Hamiltonians.
Source: SCP10, Theorems 5.7 and 5.9, Observation 6.6. -/
theorem exists_multRegTwoByTwoAmbientUnitary_parentGroundSpace {d : ℕ}
    (a : (Fin 4 → G × Fin r) → Fin d → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a))
    (Pf : (q : TorusVertex (w * 2) (h * 2)) →
      Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hPf : ∀ q, IsTorusLabelledPlaquetteParent (fun t r' d' l ↦ a ![t, r', d', l]) q (Pf q))
    (Pc : (q : TorusVertex w h) →
      Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent (fun t r' d' l ↦ a ![t, r', d', l]) q (Pc q)) :
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
      torusLabelledPlaquetteRegion Pf).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion Pc).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → Fin d),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        let Uren := openNetRenormUnitary (kitaevPeriodicTilingEquiv (width := w) (height := h)) Uloc
        let M := Matrix.toEuclideanLin.symm Uren.toLinearMap
        let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
        let projF := Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap
        let projC := Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap
        ‖Ω‖ = 1 ∧
          Submodule.map Uren.toLinearMap Gf = Submodule.map (physicalStateProductRight Ω) Gc ∧
          M * projF * Mᴴ =
            Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) ∧
          ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc, ∀ x : Gf, Uren x.val = physicalStateProduct (Φ x).val Ω := by
  classical
  dsimp only
  let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
    torusLabelledPlaquetteRegion Pf).hamiltonian
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
    torusLabelledPlaquetteRegion Pc).hamiltonian
  let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
  obtain ⟨c, hc, ι, Uloc, hω, _, hcl, _⟩ :=
    exists_multRegTwoByTwoAmbientUnitary_torus (w := w) (h := h) a ha
  let Uren := openNetRenormUnitary (kitaevPeriodicTilingEquiv (width := w) (height := h)) Uloc
  let M := Matrix.toEuclideanLin.symm Uren.toLinearMap
  let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
  let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
  have hRpos : 0 < R := multRegOpenNetScale_pos hc
  have haInj := (isGIsometric_torusLegRep_of_multRegFourLeg ha).toIsGInjective
  have hSemi := isSemiRegular_multiplicityRegularMatrix G r
  have hker_eq {w' h' : ℕ} [NeZero w'] [NeZero h'] [Fact (1 < w')] [Fact (1 < h')]
      (P' : (q : TorusVertex w' h') → Matrix (RegionPhysicalConfig (d := d)
        (torusLabelledPlaquetteRegion q)) _ ℂ)
      (hP' : ∀ q, IsTorusLabelledPlaquetteParent (fun t r' d' l ↦ a ![t, r', d', l]) q (P' q)) :
      let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w' h' ↦ Fin d)
        torusLabelledPlaquetteRegion P').hamiltonian
      (Matrix.toEuclideanLin H).ker = Submodule.span ℂ (Set.range
          fun p : {p : G × G // Commute p.1 p.2} ↦ WithLp.toLp 2 (torusGClosure (width := w')
            (height := h') (multiplicityRegularMatrix G r)
            (fun t r' d' l ↦ a ![t, r', d', l]) p.1.1 p.1.2)) ∧
      Module.finrank ℂ (Matrix.toEuclideanLin H).ker =
        Nat.card (CommutingPairConjugacyClass G) := by
    intro H
    have hlift : (Matrix.toEuclideanLin H).ker = Submodule.map
        (WithLp.linearEquiv 2 ℂ ((TorusVertex w' h' → Fin d) → ℂ)).symm.toLinearMap
        (Matrix.mulVecLin H).ker := by
      ext ψ; exact ⟨fun h0 ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h0, rfl⟩,
        fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩
    exact ⟨by rw [hlift,
          haInj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
            hSemi P' hP', Submodule.map_span, ← Set.range_comp]; rfl,
      by rw [hlift, LinearEquiv.finrank_map_eq]
         exact haInj.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hSemi P' hP'⟩
  obtain ⟨hGf, hdimf⟩ := hker_eq Pf hPf; obtain ⟨hGc, hdimc⟩ := hker_eq Pc hPc
  have hmap : Submodule.map Uren.toLinearMap Gf =
      Submodule.map (physicalStateProductRight Ω) Gc := by
    rw [show Gf = _ from hGf, show Gc = _ from hGc, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ ?_)
      (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ ?_)
    · change Uren _ ∈ _; rw [(hcl p.1.1 p.1.2).2.2.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    · change physicalStateProductRight Ω _ ∈ _
      rw [show physicalStateProductRight Ω _ = (R : ℂ)⁻¹ • Uren _ from by
        change physicalStateProduct _ Ω = _; rw [(hcl p.1.1 p.1.2).2.2.1, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hMlin : Matrix.toEuclideanLin M = Uren.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hMadj : Matrix.toEuclideanLin Mᴴ = Uren.symm.toLinearMap := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hMlin]; ext1 y
    exact ext_inner_left ℂ fun x ↦ by
      rw [LinearMap.adjoint_inner_right]; simpa using Uren.inner_map_map x (Uren.symm y)
  have hproj : M * Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap * Mᴴ =
      Matrix.kroneckerMap (· * ·) (Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap)
        (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) := by
    rw [← toMatrix_starProjection_map_physicalStateProductRight Gc Ω hω]
    apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext1 y
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hMlin, hMadj,
      LinearEquiv.apply_symm_apply]
    exact (Uren.toLinearIsometry.map_starProjection Gf (Uren.symm y)).trans <| by
      change (Submodule.map Uren.toLinearMap Gf).starProjection (Uren (Uren.symm y)) = _
      rw [Uren.apply_symm_apply]; exact congrArg (fun K : Submodule ℂ _ ↦ K.starProjection y) hmap
  let J := (physicalStateProductRightIsometry (ι := TorusVertex w h → Fin d) Ω hω).comp
    Gc.subtypeₗᵢ
  have hJ : LinearMap.range J.toLinearMap = Submodule.map (physicalStateProductRight Ω) Gc := by
    ext z; exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩
  let Φ : Gf ≃ₗᵢ[ℂ] Gc := ((submoduleIsometryEquiv Uren Gf _ hmap).trans
    (LinearIsometryEquiv.ofEq _ _ hJ.symm)).trans J.equivRange.symm
  exact ⟨c, hc, ι, Uloc, hω, hmap, hproj, hdimf.trans hdimc.symm, hdimf, Φ, fun x ↦
    (congrArg Subtype.val (LinearIsometryEquiv.apply_symm_apply J.equivRange
      (LinearIsometryEquiv.ofEq _ _ hJ.symm (submoduleIsometryEquiv Uren Gf _ hmap x)))).symm⟩

end MultiplicityRegularParentGroundSpace

section MultiplicityRegularOpenAndCylinder
variable {G P : Type*} [Group G] [Fintype G] {r : ℕ} [NeZero r]

/-- Split a paired coarse boundary configuration `B → (G × Fin r)²` into fine boundary labels via
`eB : B × Fin 2 ≃ FB`. Source: SCP10, Observation 6.6. -/
def multRegSplitBoundary {B FB : Type*} (eB : B × Fin 2 ≃ FB)
    (β : B → (G × Fin r) × (G × Fin r)) (fb : FB) : G × Fin r :=
  let p := eB.symm fb; if p.2 = 0 then (β p.1).1 else (β p.1).2

/-- Relative `G`-invariant surplus label `((a₁, k₁), (a₂, k₂)) ↦ (a₁⁻¹ a₂, k₂)` on each coarse
open boundary leg. Source: SCP10, Observation 6.6. -/
def multRegBoundarySurplus {B : Type*} (β : B → (G × Fin r) × (G × Fin r)) (b : B) : G × Fin r :=
  ((β b).1.1⁻¹ * (β b).2.1, (β b).2.2)

private theorem doubleCoord_sub1_geo (n : ℕ) [NeZero n] (u : ZMod n) :
    kitaevDoubleCoordinateEquiv n (u, 1) - 1 = kitaevDoubleCoordinateEquiv n (u, 0) :=
  (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv, kitaevTiledRight] using
    (congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := n) (height := 1)
      ((u, 0), 2))).symm)).symm

private theorem doubleCoord_sub0_geo (n : ℕ) [NeZero n] (u : ZMod n) :
    kitaevDoubleCoordinateEquiv n (u, 0) - 1 = kitaevDoubleCoordinateEquiv n (u - 1, 1) :=
  (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv, kitaevTiledRight,
    sub_add_cancel] using (congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := n)
      (height := 1) ((u - 1, 0), 1))).symm)).symm

/-- **Open-rectangle `2 × 2` ambient unitary RG for `L_G^{⊕ r}` (`w, h ≥ 1`, `r ≥ 1`):**
the local block unitary `Uloc ∈ U(P^4)` extracts `(r |G|)`-dimensional interior Bell pairs and an
orthonormal `(r |G|)^{2 (w + h)}`-dimensional boundary surplus subspace. Source: SCP10, Obs. 6.6. -/
theorem exists_multRegTwoByTwoAmbientUnitary_openRect [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Urect := openNetRenormUnitary (openRectTilingEquiv w h) Uloc
        let Ωrect := multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι
        let Rrect := multRegOpenNetScale G r (OpenRectVertex w h) (OpenRectInteriorBond w h) c
        Orthonormal ℂ Ωrect ∧
          Module.finrank ℂ (Submodule.span ℂ (Set.range Ωrect)) =
            (Fintype.card G * r) ^ (2 * (w + h)) ∧
          ∀ β : OpenRectBoundary w h → (G × Fin r) × (G × Fin r),
            Urect (multRegOpenNetState (openRectLegEquiv (w * 2) (h * 2)) (fun _ ↦ 1) a
              (multRegSplitBoundary (openRectFineBoundaryEquiv w h) β)) =
            (Rrect : ℂ) • physicalStateProduct
              (multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1) a (Prod.fst ∘ β))
              (Ωrect (multRegBoundarySurplus β)) := by
  classical
  dsimp only
  let ι := multRegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localMultRegTwoByTwoAmbientUnitary a ha ι
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  let rectBondEq : (OpenRectInteriorBond w h × Fin 2) ⊕ (OpenRectVertex w h × Fin 4) ≃
      OpenRectInteriorBond (w * 2) (h * 2) :=
    { toFun
        | Sum.inl (Sum.inl (x, y), k) =>
            Sum.inl (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val + (1 - k.val), by omega⟩)
        | Sum.inl (Sum.inr (x, y), k) =>
            Sum.inr (⟨2 * x.val + k.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
        | Sum.inr ((x, y), 0) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
        | Sum.inr ((x, y), 1) => Sum.inr (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val, by omega⟩)
        | Sum.inr ((x, y), 2) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
        | Sum.inr ((x, y), 3) => Sum.inr (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
      invFun
        | Sum.inl (x, y) => if hx : x.val % 2 = 1 then
            Sum.inl (Sum.inl (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩),
              ⟨1 - y.val % 2, by omega⟩)
          else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩),
            if y.val % 2 = 1 then 0 else 2)
        | Sum.inr (x, y) => if hy : y.val % 2 = 1 then
            Sum.inl (Sum.inr (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩),
              ⟨x.val % 2, by omega⟩)
          else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩),
            if x.val % 2 = 1 then 1 else 3)
      left_inv z := by
        rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
        · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
        · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
        · fin_cases i <;> (dsimp only; split_ifs <;>
            first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
      right_inv e := by
        rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> (dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega) }
  have hOR : Orthonormal ℂ (multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) ι) :=
    orthonormal_iff_ite.mpr (multRegOpenNetEmbeddedAncilla_inner _ ι)
  refine ⟨c, hc, ι, Uloc, hOR,
    by rw [finrank_span_eq_card hOR.linearIndependent, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]; congr 1; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
    fun β ↦ ?_⟩
  refine multRegOpenNet_renorm (openRectLegEquiv w h) (openRectLegEquiv (w * 2) (h * 2))
    (openRectTilingEquiv w h) rectBondEq (fun _ ↦ 1) (fun _ ↦ 1) a ι c Uloc hU β _
    fun η xint ⟨x, y⟩ k j ↦ ?_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
  all_goals
    simp only [twoByTwoSiteLegs, openRectTilingEquiv, finProdFinEquiv, openLegConfig,
      openRectLegEquiv, hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Prod.map_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, HSMul.hSMul, SMul.smul, multRegAct, multRegPairAct, one_mul]
    try split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, rectBondEq, openRectFineBoundaryEquiv,
        multRegSplitBoundary, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.isValue]
      try split_ifs <;> try omega
      all_goals
        try simp only [Fin.ext_iff, Fin.val_zero]
        try split_ifs <;> try omega
        all_goals
          first
            | (apply congrArg (fun p : OpenRectVertex w h ↦ xint p _);
                exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
            | (first
                | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).1)
                | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).2)
                | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).1)
                | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).2)
               try simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
               try exact ⟨by omega, by omega⟩
               try omega)

/-- **Twisted-cylinder `2 × 2` ambient unitary RG for `L_G^{⊕ r}` (`w, h ≥ 1`, `r ≥ 1`):**
the twist-independent local block unitary `Uloc ∈ U(P^4)` extracts `(r |G|)`-dimensional interior
Bell pairs and an orthonormal `(r |G|)^{2 w}`-dimensional boundary surplus subspace for every
horizontal seam twist `g ∈ G`. Source: SCP10, Observations 6.5–6.6, Theorem 6.9. -/
theorem exists_multRegTwoByTwoAmbientUnitary_cylinder [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Ucyl := openNetRenormUnitary (cylTilingEquiv w h) Uloc
        let Ωcyl := multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι
        let Rcyl := multRegOpenNetScale G r (CylVertex w h) (CylInteriorBond w h) c
        Orthonormal ℂ Ωcyl ∧
          Module.finrank ℂ (Submodule.span ℂ (Set.range Ωcyl)) =
            (Fintype.card G * r) ^ (2 * w) ∧
          ∀ (g : G) (β : CylBoundary w → (G × Fin r) × (G × Fin r)),
            let twC : CylInteriorBond w h → G := fun e ↦ match e with
              | Sum.inl (x, _) => if x + 1 = 0 then g else 1 | Sum.inr _ => 1
            let twF : CylInteriorBond (w * 2) (h * 2) → G := fun e ↦ match e with
              | Sum.inl (x, _) => if x + 1 = 0 then g else 1 | Sum.inr _ => 1
            Ucyl (multRegOpenNetState (cylLegEquiv (w * 2) (h * 2)) twF a
              (multRegSplitBoundary (cylFineBoundaryEquiv w) β)) =
            (Rcyl : ℂ) • physicalStateProduct
              (multRegOpenNetState (cylLegEquiv w h) twC a (Prod.fst ∘ β))
              (Ωcyl (multRegBoundarySurplus β)) := by
  classical
  dsimp only
  let ι := multRegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localMultRegTwoByTwoAmbientUnitary a ha ι
  have hh := NeZero.pos h
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  let cylBondEq : (CylInteriorBond w h × Fin 2) ⊕ (CylVertex w h × Fin 4) ≃
      CylInteriorBond (w * 2) (h * 2) :=
    { toFun
        | Sum.inl (Sum.inl (x, y), k) =>
            Sum.inl (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val + (1 - k.val), by omega⟩)
        | Sum.inl (Sum.inr (x, y), k) =>
            Sum.inr (kitaevDoubleCoordinateEquiv w (x, k), ⟨2 * y.val + 1, by omega⟩)
        | Sum.inr ((x, y), 0) =>
            Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val + 1, by omega⟩)
        | Sum.inr ((x, y), 1) =>
            Sum.inr (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val, by omega⟩)
        | Sum.inr ((x, y), 2) =>
            Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
        | Sum.inr ((x, y), 3) =>
            Sum.inr (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
      invFun
        | Sum.inl (xf, y) => let p := (kitaevDoubleCoordinateEquiv w).symm xf
            if p.2 = 1 then
              Sum.inl (Sum.inl (p.1, ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
            else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if y.val % 2 = 1 then 0 else 2)
        | Sum.inr (xf, y) => let p := (kitaevDoubleCoordinateEquiv w).symm xf
            if hy : y.val % 2 = 1 then Sum.inl (Sum.inr (p.1, ⟨y.val / 2, by omega⟩), p.2)
            else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if p.2 = 1 then 1 else 3)
      left_inv z := by
        rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
        · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
            first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
        · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
            first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
        · fin_cases i <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
            first
              | contradiction | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
      right_inv e := by
        rcases e with ⟨xf, y⟩ | ⟨xf, y⟩ <;>
          obtain ⟨⟨x, b⟩, rfl⟩ := (kitaevDoubleCoordinateEquiv w).surjective xf <;>
          fin_cases b <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
            first | contradiction | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)) }
  have hOC : Orthonormal ℂ (multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι) :=
    orthonormal_iff_ite.mpr (multRegOpenNetEmbeddedAncilla_inner _ ι)
  refine ⟨c, hc, ι, Uloc, hOC,
    by rw [finrank_span_eq_card hOC.linearIndependent, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]; congr 1; simp only [Fintype.card_sum, ZMod.card]; omega,
    fun g β ↦ ?_⟩
  refine multRegOpenNet_renorm (cylLegEquiv w h) (cylLegEquiv (w * 2) (h * 2))
    (cylTilingEquiv w h) cylBondEq _ _ a ι c Uloc hU β _ fun η xint ⟨x, y⟩ k j ↦ ?_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
  all_goals
    simp only [twoByTwoSiteLegs, cylTilingEquiv, finProdFinEquiv, openLegConfig, cylLegEquiv,
      hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, doubleCoord_sub0_geo, doubleCoord_sub1_geo, kitaevDoubleCoordinateEquiv_seam,
      true_and, false_and, zero_ne_one, ↓reduceIte]
    try split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, cylBondEq, cylFineBoundaryEquiv, multRegSplitBoundary,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, HSMul.hSMul, SMul.smul,
        multRegAct, multRegPairAct, one_mul]
      try split_ifs <;> try omega
      all_goals
        try simp only [Fin.ext_iff, Fin.val_zero, ↓reduceIte]
        try split_ifs <;> try omega
        all_goals first
          | (apply congrArg (fun p : CylVertex w h ↦ xint p _);
              exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).1)
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).2)
              | (apply congrArg (multRegAct g); first
                  | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).1)
                  | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).2))
             try simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
             exact ⟨trivial, by omega⟩)

end MultiplicityRegularOpenAndCylinder
end TNLean.PEPS
