/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularOpenRectangle
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import TNLean.PEPS.Injectivity.Regular.TorusTwoByTwoTwistedGeometry

/-!
# Parent ground spaces and twisted cylinders for `L_G^{⊕ r}`

Using the translation-invariant local block unitary `exists_localMultRegTwoByTwoAmbientUnitary`,
the generic four-valent open-network theorem `multRegOpenNet_renorm`, and the all-period torus
theorem `exists_multRegTwoByTwoAmbientUnitary_torus`, this module establishes the remaining
geometries for **every faithful fixed point `U_r = L_G^{⊕ r}` (`r ≥ 1`)** (subsuming `r = 1`):

1. **Parent ground-space and orthogonal-projector conjugation (`w, h ≥ 2`):**
   `exists_multRegTwoByTwoAmbientUnitary_parentGroundSpace` (arbitrary complete positive four-spin
   labelled plaquette parent Hamiltonians `H_f, H_c`, with PSD conjugation, kernel conjugation,
   projector conjugation `M projF Mᴴ = projC ⊗ |Ω⟩⟨Ω|`, commuting-closure membership, and
   Hilbert-space unitary isomorphism `Φ : ker H_f ≃ₗᵢ[ℂ] ker H_c` preserving normalized closures)
   and `exists_multRegTwoByTwoAmbientUnitary_plaquetteProjectorGroundSpace` (canonical plaquette
   projector specialization).
2. **Twisted cylinders (`w, h ≥ 1`, `r ≥ 1`, arbitrary `g ∈ G`):**
   `multRegCyl_renorm`, non-abelian centralizer law
   `finrank_multRegCylBoundaryImage_mul_centralizer`
   (`dim Im(Ψ^{cyl}(g)) · |Z_G(g)| = (|G| r)^{2 w}`), `finrank_multRegCylBoundaryImage_one`, and
   `exists_multRegTwoByTwoAmbientUnitary_cylinder` with full ambient unitarity, coherent sums,
   and subspace factorization for every twist `g ∈ G`.

Open networks and open rectangles are in
`TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularOpenRectangle`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6,
Theorems 5.7, 5.9, and 6.9 (`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915, 2027–2076).
See `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace TNLean.PEPS

section MultiplicityRegularParentGroundSpace
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r : ℕ} [NeZero r]
variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
local instance : Fact (1 < w * 2) := ⟨by have := Fact.out (p := 1 < w); omega⟩
local instance : Fact (1 < h * 2) := ⟨by have := Fact.out (p := 1 < h); omega⟩

/-- **Parent ground-space and orthogonal-projector conjugation for `L_G^{⊕ r}` (`w, h ≥ 2`):**
the depth-1 ambient unitary `Uren` conjugates `ker H_f` onto `ker H_c ⊗ ℂ Ω`, `H_f` to a PSD
matrix with kernel `ker H_c ⊗ ℂ Ω`, and `projF` onto `projC ⊗ |Ω⟩⟨Ω|` for arbitrary complete
positive four-spin labelled plaquette parent Hamiltonians, inducing `Φ : ker H_f ≃ₗᵢ[ℂ] ker H_c`
preserving dimension and normalized commuting closures.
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
    let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
      (multiplicityRegularMatrix G r) (fun t r' d' l ↦ a ![t, r', d', l]) g h')
    let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h)
      (multiplicityRegularMatrix G r) (fun t r' d' l ↦ a ![t, r', d', l]) g h')
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → Fin d),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
        let Uren := openNetRenormUnitary tile Uloc
        let M := twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uloc)
        let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
        let projF := Gf.starProjectionMatrix
        let projC := Gc.starProjectionMatrix
        ‖Ω‖ = 1 ∧
          Submodule.map Uren.toLinearMap Gf = Submodule.map (physicalStateProductRight Ω) Gc ∧
          (M * Hf * Mᴴ).PosSemidef ∧
          (Matrix.toEuclideanLin (M * Hf * Mᴴ)).ker =
            Submodule.map (physicalStateProductRight Ω) Gc ∧
          M * projF * Mᴴ =
            Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) ∧
          (∀ g h', (ψf g h' ∈ Gf ↔ Commute g h') ∧ (ψc g h' ∈ Gc ↔ Commute g h')) ∧
          ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc,
            (∀ x : Gf, Uren x.val = physicalStateProduct (Φ x).val Ω) ∧
            ∀ g h' (_ : Commute g h') (hf : ψf g h' ∈ Gf) (_ : ψc g h' ∈ Gc),
              (Φ ⟨(‖ψf g h'‖ : ℂ)⁻¹ • ψf g h', Gf.smul_mem _ hf⟩).val =
                (‖ψc g h'‖ : ℂ)⁻¹ • ψc g h' := by
  classical
  dsimp only
  let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
    torusLabelledPlaquetteRegion Pf).hamiltonian
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
    torusLabelledPlaquetteRegion Pc).hamiltonian
  let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
  obtain ⟨c, hc, ι, Uloc, _, hω, _, hcl, _⟩ :=
    exists_multRegTwoByTwoAmbientUnitary_torus (w := w) (h := h) a ha
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let Uren := openNetRenormUnitary tile Uloc
  let M := twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uloc)
  let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
  let R := multRegOpenNetScale G r (TorusVertex w h) (TorusLabelledBond w h) c
  have hRpos : 0 < R := multRegOpenNetScale_pos hc
  have haInj := (isGIsometric_torusLegRep_of_multRegFourLeg ha).toIsGInjective
  have hSemi := isSemiRegular_multiplicityRegularMatrix G r
  have hHf_psd : Hf.PosSemidef := ManyBody.Interaction.posSemidef_hamiltonian fun q ↦ by
    change (ManyBody.place (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
      (torusLabelledPlaquetteRegion q) (Pf q)).PosSemidef
    exact ManyBody.posSemidef_place (hPf q).1
  obtain ⟨hGf, hdimf⟩ := ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular hSemi haInj Pf hPf
  obtain ⟨hGc, hdimc⟩ := ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular hSemi haInj Pc hPc
  have hiff_f (g h' : G) :
      WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
        (multiplicityRegularMatrix G r) (fun t r' d' l ↦ a ![t, r', d', l]) g h') ∈ Gf ↔
        Commute g h' := by
    change Matrix.toEuclideanLin Hf (WithLp.toLp 2 _) = 0 ↔ Commute g h'
    rw [← haInj.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular
      hSemi Pf hPf g h']
    exact ⟨fun h0 ↦ congrArg WithLp.ofLp h0, fun h0 ↦ congrArg (WithLp.toLp 2) h0⟩
  have hiff_c (g h' : G) :
      WithLp.toLp 2 (torusGClosure (width := w) (height := h)
        (multiplicityRegularMatrix G r) (fun t r' d' l ↦ a ![t, r', d', l]) g h') ∈ Gc ↔
        Commute g h' := by
    change Matrix.toEuclideanLin Hc (WithLp.toLp 2 _) = 0 ↔ Commute g h'
    rw [← haInj.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular
      hSemi Pc hPc g h']
    exact ⟨fun h0 ↦ congrArg WithLp.ofLp h0, fun h0 ↦ congrArg (WithLp.toLp 2) h0⟩
  have hmap : Submodule.map Uren.toLinearMap Gf =
      Submodule.map (physicalStateProductRight Ω) Gc := by
    rw [show Gf = _ from hGf, show Gc = _ from hGc, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ ?_)
      (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ ?_)
    · change Uren _ ∈ _; rw [(hcl p.val.1 p.val.2).2.2.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    · change physicalStateProductRight Ω _ ∈ _
      rw [show physicalStateProductRight Ω _ = (R : ℂ)⁻¹ • Uren _ from by
        change physicalStateProduct _ Ω = _; rw [(hcl p.val.1 p.val.2).2.2.1, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  obtain ⟨hpsd, hconj_ker, hproj, Φ, hΦ_apply⟩ := unitary_conjugate_kernel_and_projector
    Uren M (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _) Hf hHf_psd Hc Ω hω hmap
  refine ⟨c, hc, ι, Uloc, hω, hmap, hpsd, hconj_ker, hproj, hdimf.trans hdimc.symm, hdimf,
    fun g h' ↦ ⟨hiff_f g h', hiff_c g h'⟩, Φ, hΦ_apply, fun g h' _ hf _ ↦ ?_⟩
  let ψfg := WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
    (multiplicityRegularMatrix G r) (fun t r' d' l ↦ a ![t, r', d', l]) g h')
  exact (physicalStateProductRightIsometry (ι := TorusVertex w h → Fin d) Ω hω).injective
    ((hΦ_apply ⟨(‖ψfg‖ : ℂ)⁻¹ • ψfg, Gf.smul_mem _ hf⟩).symm.trans (hcl g h').2.2.2.2.1)

omit [DecidableEq G] in
/-- Canonical labelled plaquette projector specialization for `L_G^{⊕ r}` (`w, h ≥ 2`, `r ≥ 1`).
Source: SCP10, Theorems 5.7 and 5.9, Observation 6.6. -/
theorem exists_multRegTwoByTwoAmbientUnitary_plaquetteProjectorGroundSpace {d : ℕ}
    (a : (Fin 4 → G × Fin r) → Fin d → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    let aC : G × Fin r → G × Fin r → G × Fin r → G × Fin r → Fin d → ℂ :=
      fun t r' d' l ↦ a ![t, r', d', l]
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := w * 2) (height := h * 2) aC)).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion
      (torusLabelledPlaquetteProjector (width := w) (height := h) aC)).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → Fin d),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
        let Uren := openNetRenormUnitary tile Uloc
        let M := twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uloc)
        let Ω := multRegOpenNetEmbeddedAncilla (multRegTorusLegEquiv w h) ι Empty.elim
        ‖Ω‖ = 1 ∧
          Submodule.map Uren.toLinearMap Gf = Submodule.map (physicalStateProductRight Ω) Gc ∧
          M * Gf.starProjectionMatrix * Mᴴ =
            Matrix.kroneckerMap (· * ·) (Gc.starProjectionMatrix)
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) := by
  classical
  obtain ⟨c, hc, ι, Uloc, hω, hmap, _, _, hproj, hdim1, hdim2, _, _⟩ :=
    exists_multRegTwoByTwoAmbientUnitary_parentGroundSpace (w := w) (h := h) a ha
      (torusLabelledPlaquetteProjector (width := w * 2) (height := h * 2)
        (fun t r' d' l ↦ a ![t, r', d', l])) (isTorusLabelledPlaquetteParent_projector _)
      (torusLabelledPlaquetteProjector (width := w) (height := h)
        (fun t r' d' l ↦ a ![t, r', d', l])) (isTorusLabelledPlaquetteParent_projector _)
  exact ⟨c, hc, ι, Uloc, hω, hmap, hproj, hdim1, hdim2⟩

end MultiplicityRegularParentGroundSpace

section MultiplicityRegularOpenAndCylinder
variable {G P : Type*} [Group G] [Fintype G] {r : ℕ} [NeZero r]

/-- Deterministic twisted-cylinder `2 × 2` ambient unitary renormalization for `L_G^{⊕ r}`
(`w, h ≥ 1`, `r ≥ 1`, arbitrary `g ∈ G`). Source: SCP10, Observations 6.5–6.6. -/
theorem multRegCyl_renorm [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P))
    (c : ℝ) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * multRegTwoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * (r : ℝ) ^ 4 * c ^ 3) : ℂ) •
        multRegTwoByTwoEmbeddedSurplusMatrix a ι)
    (g : G) (β : CylBoundary w → (G × Fin r) × (G × Fin r)) :
    openNetRenormUnitary (cylTilingEquiv w h) Uloc
      (multRegOpenNetState (cylLegEquiv (w * 2) (h * 2)) (cylTwist (w * 2) (h * 2) g) a
        (multRegSplitBoundary (cylFineBoundaryEquiv w) β)) =
      (multRegOpenNetScale G r (CylVertex w h) (CylInteriorBond w h) c : ℂ) •
        physicalStateProduct
          (multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a (Prod.fst ∘ β))
          (multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι (multRegBoundarySurplus β)) := by
  have hh := NeZero.pos h
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  refine multRegOpenNet_renorm (cylLegEquiv w h) (cylLegEquiv (w * 2) (h * 2))
    (cylTilingEquiv w h) (cylFineBondEquiv w h) (cylTwist w h g) (cylTwist (w * 2) (h * 2) g)
    a ι c Uloc hU β _ fun η xint ⟨x, y⟩ k j ↦ ?_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
  all_goals
    simp only [twoByTwoSiteLegs, cylTilingEquiv, finProdFinEquiv, openLegConfig, cylLegEquiv,
      cylTwist, hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, doubleCoord_sub0, doubleCoord_sub1, kitaevDoubleCoordinateEquiv_seam,
      true_and, false_and, zero_ne_one, ↓reduceIte]
    try split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, cylFineBondEquiv, cylFineBoundaryEquiv, multRegSplitBoundary,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, HSMul.hSMul, SMul.smul,
        multRegAct, multRegPairAct, one_mul]
      split_ifs <;> try (simp only [Fin.ext_iff, Fin.val_zero, ↓reduceIte]; try omega)
      all_goals
        (try split_ifs) <;> first
          | omega
          | (apply congrArg (fun p : CylVertex w h ↦ xint p _);
              exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).1)
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).2)
              | (apply congrArg (multRegAct g); first
                  | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).1)
                  | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).2))
             simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
             exact ⟨trivial, by omega⟩)

/-- Boundary-to-bulk physical image of the `w × h` twisted-cylinder `L_G^{⊕ r}` PEPS. SCP10. -/
def multRegCylBoundaryImage (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ) (g : G) :
    Submodule ℂ (EuclideanSpace ℂ (CylVertex w h → P)) :=
  Submodule.span ℂ (Set.range (multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a))

private theorem multRegCyl_gram_and_dim [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) (g : G) :
    (∀ β, multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a β ≠ 0) ∧
    (∀ k ∈ Subgroup.centralizer ({g} : Set G), ∀ β : CylBoundary w → G × Fin r,
      multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a (fun b ↦ multRegAct k (β b)) =
        multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a β) ∧
    Module.finrank ℂ (multRegCylBoundaryImage w h a g) *
        Nat.card (Subgroup.centralizer ({g} : Set G)) = (Fintype.card G * r) ^ (2 * w) := by
  classical
  have hh := NeZero.pos h; have : Nonempty (CylBoundary w) := ⟨Sum.inl 0⟩
  let H := Subgroup.centralizer ({g} : Set G)
  obtain ⟨hne, hinv, hdim⟩ := multRegOpenNet_subgroup_gram_dim (cylLegEquiv w h)
    (cylTwist w h g) a ha H ((0 : ZMod w), ⟨0, hh⟩) fun q ↦ ⟨fun hq ↦ by
      have hy0 (y : ℕ) (hy : y < h) : q (0, ⟨y, hy⟩) = q (0, ⟨0, hh⟩) := by
        induction y with
        | zero => rfl
        | succ n ih =>
          have hs : q (0, ⟨n, by omega⟩) = q (0, ⟨n + 1, hy⟩) := by
            simpa only [cylTwist, cylLegEquiv, Fin.isValue, Fin.mk_zero', Fin.val_pos_iff,
              Equiv.coe_fn_mk, one_mul, mul_one] using hq (Sum.inr (0, ⟨n, by omega⟩))
          exact hs.symm.trans (ih (by omega))
      have hxn (n : ℕ) (hn : n < w) (y : Fin h) : q ((n : ZMod w), y) = q (0, y) := by
        induction n with
        | zero => simp
        | succ m ih =>
          have hne0 : (m : ZMod w) + 1 ≠ 0 := by
            rw [show (m : ZMod w) + 1 = ((m + 1 : ℕ) : ZMod w) by push_cast; rfl,
              Ne, ZMod.natCast_eq_zero_iff]
            exact fun hd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos m) hd) (by omega)
          have hs : q ((m : ZMod w), y) = q ((m : ZMod w) + 1, y) := by
            simpa only [cylTwist, hne0, ↓reduceIte, cylLegEquiv, Fin.isValue, Fin.mk_zero',
              Fin.val_pos_iff, Equiv.coe_fn_mk, one_mul,
              mul_one] using hq (Sum.inl ((m : ZMod w), y))
          simpa [Nat.cast_add, Nat.cast_one] using hs.symm.trans (ih (by omega))
      have hconst : q = fun _ ↦ q (0, ⟨0, hh⟩) := funext fun ⟨x, y⟩ ↦ by
        have hx := hxn x.val (ZMod.val_lt x) y
        rw [ZMod.natCast_zmod_val] at hx; exact hx.trans (hy0 y.val y.isLt)
      refine ⟨hconst, Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_⟩
      rcases Set.mem_singleton_iff.mp hm with rfl
      have hseam := hq (Sum.inl ((-1 : ZMod w), ⟨0, hh⟩))
      simp only [cylLegEquiv, cylTwist, neg_add_cancel, ↓reduceIte, Equiv.coe_fn_mk] at hseam
      rw [congrFun hconst ((-1 : ZMod w), ⟨0, hh⟩), congrFun hconst ((0 : ZMod w), ⟨0, hh⟩)]
        at hseam
      exact hseam,
      fun ⟨hq, hmem⟩ e ↦ by
        rw [hq]; rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> dsimp only [cylLegEquiv, cylTwist]
        · split_ifs
          · exact Subgroup.mem_centralizer_iff.mp hmem g (Set.mem_singleton g)
          · simp
        · simp⟩
  have hB : Fintype.card (CylBoundary w) = 2 * w := by
    simp only [Fintype.card_sum, ZMod.card]; omega
  rw [hB, ← Nat.card_eq_fintype_card] at hdim
  exact ⟨hne, hinv, hdim⟩

/-- **Non-abelian twisted-cylinder dimension theorem (`w, h ≥ 1`, `r ≥ 1`, arbitrary `g ∈ G`):**
`dim Im(Ψ^{cyl}(g)) · |Z_G(g)| = (|G| r)^{2w}`. Source: SCP10, Obs. 6.6 & Thm. 6.9. -/
theorem finrank_multRegCylBoundaryImage_mul_centralizer [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) (g : G) :
    Module.finrank ℂ (multRegCylBoundaryImage w h a g) *
        Nat.card (Subgroup.centralizer ({g} : Set G)) = (Fintype.card G * r) ^ (2 * w) :=
  (multRegCyl_gram_and_dim w h a ha g).2.2

/-- Untwisted (`g = 1`) cylinder boundary-image dimension `|G|^{2w - 1} r^{2w}` (`w, h, r ≥ 1`). -/
theorem finrank_multRegCylBoundaryImage_one [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    Module.finrank ℂ (multRegCylBoundaryImage w h a 1) =
      Fintype.card G ^ (2 * w - 1) * r ^ (2 * w) := by
  have hw := NeZero.pos w
  have hdim := finrank_multRegCylBoundaryImage_mul_centralizer w h a ha 1
  have hcent : Nat.card (Subgroup.centralizer ({(1 : G)} : Set G)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective (fun k : Subgroup.centralizer ({(1 : G)} : Set G) ↦
      (k : G)) ⟨fun _ _ h ↦ Subtype.ext h, fun k ↦ ⟨⟨k, Subgroup.mem_centralizer_iff.mpr
        fun m hm ↦ by rcases Set.mem_singleton_iff.mp hm with rfl; simp⟩, rfl⟩⟩)
  rw [hcent, mul_pow, show Fintype.card G ^ (2 * w) * r ^ (2 * w) =
      (Fintype.card G ^ (2 * w - 1) * r ^ (2 * w)) * Fintype.card G by
      rw [mul_right_comm, ← pow_succ]; congr 2; omega] at hdim
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hdim

/-- **Twisted-cylinder `2 × 2` ambient unitary RG for `L_G^{⊕ r}` (`w, h ≥ 1`, `r ≥ 1`):**
the twist-independent local block unitary `Uloc ∈ U(P^4)` induces a unitary depth-1 matrix
`Uamb = ⨂_v Uloc` extracting `(r |G|)`-dimensional interior Bell pairs and an orthonormal
`(r |G|)^{2 w}`-dimensional boundary surplus subspace, mapping every state, coherent sum, and full
twisted boundary image `Im_f(g) ≃ₗᵢ Im_c(g) ⊗ L_anc` for every `g ∈ G` alongside the non-abelian
centralizer law. Source: SCP10, Observations 6.5–6.6, Theorem 6.9. -/
theorem exists_multRegTwoByTwoAmbientUnitary_cylinder [Fintype P] [DecidableEq P]
    {w h : ℕ} [NeZero w] [NeZero h]
    (a : (Fin 4 → G × Fin r) → P → ℂ)
    (ha : IsGIsometric (multRegLegRep G r (Fin 4)) (multRegSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G × Fin r) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Uamb := openNetAmbientMatrix (P := P) (cylTilingEquiv w h)
          (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let Ucyl := openNetRenormUnitary (cylTilingEquiv w h) Uloc
        let Ωcyl := multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι
        let Lanc := Submodule.span ℂ (Set.range Ωcyl)
        let Rcyl := multRegOpenNetScale G r (CylVertex w h) (CylInteriorBond w h) c
        (Uambᴴ * Uamb = 1 ∧ Uamb * Uambᴴ = 1) ∧ Orthonormal ℂ Ωcyl ∧
          Module.finrank ℂ Lanc = (Fintype.card G * r) ^ (2 * w) ∧
          (∀ g : G,
            let Imf := multRegCylBoundaryImage (w * 2) (h * 2) a g
            let Imc := multRegCylBoundaryImage w h a g
            (∀ β : CylBoundary w → (G × Fin r) × (G × Fin r),
              let ψf := multRegOpenNetState (cylLegEquiv (w * 2) (h * 2))
                (cylTwist (w * 2) (h * 2) g) a (multRegSplitBoundary (cylFineBoundaryEquiv w) β)
              let ψc := multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a (Prod.fst ∘ β)
              let δ := multRegBoundarySurplus β
              ψf ≠ 0 ∧ ψc ≠ 0 ∧
                Ucyl ψf = (Rcyl : ℂ) • physicalStateProduct ψc (Ωcyl δ) ∧
                Ucyl.symm (physicalStateProduct ψc (Ωcyl δ)) = (Rcyl : ℂ)⁻¹ • ψf ∧
                Ucyl ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ωcyl δ) ∧
                Ucyl.symm (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ωcyl δ)) =
                  (‖ψf‖ : ℂ)⁻¹ • ψf ∧
                ∀ k : G, multRegBoundarySurplus (fun b ↦ multRegPairAct k (β b)) = δ) ∧
            (∀ z : (CylBoundary w → (G × Fin r) × (G × Fin r)) → ℂ,
              Ucyl (∑ β, z β • multRegOpenNetState (cylLegEquiv (w * 2) (h * 2))
                (cylTwist (w * 2) (h * 2) g) a
                (multRegSplitBoundary (cylFineBoundaryEquiv w) β)) =
              (Rcyl : ℂ) • ∑ β, z β • physicalStateProduct
                (multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g) a (Prod.fst ∘ β))
                (Ωcyl (multRegBoundarySurplus β))) ∧
            Submodule.map Ucyl.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
            (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc, ∀ x : Imf, (Φ x).val = Ucyl x.val) ∧
            Module.finrank ℂ Imc * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              (Fintype.card G * r) ^ (2 * w) ∧
            Module.finrank ℂ Imf * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              (Fintype.card G * r) ^ (4 * w) ∧
            Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc) ∧
          Module.finrank ℂ (multRegCylBoundaryImage (w * 2) (h * 2) a 1) =
            Fintype.card G ^ (4 * w - 1) * r ^ (4 * w) ∧
          Module.finrank ℂ (multRegCylBoundaryImage w h a 1) =
            Fintype.card G ^ (2 * w - 1) * r ^ (2 * w) := by
  classical
  dsimp only
  let ι := multRegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localMultRegTwoByTwoAmbientUnitary a ha ι
  have hUamb := openNetAmbientMatrix_mem_unitaryGroup (P := P) (cylTilingEquiv w h) Uloc
  have hOC : Orthonormal ℂ (multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι) :=
    orthonormal_iff_ite.mpr (multRegOpenNetEmbeddedAncilla_inner _ ι)
  have hRpos := multRegOpenNetScale_pos (G := G) (r := r)
    (V := CylVertex w h) (E := CylInteriorBond w h) hc
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUamb,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUamb⟩,
    hOC,
    by rw [finrank_span_eq_card hOC.linearIndependent, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]; congr 1; simp only [Fintype.card_sum, ZMod.card]; omega,
    fun g ↦ ?_,
    by simpa only [show 2 * (w * 2) = 4 * w by omega] using
      finrank_multRegCylBoundaryImage_one (w * 2) (h * 2) a ha,
    finrank_multRegCylBoundaryImage_one w h a ha⟩
  obtain ⟨hne_c, _, hdim_c⟩ := multRegCyl_gram_and_dim w h a ha g
  obtain ⟨hne_f, _, hdim_f⟩ := multRegCyl_gram_and_dim (w * 2) (h * 2) a ha g
  have hstep (β) := multRegCyl_renorm (w := w) (h := h) a ι c Uloc hU g β
  have hrange : Set.range (fun β ↦ multRegOpenNetState (cylLegEquiv (w * 2) (h * 2))
        (cylTwist (w * 2) (h * 2) g) a (multRegSplitBoundary (cylFineBoundaryEquiv w) β)) =
      Set.range (multRegOpenNetState (cylLegEquiv (w * 2) (h * 2))
        (cylTwist (w * 2) (h * 2) g) a) := by
    ext ψ; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨βf, hβf⟩ ↦ ⟨fun e ↦
      (βf (cylFineBoundaryEquiv w (e, 0)), βf (cylFineBoundaryEquiv w (e, 1))), ?_⟩⟩
    rw [← hβf]; dsimp only; congr 1; funext b
    obtain ⟨⟨e, k⟩, rfl⟩ := (cylFineBoundaryEquiv w).surjective b
    fin_cases k <;> simp [multRegSplitBoundary]
  have hmap : Submodule.map (openNetRenormUnitary (cylTilingEquiv w h) Uloc).toLinearMap
        (multRegCylBoundaryImage (w * 2) (h * 2) a g) =
      physicalSubspaceProduct (multRegCylBoundaryImage w h a g)
        (Submodule.span ℂ (Set.range (multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) ι))) := by
    rw [multRegCylBoundaryImage, ← hrange]
    exact multRegOpenNet_subspace_map _ _ _ _ hRpos hstep
  refine ⟨fun β ↦ ?_, fun z ↦ ?_, hmap,
    ⟨submoduleIsometryEquiv (openNetRenormUnitary (cylTilingEquiv w h) Uloc) _ _ hmap,
      fun _ ↦ rfl⟩,
    hdim_c, by simpa only [Nat.card_eq_fintype_card,
      show 2 * (w * 2) = 4 * w by omega] using hdim_f,
    by rw [(submoduleIsometryEquiv (openNetRenormUnitary (cylTilingEquiv w h) Uloc)
        _ _ hmap).toLinearEquiv.finrank_eq, finrank_physicalSubspaceProduct]⟩
  · have hfwd := hstep β
    have hnorm := LinearIsometry.normalized_physicalStateProduct
      (openNetRenormUnitary (cylTilingEquiv w h) Uloc).toLinearIsometry _ _ _ hRpos
      (hOC.1 _) hfwd
    refine ⟨hne_f _, hne_c _, hfwd,
      (openNetRenormUnitary (cylTilingEquiv w h) Uloc).injective ?_, hnorm,
      (openNetRenormUnitary (cylTilingEquiv w h) Uloc).injective ?_,
      fun k ↦ funext fun e ↦ Prod.ext (by simp [multRegBoundarySurplus, multRegPairAct,
        multRegAct, mul_inv_rev, mul_assoc]) rfl⟩
    · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
    · rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, hstep β, smul_comm]

end MultiplicityRegularOpenAndCylinder
end TNLean.PEPS
