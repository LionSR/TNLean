/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Flux.TorusTranslatedFluxMove
import TNLean.PEPS.Injectivity.Flux.TorusVerticalFluxMove
import TNLean.PEPS.Injectivity.Flux.RegularGaugedCyclePhysicalPermutation

/-!
# All four elementary original-spin route operations

A fixed family of original-spin operations moves neighboring plaquette fluxes
horizontally or vertically while both internal assignments are reconstructed
from the same vertex gauge. Its adjoint reverses the movement. All exterior and
crossing operators remain literally unchanged, so the same boundary transport
applies on both sides.

Source: SCP10, arXiv:1001.3807, accessible coordinates, lines 1765–1920, and
Theorem 6.16, lines 2271–2305.

**Scope restriction (finite torus and regular action):** The actual horizontal
and vertical six-site blocks require both periods at least four. Both periodic
seams are included. This common-background operation does not compare distinct
crossing presentations or establish the prescribed four-endpoint braid. See
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

open ManyBody (Edge)

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (3 < width)] [Fact (3 < height)]
local instance routeStepWidthTwo : Fact (2 < width) :=
  ⟨by have := Fact.out (p := 3 < width); omega⟩
local instance routeStepWidthOne : Fact (1 < width) :=
  ⟨by have := Fact.out (p := 3 < width); omega⟩
local instance routeStepHeightTwo : Fact (2 < height) :=
  ⟨by have := Fact.out (p := 3 < height); omega⟩
local instance routeStepHeightOne : Fact (1 < height) :=
  ⟨by have := Fact.out (p := 3 < height); omega⟩
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height
variable {G : Type*} [Group G]

/-- Select the actual horizontal or vertical six-site movement tile.
Source: SCP10, Theorem 6.16, lines 2271–2305. -/
def torusRouteStepRegion (horizontal : Bool) (p : X) : Finset X :=
  if horizontal then translatedTwoPlaquetteRegion p else verticalTwoPlaquetteRegion p

private abbrev R (horizontal : Bool) (p : X) := torusRouteStepRegion horizontal p
private abbrev RV (horizontal : Bool) (p : X) := {x : X // x ∈ R horizontal p}

private def gaugedRegionAssignment (S : Finset X) (base : Edge Γₜ → G)
    (k : {x : X // x ∈ S} → G) (e : Edge Γₜ) : G :=
  if h : e.val.1 ∈ S ∧ e.val.2 ∈ S then
    k ⟨e.val.2, h.right⟩ * base e * (k ⟨e.val.1, h.left⟩)⁻¹
  else 1

/-- The native internal assignment reconstructed by a common vertex gauge.
Source: SCP10, accessible coordinates and Theorem 6.16,
lines 1765–1920 and 2271–2305. -/
def torusRouteStepAssignment (horizontal : Bool) (p : X)
    (k : RV horizontal p → G) (extend : Bool) (g : G) (e : Edge Γₜ) : G :=
  gaugedRegionAssignment (R horizontal p)
    (if horizontal then torusTranslatedFluxAssignment p extend g
      else torusVerticalFluxAssignment p extend g) k e

private theorem gaugedRegionAssignment_one_of_treeCycle
    (S : Finset X) (T : SimpleGraph {x : X // x ∈ S}) [DecidableRel T.Adj]
    (u : Edge Γₜ → G) (ω : RegionCycleEdge (Γ := Γₜ) S T → G)
    (hu : u = regularTreeCycleAssignment S T ω) :
    gaugedRegionAssignment S u (fun _ => 1) = u := by
  classical
  funext e
  simp only [gaugedRegionAssignment, one_mul, inv_one, mul_one]
  split_ifs with h
  · rfl
  · have hc := congrFun hu e
    rw [hc]
    simp only [regularTreeCycleAssignment]
    by_cases ht : e.val.1 ∈ S
    · have hh : e.val.2 ∉ S := fun hh => h ⟨ht, hh⟩
      simp only [dite_eq_left ht, dite_eq_right hh]
    · simp only [dite_eq_right ht]

/-- Identity reconstruction recovers the literal horizontal or vertical insertion,
including its seam inversion. Source: SCP10, Theorem 6.16, lines 2271–2305. -/
theorem torusRouteStepAssignment_one (horizontal : Bool) (p : X) (extend : Bool) (g : G) :
    torusRouteStepAssignment horizontal p (fun _ => 1) extend g =
      if horizontal then torusTranslatedFluxAssignment p extend g
      else torusVerticalFluxAssignment p extend g := by
  cases horizontal
  · exact gaugedRegionAssignment_one_of_treeCycle (verticalTwoPlaquetteRegion p)
      (verticalTwoPlaquetteTree p) (torusVerticalFluxAssignment p extend g) _
      (torusVerticalFluxAssignment_eq_treeCycleAssignment p extend g)
  · exact gaugedRegionAssignment_one_of_treeCycle (translatedTwoPlaquetteRegion p)
      (translatedTwoPlaquetteTree p) (torusTranslatedFluxAssignment p extend g) _
      (torusTranslatedFluxAssignment_eq_treeCycleAssignment p extend g)

variable [Fintype G] [DecidableEq G] {d : ℕ}

private theorem exists_unitary_torusGaugedTwoChordMove
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (S : Finset X) (T : SimpleGraph {x : X // x ∈ S}) [DecidableRel T.Adj]
    (hTle : T ≤ (Γₜ).induce (S : Set X)) (hTtree : T.IsTree) (root : {x : X // x ∈ S})
    (e₀ e₁ : RegionCycleEdge (Γ := Γₜ) S T) (hne : e₀ ≠ e₁)
    (base : Bool → G → Edge Γₜ → G) (elem : G → G)
    (hbase : ∀ b g, base b g = regularTreeCycleAssignment S T
      (fun e => if e = e₀ ∨ (b = true ∧ e = e₁) then elem g else 1)) :
    ∃ W : Matrix ({x : X // x ∈ S} → Fin d) ({x : X // x ∈ S} → Fin d) ℂ,
      W ∈ Matrix.unitaryGroup ({x : X // x ∈ S} → Fin d) ℂ ∧
      ManyBody.place («X» := fun _ ↦ Fin _) S W ∈ Matrix.unitaryGroup (X → Fin d) ℂ ∧
      (∀ (k : {x : X // x ∈ S} → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G)
        (θ : {e : Edge Γₜ // ManyBody.IsRegionBoundaryEdge S e} → G),
        (if reverse then W.conjTranspose else W) *ᵥ
          openRegionWeight (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension S
              (gaugedRegionAssignment S (base reverse g) k) u))) S
            (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension S
            (gaugedRegionAssignment S (base (!reverse) g) k) u))) S
          (fun f => Fintype.equivFin G (θ f))) ∧
      ∀ (k : {x : X // x ∈ S} → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G),
        (if reverse then (ManyBody.place («X» := fun _ ↦ Fin _) S W).conjTranspose
          else ManyBody.place («X» := fun _ ↦ Fin _) S W) *ᵥ
          stateCoeff (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension S
              (gaugedRegionAssignment S (base reverse g) k) u))) =
        stateCoeff (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension S
            (gaugedRegionAssignment S (base (!reverse) g) k) u))) := by
  classical
  let ω := fun (b : Bool) (g : G) (e : RegionCycleEdge (Γ := Γₜ) S T) =>
    if e = e₀ ∨ (b = true ∧ e = e₁) then elem g else 1
  have hm (g : G) : regularTwoCycleMove e₀ e₁ hne (ω false g) = ω true g := by
    simpa [ω] using regularTwoCycleMove_single e₀ e₁ hne (elem g)
  have hc (b : Bool) (g : G) : regularTreeCycleAssignment S T (ω b g) = base b g :=
    (hbase b g).symm
  have hg (k : {x : X // x ∈ S} → G) (b : Bool) (g : G) :
      regularGaugedTreeCycleAssignment S T k (ω b g) =
        gaugedRegionAssignment S (base b g) k := by
    funext e
    simp only [regularGaugedTreeCycleAssignment, gaugedRegionAssignment, hc]
  obtain ⟨W, hW, hglobal, hlocal, hact⟩ :=
    exists_unitary_regularGaugedCyclePhysicalPermutation S T
      (torusIncidentSite (width := width) (height := height) a)
      (fun x => ha.isGIsometric_torusIncidentSite x)
      hTle hTtree root (regularTwoCycleMove e₀ e₁ hne)
      (regularTwoCycleMove_conjugation e₀ e₁ hne)
  refine ⟨W, hW, hglobal, ?_, ?_⟩
  · intro k reverse g u θ
    have h := hlocal k (ω false g) u θ
    rw [hm, hg, hg] at h
    cases reverse
    · exact h
    · exact Matrix.conjTranspose_mulVec_eq_of_mulVec_eq hW h
  · intro k reverse g u
    have h := hact k (ω false g) u
    rw [hm, hg, hg] at h
    cases reverse
    · exact h
    · exact Matrix.conjTranspose_mulVec_eq_of_mulVec_eq hglobal h

private theorem exists_unitary_torusRouteStep
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (horizontal : Bool) (p : X) :
    ∃ W : Matrix (RV horizontal p → Fin d) (RV horizontal p → Fin d) ℂ,
      W ∈ Matrix.unitaryGroup (RV horizontal p → Fin d) ℂ ∧
      ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) W ∈
          Matrix.unitaryGroup (X → Fin d) ℂ ∧
      (∀ (k : RV horizontal p → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G)
        (θ : {e : Edge Γₜ // ManyBody.IsRegionBoundaryEdge (R horizontal p) e} → G),
        (if reverse then W.conjTranspose else W) *ᵥ
          openRegionWeight (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension (R horizontal p)
              (torusRouteStepAssignment horizontal p k reverse g) u))) (R horizontal p)
            (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension (R horizontal p)
            (torusRouteStepAssignment horizontal p k (!reverse) g) u))) (R horizontal p)
          (fun f => Fintype.equivFin G (θ f))) ∧
      ∀ (k : RV horizontal p → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G),
        (if reverse then
            (ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) W).conjTranspose
          else ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) W) *ᵥ
          stateCoeff (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension (R horizontal p)
              (torusRouteStepAssignment horizontal p k reverse g) u))) =
        stateCoeff (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension (R horizontal p)
            (torusRouteStepAssignment horizontal p k (!reverse) g) u))) := by
  cases horizontal
  · exact exists_unitary_torusGaugedTwoChordMove ha
      (verticalTwoPlaquetteRegion p) (verticalTwoPlaquetteTree p)
      (verticalTwoPlaquetteTree_le p) (verticalTwoPlaquetteTree_isTree p)
      (verticalTwoPlaquetteIso p 0)
      (verticalTwoPlaquetteCycleBond p 0) (verticalTwoPlaquetteCycleBond p 1)
      ((verticalTwoPlaquetteCycleBond_injective p).ne (by decide))
      (torusVerticalFluxAssignment p)
      (fun g => if p.1.val < (p.1 + 1).val then g else g⁻¹)
      (fun b g => torusVerticalFluxAssignment_eq_treeCycleAssignment p b g)
  · exact exists_unitary_torusGaugedTwoChordMove ha
      (translatedTwoPlaquetteRegion p) (translatedTwoPlaquetteTree p)
      (translatedTwoPlaquetteTree_le p) (translatedTwoPlaquetteTree_isTree p)
      (translatedTwoPlaquetteIso p 0)
      (translatedTwoPlaquetteCycleBond p 0) (translatedTwoPlaquetteCycleBond p 1)
      ((translatedTwoPlaquetteCycleBond_injective p).ne (by decide))
      (torusTranslatedFluxAssignment p)
      (fun g => if p.2.val < (p.2 + 1).val then g else g⁻¹)
      (fun b g => torusTranslatedFluxAssignment_eq_treeCycleAssignment p b g)

/-- One family of original-spin unitaries implements all four directed elementary
steps before every common vertex gauge, insertion, boundary and literal exterior
assignment. Source: SCP10, Theorem 6.16, lines 2271–2305. -/
theorem IsGIsometric.exists_unitary_torusRouteSteps
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) :
    ∃ W : (horizontal : Bool) → (p : X) →
        Matrix (RV horizontal p → Fin d)
          (RV horizontal p → Fin d) ℂ,
      ∀ (horizontal : Bool) (p : X),
        W horizontal p ∈
        Matrix.unitaryGroup (RV horizontal p → Fin d) ℂ ∧
      ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) (W horizontal p) ∈
          Matrix.unitaryGroup (X → Fin d) ℂ ∧
      (∀ (k : RV horizontal p → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G)
        (θ : {e : Edge Γₜ // ManyBody.IsRegionBoundaryEdge (R horizontal p) e} → G),
        (if reverse then (W horizontal p).conjTranspose else W horizontal p) *ᵥ
          openRegionWeight (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension (R horizontal p)
              (torusRouteStepAssignment horizontal p k reverse g) u))) (R horizontal p)
            (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension (R horizontal p)
            (torusRouteStepAssignment horizontal p k (!reverse) g) u))) (R horizontal p)
          (fun f => Fintype.equivFin G (θ f))) ∧
      ∀ (k : RV horizontal p → G) (reverse : Bool) (g : G) (u : Edge Γₜ → G),
        (if reverse then
            (ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) (W horizontal p)).conjTranspose
          else ManyBody.place («X» := fun _ ↦ Fin _) (R horizontal p) (W horizontal p)) *ᵥ
          stateCoeff (groupBondTensor (regularTwistedSite
            (torusIncidentSite (width := width) (height := height) a)
            (regularRegionBondExtension (R horizontal p)
              (torusRouteStepAssignment horizontal p k reverse g) u))) =
        stateCoeff (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (regularRegionBondExtension (R horizontal p)
            (torusRouteStepAssignment horizontal p k (!reverse) g) u))) := by
  classical
  choose W hW hglobal hlocal hact using
    exists_unitary_torusRouteStep (width := width) (height := height) ha
  exact ⟨W, fun horizontal p =>
    ⟨hW horizontal p, hglobal horizontal p, hlocal horizontal p, hact horizontal p⟩⟩

end TNLean.PEPS
