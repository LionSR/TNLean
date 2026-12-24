/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Regular.RegularMultigraphParentCommutation
import QICLean.ManyBody.Sites.Placement.RegionPlacement
import TNLean.PEPS.ParentHamiltonian.Placement.ProductSiteProjectorCommutation
import QICLean.Analysis.Projection.IsometricProjectorTransport

/-!
# Intersection for regular regions meeting at one vertex on directed multigraphs

On any finite directed multigraph `(tail, head : E → V)`, two regular regional ranges
intersect in the range of their union when they share exactly one vertex and no edge
joins their disjoint parts. All exterior half-edge labels remain arbitrary. Local flatness
potentials are glued by a constant right translation on one region; no commutativity of
the group is used.

This upgrades the regular-coordinate intersection step for SCP10, arXiv:1001.3807,
Theorem 5.4, from simple graphs to arbitrary finite directed multigraphs (allowing
parallel edges and self-loops).
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

section MultigraphRegionIntersection

variable {V E G : Type*} [Group G] (tail head : E → V)

/-- Flatness restricts to every smaller region on a directed multigraph. -/
theorem IsMultigraphGlobalRegionFlat.of_subset {R S : Finset V} (hRS : R ⊆ S)
    {α : Endpoint E → G} (hα : IsMultigraphGlobalRegionFlat tail head S α) :
    IsMultigraphGlobalRegionFlat tail head R α := by
  obtain ⟨k, hk⟩ := hα
  exact ⟨fun v => k ⟨v.val, hRS v.property⟩, fun e ht hh => hk e (hRS ht) (hRS hh)⟩

/-- Without edges between the disjoint parts, each internal edge of a union
already lies in one of the two regions. -/
theorem multigraphInternalEdge_union_of_no_cross [DecidableEq V] {R S : Finset V}
    (hcross : ∀ e : E, ¬ (tail e ∈ R \ S ∧ head e ∈ S \ R) ∧
      ¬ (tail e ∈ S \ R ∧ head e ∈ R \ S))
    {e : E} (ht : tail e ∈ R ∪ S) (hh : head e ∈ R ∪ S) :
    (tail e ∈ R ∧ head e ∈ R) ∨ (tail e ∈ S ∧ head e ∈ S) := by
  by_cases htR : tail e ∈ R <;> by_cases hhR : head e ∈ R
  · exact Or.inl ⟨htR, hhR⟩
  · have hhS : head e ∈ S := (Finset.mem_union.mp hh).resolve_left hhR
    by_cases htS : tail e ∈ S
    · exact Or.inr ⟨htS, hhS⟩
    · exact False.elim ((hcross e).1
        ⟨Finset.mem_sdiff.mpr ⟨htR, htS⟩, Finset.mem_sdiff.mpr ⟨hhS, hhR⟩⟩)
  · have htS : tail e ∈ S := (Finset.mem_union.mp ht).resolve_left htR
    by_cases hhS : head e ∈ S
    · exact Or.inr ⟨htS, hhS⟩
    · exact False.elim ((hcross e).2
        ⟨Finset.mem_sdiff.mpr ⟨htS, htR⟩, Finset.mem_sdiff.mpr ⟨hhR, hhS⟩⟩)
  · exact Or.inr ⟨(Finset.mem_union.mp ht).resolve_left htR,
      (Finset.mem_union.mp hh).resolve_left hhR⟩

/-- Potentials on multigraph regions meeting at one vertex glue after a constant right
translation. In particular, cycles through both regions create no new flatness condition
under the no-cross-edge hypothesis. -/
theorem isMultigraphGlobalRegionFlat_union_iff [DecidableEq V] {R S : Finset V} {b : V}
    (hoverlap : R ∩ S = {b})
    (hcross : ∀ e : E, ¬ (tail e ∈ R \ S ∧ head e ∈ S \ R) ∧
      ¬ (tail e ∈ S \ R ∧ head e ∈ R \ S))
    (α : Endpoint E → G) :
    IsMultigraphGlobalRegionFlat tail head (R ∪ S) α ↔
      IsMultigraphGlobalRegionFlat tail head R α ∧
      IsMultigraphGlobalRegionFlat tail head S α := by
  constructor
  · intro h
    exact ⟨h.of_subset tail head Finset.subset_union_left,
      h.of_subset tail head Finset.subset_union_right⟩
  · rintro ⟨⟨kR, hkR⟩, ⟨kS, hkS⟩⟩
    have hb : b ∈ R ∩ S := by rw [hoverlap]; exact Finset.mem_singleton_self b
    have hbR := (Finset.mem_inter.mp hb).1
    have hbS := (Finset.mem_inter.mp hb).2
    let t : G := (kS ⟨b, hbS⟩)⁻¹ * kR ⟨b, hbR⟩
    let k (v : {v : V // v ∈ R ∪ S}) : G :=
      if h : v.val ∈ R then kR ⟨v.val, h⟩
      else kS ⟨v.val, (Finset.mem_union.mp v.property).resolve_left h⟩ * t
    have hk_left (v : {v : V // v ∈ R ∪ S}) (hv : v.val ∈ R) :
        k v = kR ⟨v.val, hv⟩ := by simp [k, hv]
    have hk_right (v : {v : V // v ∈ R ∪ S}) (hv : v.val ∈ S) :
        k v = kS ⟨v.val, hv⟩ * t := by
      by_cases hvR : v.val ∈ R
      · have hvb : v.val = b := Finset.mem_singleton.mp
          (hoverlap ▸ Finset.mem_inter.mpr ⟨hvR, hv⟩)
        subst hvb
        simp [k, hvR, t]
      · simp [k, hvR]
    refine ⟨k, fun e ht hh => ?_⟩
    rcases multigraphInternalEdge_union_of_no_cross tail head hcross ht hh with he | he
    · rw [hk_left _ he.1, hk_left _ he.2]
      exact hkR e he.1 he.2
    · rw [hk_right _ he.1, hk_right _ he.2]
      simpa only [_root_.mul_inv_rev, mul_assoc] using
        congrArg (fun g => t⁻¹ * g) (hkS e he.1 he.2)

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [DecidableEq V]

/-- For two regions meeting at one vertex with no cross edges, the product of their
commuting virtual constraint projectors equals the union constraint projector:
`Q_R * Q_S = Q_{R ∪ S}`. -/
theorem multigraphRegionConstraint_mul_eq_union {R S : Finset V} {b : V}
    (hoverlap : R ∩ S = {b})
    (hcross : ∀ e : E, ¬ (tail e ∈ R \ S ∧ head e ∈ S \ R) ∧
      ¬ (tail e ∈ S \ R ∧ head e ∈ R \ S)) :
    multigraphRegionConstraint tail head (G := G) R *
        multigraphRegionConstraint tail head (G := G) S =
      multigraphRegionConstraint tail head (G := G) (R ∪ S) := by
  have hQR := multigraphRegionConstraint_isStarProjection tail head (G := G) R
  have hQS := multigraphRegionConstraint_isStarProjection tail head (G := G) S
  have hQRS := multigraphRegionConstraint_isStarProjection tail head (G := G) (R ∪ S)
  have hcomm := multigraphRegionConstraint_commute tail head (G := G) R S
  have hprod : IsStarProjection
      (multigraphRegionConstraint tail head (G := G) R *
        multigraphRegionConstraint tail head (G := G) S) := hQR.mul hQS hcomm
  apply matrix_eq_of_isStarProjection_range_eq hprod hQRS
  ext x
  have hfix (M : Matrix (Endpoint E → G) (Endpoint E → G) ℂ) (hM : IsStarProjection M) :
      x ∈ M.mulVecLin.range ↔ M *ᵥ x = x :=
    ⟨fun ⟨_, hy⟩ => by
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM.isIdempotentElem.eq],
     fun h => ⟨_, h⟩⟩
  rw [hfix _ hprod, hfix _ hQRS,
    mulVec_mul_eq_self_iff_of_commute hQR.isIdempotentElem.eq hQS.isIdempotentElem.eq hcomm,
    multigraphRegionConstraint_mulVec_eq_self_iff,
    multigraphRegionConstraint_mulVec_eq_self_iff,
    multigraphRegionConstraint_mulVec_eq_self_iff]
  constructor
  · rintro ⟨⟨hvR, heR, hfR⟩, ⟨hvS, heS, hfS⟩⟩
    refine ⟨fun v hv => (Finset.mem_union.mp hv).elim (hvR v) (hvS v), ?_, ?_⟩
    · intro e ht hh
      exact (multigraphInternalEdge_union_of_no_cross tail head hcross ht hh).elim
        (fun he => heR e he.1 he.2) (fun he => heS e he.1 he.2)
    · intro α hα
      by_cases hR : IsMultigraphGlobalRegionFlat tail head R α
      · exact hfS α fun hS => hα
          ((isMultigraphGlobalRegionFlat_union_iff tail head hoverlap hcross α).mpr ⟨hR, hS⟩)
      · exact hfR α hR
  · rintro ⟨hv, he, hf⟩
    exact ⟨⟨fun v h => hv v (Finset.mem_union_left S h),
        fun e ht hh => he e (Finset.mem_union_left S ht) (Finset.mem_union_left S hh),
        fun α hα => hf α fun h => hα (h.of_subset tail head Finset.subset_union_left)⟩,
      ⟨fun v h => hv v (Finset.mem_union_right R h),
        fun e ht hh => he e (Finset.mem_union_right R ht) (Finset.mem_union_right R hh),
        fun α hα => hf α fun h => hα (h.of_subset tail head Finset.subset_union_right)⟩⟩

/-- Placed canonical regional range projectors multiply to the union range projector
whenever two multigraph regions meet at one vertex with no cross edges. -/
theorem place_multigraphCanonicalRegionRangeProjector_mul_eq_union
    {V E G : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G] (tail head : E → V) {R S : Finset V} {b : V}
    (hoverlap : R ∩ S = {b})
    (hcross : ∀ e : E, ¬ (tail e ∈ R \ S ∧ head e ∈ S \ R) ∧
      ¬ (tail e ∈ S \ R ∧ head e ∈ R \ S)) :
    ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) R
        (multigraphCanonicalRegionRangeProjector tail head (G := G) R) *
      ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) S
        (multigraphCanonicalRegionRangeProjector tail head (G := G) S) =
      ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) (R ∪ S)
        (multigraphCanonicalRegionRangeProjector tail head (G := G) (R ∪ S)) := by
  rw [place_multigraphCanonicalRegionRangeProjector, place_multigraphCanonicalRegionRangeProjector,
    place_multigraphCanonicalRegionRangeProjector, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    multigraphRegionConstraint_mul_eq_union tail head hoverlap hcross]

/-- The actual lifted canonical regional ranges of two multigraph regions meeting at one
vertex with no cross edges intersect in the lifted range of their union.
Source: SCP10, Theorem 5.4 (regular multigraph intersection step). -/
theorem multigraphCanonicalRegionRange_inf_eq_union
    {V E G : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [DecidableEq G] (tail head : E → V) {R S : Finset V} {b : V}
    (hoverlap : R ∩ S = {b})
    (hcross : ∀ e : E, ¬ (tail e ∈ R \ S ∧ head e ∈ S \ R) ∧
      ¬ (tail e ∈ S \ R ∧ head e ∈ R \ S)) :
    (ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) R
        (multigraphCanonicalRegionRangeProjector tail head (G := G) R)).mulVecLin.range ⊓
      (ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) S
        (multigraphCanonicalRegionRangeProjector tail head (G := G) S)).mulVecLin.range =
      (ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) (R ∪ S)
        (multigraphCanonicalRegionRangeProjector tail head (G := G) (R ∪ S))).mulVecLin.range := by
  let PR := ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) R
    (multigraphCanonicalRegionRangeProjector tail head (G := G) R)
  let PS := ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) S
    (multigraphCanonicalRegionRangeProjector tail head (G := G) S)
  let PRS := ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) (R ∪ S)
    (multigraphCanonicalRegionRangeProjector tail head (G := G) (R ∪ S))
  have hPR : IsStarProjection PR :=
    ManyBody.isStarProjection_place R (coordinateRangeProjector_isStarProjection _)
  have hPS : IsStarProjection PS :=
    ManyBody.isStarProjection_place S (coordinateRangeProjector_isStarProjection _)
  have hPRS : IsStarProjection PRS :=
    ManyBody.isStarProjection_place (R ∪ S) (coordinateRangeProjector_isStarProjection _)
  have hcomm : Commute PR PS := multigraphCanonicalRegionRangeProjector_lifts_commute tail head R S
  have hmul : PR * PS = PRS :=
    place_multigraphCanonicalRegionRangeProjector_mul_eq_union tail head hoverlap hcross
  have hfix (M : Matrix (ManyBody.Config fun v => IncidentEndpoint tail head v → G)
      (ManyBody.Config fun v => IncidentEndpoint tail head v → G) ℂ) (hM : IsStarProjection M) (x) :
      x ∈ M.mulVecLin.range ↔ M *ᵥ x = x :=
    ⟨fun ⟨_, hy⟩ => by
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM.isIdempotentElem.eq],
     fun h => ⟨_, h⟩⟩
  ext x
  change x ∈ PR.mulVecLin.range ∧ x ∈ PS.mulVecLin.range ↔ x ∈ PRS.mulVecLin.range
  rw [hfix PR hPR, hfix PS hPS, hfix PRS hPRS, ← hmul]
  exact (mulVec_mul_eq_self_iff_of_commute
    hPR.isIdempotentElem.eq hPS.isIdempotentElem.eq hcomm x).symm

end MultigraphRegionIntersection

end TNLean.PEPS
