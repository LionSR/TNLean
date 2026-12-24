/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Edge
public import Mathlib.Basic.Complex.BigOperators
public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import QICLean.ManyBody.Sites.Config

/-!
# Counting regular-bond assignments with a fixed boundary

Once a common group translation has been fixed, every internal bond of a region
can be assigned independently. The number of assignments is therefore a power
of the group order. These finite counting identities are used in the region
contraction of Schuch, Cirac, and Pérez-García, arXiv:1001.3807, proof of
Theorem 6.9, local source lines 1935–1957 and 2043–2072.

It also contains the following results.

* `TNLean.PEPS.sum_boundaryRestriction_filtered_translations_eq_card`,
  `TNLean.PEPS.sum_regionBoundary_filtered_translations_eq_card`: regular-bond counting with a
  restricted translation.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS

section RegularRegionCounting

section Restriction

variable {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq ι] [DecidableEq G]

open Classical in
/-- Fixing a subfamily of finite labels leaves one independent label at every
remaining index. -/
theorem sum_boundaryRestriction_eq_card (p : ι → Prop) [DecidablePred p]
    (μ : {i // p i} → G) :
    (∑ η : ι → G, if (fun i : {i // p i} => η i.val) = μ then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card {i // ¬ p i} := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => G)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hrestrict (x : ({i // p i} → G) × ({i // ¬ p i} → G)) :
      (fun i : {i // p i} => e.symm x i.val) = x.1 := by
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hrestrict]
  simp

variable [Group G]

open Classical in
/-- Given one simultaneous translation, a pair of compatible label assignments
is determined by the second assignment. Both prescribed boundaries agree exactly
when they are related by that translation. -/
theorem sum_translated_boundaryRestriction_eq_card (p : ι → Prop) [DecidablePred p]
    (μ ν : {i // p i} → G) (g : G) :
    (∑ η : ι → G, ∑ θ : ι → G,
      if (fun i : {i // p i} => η i.val) = μ ∧
          (fun i : {i // p i} => θ i.val) = ν ∧ η = (fun i => g * θ i)
      then (1 : ℂ) else 0) =
      if μ = (fun i => g * ν i)
      then (Fintype.card G : ℂ) ^ Fintype.card {i // ¬ p i} else 0 := by
  classical
  rw [Finset.sum_comm]
  have hinner (θ : ι → G) :
      (∑ η : ι → G,
        if (fun i : {i // p i} => η i.val) = μ ∧
            (fun i : {i // p i} => θ i.val) = ν ∧ η = (fun i => g * θ i)
        then (1 : ℂ) else 0) =
        if (fun i : {i // p i} => θ i.val) = ν ∧ μ = (fun i => g * ν i)
        then 1 else 0 := by
    rw [Finset.sum_eq_single (fun i => g * θ i)]
    · by_cases hθ : (fun i : {i // p i} => θ i.val) = ν
      · simp only [hθ, and_true]
        have heq : (fun i : {i // p i} => g * θ i.val) = (fun i => g * ν i) :=
          congrArg (fun x : ({i // p i} → G) => fun i => g * x i) hθ
        simp only [heq, eq_comm, ite_and, ite_true]
      · simp [hθ]
    · intro η _ hη
      simp [hη]
    · simp
  simp only [hinner]
  by_cases hμ : μ = (fun i => g * ν i)
  · simp only [hμ, and_true, ite_true]
    exact sum_boundaryRestriction_eq_card p ν
  · simp [hμ]

open Classical in
/-- Summing over the common translation counts each free internal assignment
once for every translation relating the two fixed boundaries. -/
theorem sum_boundaryRestriction_translations_eq_card (p : ι → Prop) [DecidablePred p]
    (μ ν : {i // p i} → G) :
    (∑ η : ι → G, ∑ θ : ι → G, ∑ g : G,
      if (fun i : {i // p i} => η i.val) = μ ∧
          (fun i : {i // p i} => θ i.val) = ν ∧ η = (fun i => g * θ i)
      then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card {i // ¬ p i} *
        ∑ g : G, if μ = (fun i => g * ν i) then 1 else 0 := by
  classical
  calc
    _ = ∑ η : ι → G, ∑ g : G, ∑ θ : ι → G,
        if (fun i : {i // p i} => η i.val) = μ ∧
            (fun i : {i // p i} => θ i.val) = ν ∧ η = (fun i => g * θ i)
        then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro η _
      rw [Finset.sum_comm]
    _ = ∑ g : G, ∑ η : ι → G, ∑ θ : ι → G,
        if (fun i : {i // p i} => η i.val) = μ ∧
            (fun i : {i // p i} => θ i.val) = ν ∧ η = (fun i => g * θ i)
        then (1 : ℂ) else 0 := Finset.sum_comm
    _ = _ := by
      simp only [sum_translated_boundaryRestriction_eq_card]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> simp

end Restriction

section Region

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- Incident edges that do not cross the boundary are exactly the internal
edges, with both endpoints in the region. -/
def regionInternalEdgeEquiv (R : Finset V) :
    {e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} //
      ¬ ManyBody.IsRegionBoundaryEdge R e.val} ≃
      {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} where
  toFun e := ⟨e.val.val, by
    have hi := e.val.property
    have hb := e.property
    simp only [ManyBody.IsRegionIncidentEdge, ManyBody.IsRegionBoundaryEdge] at hi hb
    tauto⟩
  invFun e := ⟨⟨e.val, Or.inl e.property.1⟩, by
    simp [ManyBody.IsRegionBoundaryEdge, e.property.1, e.property.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of free incident-edge labels is the number of internal bonds. -/
theorem card_regionIncident_not_boundary (R : Finset V) :
    Fintype.card
      {e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} //
        ¬ ManyBody.IsRegionBoundaryEdge R e.val} =
      Fintype.card {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} :=
  Fintype.card_congr (regionInternalEdgeEquiv R)

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Two boundary functions agree exactly when their pullbacks to the boundary
subtype of incident edges agree. Source: SCP10, finite-region contraction,
lines 1935–1957. -/
theorem regionBoundaryLabel_eq_iff (R : Finset V) {H : Type*}
    (μ ν : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → H) :
    ((fun e : {e : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} //
        ManyBody.IsRegionBoundaryEdge R e.val} => μ ⟨e.val.val, e.property⟩) =
      (fun e => ν ⟨e.val.val, e.property⟩)) ↔ μ = ν := by
  constructor
  · intro h
    funext e
    exact congrFun h ⟨⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩, e.property⟩
  · intro h
    funext e
    exact congrFun h ⟨e.val.val, e.property⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

open Classical in
/-- Source: SCP10, finite-region contraction, lines 1935–1957. For a common
translation, the two fixed crossing configurations leave precisely one free
group label per internal bond. -/
theorem sum_regionBoundary_translations_eq_card (R : Finset V)
    (μ ν : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    (∑ η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G,
      ∑ θ : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G, ∑ g : G,
      if (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = μ ∧
        (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          θ ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = ν ∧
        η = (fun e => g * θ e)
      then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} *
        ∑ g : G, if μ = (fun e => g * ν e) then 1 else 0 := by
  classical
  let p : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → Prop :=
    fun e => ManyBody.IsRegionBoundaryEdge R e.val
  have hrestrict (η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G)
      (β : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
      ((fun e : {e // p e} => η e.val) = (fun e => β ⟨e.val.val, e.property⟩)) ↔
        (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = β := by
    exact regionBoundaryLabel_eq_iff R
      (fun e => η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) β
  have htranslation (g : G) :
      ((fun e : {e // p e} => μ ⟨e.val.val, e.property⟩) =
        (fun e => g * ν ⟨e.val.val, e.property⟩)) ↔ μ = (fun e => g * ν e) := by
    exact regionBoundaryLabel_eq_iff R μ (fun e => g * ν e)
  have h := sum_boundaryRestriction_translations_eq_card p
    (fun e => μ ⟨e.val.val, e.property⟩) (fun e => ν ⟨e.val.val, e.property⟩)
  simp only [hrestrict, htranslation] at h
  rw [card_regionIncident_not_boundary] at h
  exact h

end Region

end RegularRegionCounting

section RegularTwistedRegionCounting

/-!
## Regular-bond counting with a restricted translation

The internal labels remain independent when the common translation is restricted
to the intertwiners of two bond-operator assignments. Their contribution is one
factor of the group order per internal edge. Only the boundary translation sum
is restricted.

These are finite counting identities used in the actual twisted-region
contraction for Schuch, Cirac, and Pérez-García, arXiv:1001.3807, proof of
Theorem 6.9, `Papers/1001.3807/paper_v3.tex`, lines 1935–1990 and 2043–2072.

### References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]
variable [Group G] [Fintype G] [DecidableEq G]

open Classical in
/-- Restricting the common translation leaves the same independent internal labels.
Source: SCP10, proof of Theorem 6.9, lines 1935–1990. -/
theorem sum_boundaryRestriction_filtered_translations_eq_card
    (p : ι → Prop) [DecidablePred p] (μ ν : {i // p i} → G)
    (t : G → Prop) [DecidablePred t] :
    (∑ η : ι → G, ∑ θ : ι → G, ∑ g : G,
      if (fun i : {i // p i} => η i.val) = μ ∧
        (fun i : {i // p i} => θ i.val) = ν ∧
        η = (fun i => g * θ i) ∧ t g then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card {i // ¬ p i} *
        ∑ g : G, if μ = (fun i => g * ν i) ∧ t g then 1 else 0 := by
  classical
  have hcount (g : G) :
      (∑ θ : ι → G, ∑ η : ι → G,
        if (fun i : {i // p i} => η i.val) = μ ∧
          (fun i : {i // p i} => θ i.val) = ν ∧
          η = (fun i => g * θ i) ∧ t g then (1 : ℂ) else 0) =
        if μ = (fun i => g * ν i) ∧ t g
          then (Fintype.card G : ℂ) ^ Fintype.card {i // ¬ p i} else 0 := by
    rw [Finset.sum_comm]
    by_cases ht : t g
    · simp only [ht, and_true]
      exact sum_translated_boundaryRestriction_eq_card p μ ν g
    · simp [ht]
  rw [Fintype.sum_reverse_three]
  simp only [hcount]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> simp

section Region

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

open Classical in
/-- Source: SCP10, proof of Theorem 6.9, lines 1935–1990. A restricted
translation sum on a region still leaves one free label per internal bond. -/
theorem sum_regionBoundary_filtered_translations_eq_card (R : Finset V)
    (μ ν : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G)
    (t : G → Prop) [DecidablePred t] :
    (∑ η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G,
      ∑ θ : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G, ∑ g : G,
      if (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = μ ∧
        (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          θ ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = ν ∧
        η = (fun e => g * θ e) ∧ t g then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} *
        ∑ g : G, if μ = (fun e => g * ν e) ∧ t g then 1 else 0 := by
  classical
  let p : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → Prop :=
    fun e => ManyBody.IsRegionBoundaryEdge R e.val
  have hrestrict (η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G)
      (β : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
      ((fun e : {e // p e} => η e.val) = (fun e => β ⟨e.val.val, e.property⟩)) ↔
        (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = β := by
    exact regionBoundaryLabel_eq_iff R
      (fun e => η ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) β
  have htranslation (g : G) :
      ((fun e : {e // p e} => μ ⟨e.val.val, e.property⟩) =
        (fun e => g * ν ⟨e.val.val, e.property⟩)) ↔ μ = (fun e => g * ν e) := by
    exact regionBoundaryLabel_eq_iff R μ (fun e => g * ν e)
  have h := sum_boundaryRestriction_filtered_translations_eq_card p
    (fun e => μ ⟨e.val.val, e.property⟩) (fun e => ν ⟨e.val.val, e.property⟩) t
  simp only [hrestrict, htranslation] at h
  rw [card_regionIncident_not_boundary] at h
  exact h

end Region

end RegularTwistedRegionCounting

end TNLean.PEPS
