/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.RegionBonds
public import QICLean.Analysis.Real.ComplexSqrt
public import TNLean.PEPS.Graph.Holonomy.RegularRegionTreeGauge
public import TNLean.PEPS.Injectivity.Regular.RegularProjectorTwistedRegion
public import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Actual twisted block coefficients in spanning-tree coordinates

The tree gauge determines the translations in the original canonical contraction.
The residual operators constrain the cycle coordinates by simultaneous conjugation;
operators on crossing bonds transport the boundary labels. The formula below retains
the original half-edge physical coordinates and the original internal-bond sum.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807,
`Papers/1001.3807/paper_v3.tex`, lines 1765–1920 and 1935–1990.
No flatness, boundary invariance, or factorization is assumed.

It also contains the following results.

* `TNLean.PEPS.regularProjectorTwistedRegionMatrix_crossGram_coordinates`,
  `TNLean.PEPS.regularProjectorTwistedRegionMatrix_crossGram_eq_zero_of_cycles_not_conjugate`: mixed
  Gram matrices of actual twisted canonical blocks.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix

namespace TNLean.PEPS

section RootTreeCompatibility

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}
variable {G : Type*} [Group G]

/-- Compatibility on the chosen spanning tree fixes every vertex translation
up to its value at the root. Source: SCP10, the regular blocking construction,
lines 1840–1920. No compatibility condition on cycle or boundary edges is needed. -/
theorem regularRegionCoordinates_rootLabels_of_tree_compatibility [Finite G] (R : Finset V)
    (T : SimpleGraph ({v : V // v ∈ R}))
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G) (q : {v : V // v ∈ R} → G)
    (hα : ∀ e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R},
      T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩ →
        c.2.2.1.val ⟨e.val.val.1, e.property.1⟩ * c.2.1 e =
          q ⟨e.val.val.1, e.property.1⟩ * η ⟨e.val, Or.inl e.property.1⟩ ∧
        c.2.2.1.val ⟨e.val.val.2, e.property.2⟩ * c.2.1 e =
          q ⟨e.val.val.2, e.property.2⟩ * η ⟨e.val, Or.inl e.property.1⟩) :
    ∀ w, q w = c.2.2.1.val w * q o := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let p : RootedGroupLabels (G := G) o :=
    ⟨fun w => q w * (q o)⁻¹, by simp⟩
  have hp : p = c.2.2.1 := by
    apply (rootedTreeGradientEquiv T htree o).injective
    funext e
    let f : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} :=
      ⟨⟨(e.val.1.val, e.val.2.val), e.property.1, hT e.property.2⟩,
        e.val.1.property, e.val.2.property⟩
    have he : T.Adj ⟨f.val.val.1, f.property.1⟩ ⟨f.val.val.2, f.property.2⟩ := e.property.2
    obtain ⟨ht, hh⟩ := hα f he
    change (q e.val.2 * (q o)⁻¹) * (q e.val.1 * (q o)⁻¹)⁻¹ =
      c.2.2.1.val e.val.2 * (c.2.2.1.val e.val.1)⁻¹
    calc
      _ = q e.val.2 * (q e.val.1)⁻¹ := by group
      _ = (q e.val.2 * η ⟨f.val, Or.inl f.property.1⟩) *
          (q e.val.1 * η ⟨f.val, Or.inl f.property.1⟩)⁻¹ := by group
      _ = (c.2.2.1.val e.val.2 * c.2.1 f) *
          (c.2.2.1.val e.val.1 * c.2.1 f)⁻¹ := by rw [← hh, ← ht]
      _ = _ := by group
  intro w
  have hw := congrArg (fun s : RootedGroupLabels (G := G) o => s.val w) hp
  exact (mul_inv_eq_iff_eq_mul).mp hw

end RootTreeCompatibility

section RegularTwistedRegionProjectorCoordinates

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem root_translations (R : Finset V)
    (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (u : Edge Γ → G) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (η : RegionIncidentEdge Γ R → G) (q : RegionVertex R → G)
    (hα : ∀ w (f : IncidentEdge Γ w.val),
      (regularRegionCoordinatesEquiv R T hT htree o).symm c w f =
        q w * regularTwistedLabels u w.val
          (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f) :
    ∀ w, q w = c.2.2.1.val w * q o *
      ((regularRegionTreeGauge R T hT htree o u).val w)⁻¹ := by
  let k := (regularRegionTreeGauge R T hT htree o u).val
  have hr := regularRegionCoordinates_rootLabels_of_tree_compatibility
    R T hT htree o c
    (fun e => if ht : e.val.val.1 ∈ R then (k ⟨e.val.val.1, ht⟩)⁻¹ * η e else η e)
    (fun w => q w * k w) (by
      intro e he
      have ht := hα ⟨e.val.val.1, e.property.1⟩ ⟨e.val, Or.inl rfl⟩
      have hh := hα ⟨e.val.val.2, e.property.2⟩ ⟨e.val, Or.inr rfl⟩
      rw [regularRegionCoordinatesEquiv_symm_internal_tail R T hT htree o c e] at ht
      rw [regularRegionCoordinatesEquiv_symm_internal_head R T hT htree o c e] at hh
      have hne : e.val.val.1 ≠ e.val.val.2 := ne_of_lt e.val.property.1
      simp only [regularTwistedLabels, ite_eq_right hne] at ht
      simp only [regularTwistedLabels, dite_eq_left he, mul_one] at hh
      simp only [dite_eq_left e.property.1]
      have hk : k ⟨e.val.val.2, e.property.2⟩ * (k ⟨e.val.val.1, e.property.1⟩)⁻¹ = u e.val :=
        regularRegionTreeGauge_gradient R T hT htree o u e he
      constructor
      · calc
          _ = q ⟨e.val.val.1, e.property.1⟩ * η ⟨e.val, Or.inl e.property.1⟩ := ht
          _ = _ := by group
      · calc
          _ = q ⟨e.val.val.2, e.property.2⟩ * (u e.val * η ⟨e.val, Or.inl e.property.1⟩) := hh
          _ = _ := by rw [← hk]; group)
  intro w
  have h := hr w
  have hkroot : k o = 1 := regularRegionTreeGauge_root R T hT htree o u
  rw [hkroot, mul_one] at h
  exact eq_mul_inv_iff_mul_eq.mpr h

/-- Actual incident labels reconstructed from the common root translation.
Source: SCP10, lines 1765–1920; weighted extension, lines 2569–2581. -/
def regularRegionTreeReferenceLabels (R : Finset V) (u : Edge Γ → G) (k : RegionVertex R → G)
    (y : RegionBoundaryEdge Γ R → G) (a : RegionInternalEdge Γ R → G) (x : G) :
    RegionIncidentEdge Γ R → G := fun e =>
  if ht : e.val.val.1 ∈ R then
    k ⟨e.val.val.1, ht⟩ * x⁻¹ *
      (if hh : e.val.val.2 ∈ R then a ⟨e.val, ht, hh⟩ else y ⟨e.val, Or.inl ⟨ht, hh⟩⟩)
  else
    (u e.val)⁻¹ * k ⟨e.val.val.2, e.property.resolve_left ht⟩ * x⁻¹ *
      y ⟨e.val, Or.inr ⟨ht, e.property.resolve_left ht⟩⟩

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem reference_internal (R : Finset V) (u : Edge Γ → G) (k : RegionVertex R → G)
    (y : RegionBoundaryEdge Γ R → G) (a : RegionInternalEdge Γ R → G) (x : G)
    (e : RegionInternalEdge Γ R) :
    regularRegionTreeReferenceLabels R u k y a x ⟨e.val, Or.inl e.property.1⟩ =
      k ⟨e.val.val.1, e.property.1⟩ * x⁻¹ * a e := by
  simp only [regularRegionTreeReferenceLabels, dite_eq_left e.property.1, dite_eq_left e.property.2]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem reference_boundary_tail (R : Finset V) (u : Edge Γ → G) (k : RegionVertex R → G)
    (y : RegionBoundaryEdge Γ R → G) (a : RegionInternalEdge Γ R → G) (x : G)
    (e : Edge Γ) (ht : e.val.1 ∈ R) (hh : e.val.2 ∉ R) :
    regularRegionTreeReferenceLabels R u k y a x ⟨e, Or.inl ht⟩ =
      k ⟨e.val.1, ht⟩ * x⁻¹ * y ⟨e, Or.inl ⟨ht, hh⟩⟩ := by
  simp only [regularRegionTreeReferenceLabels, dite_eq_left ht, dite_eq_right hh]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem reference_boundary_head (R : Finset V) (u : Edge Γ → G) (k : RegionVertex R → G)
    (y : RegionBoundaryEdge Γ R → G) (a : RegionInternalEdge Γ R → G) (x : G)
    (e : Edge Γ) (ht : e.val.1 ∉ R) (hh : e.val.2 ∈ R) :
    regularRegionTreeReferenceLabels R u k y a x ⟨e, Or.inr hh⟩ =
      (u e)⁻¹ * k ⟨e.val.2, hh⟩ * x⁻¹ * y ⟨e, Or.inr ⟨ht, hh⟩⟩ := by
  simp only [regularRegionTreeReferenceLabels, dite_eq_right ht]

omit [Fintype G] [DecidableEq G] in
private theorem solve_translation (r x k a η : G)
    (h : r * a = (r * x * k⁻¹) * η) : η = k * x⁻¹ * a := by
  calc
    η = (r * x * k⁻¹)⁻¹ * (r * a) := eq_inv_mul_iff_mul_eq.mpr h.symm
    _ = _ := by group

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem compatible_reference (R : Finset V)
    (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (u : Edge Γ → G) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (η : RegionIncidentEdge Γ R → G) (q : RegionVertex R → G)
    (hα : ∀ w (f : IncidentEdge Γ w.val),
      (regularRegionCoordinatesEquiv R T hT htree o).symm c w f =
        q w * regularTwistedLabels u w.val
          (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f) :
    η = regularRegionTreeReferenceLabels R u (regularRegionTreeGauge R T hT htree o u).val
      c.1 c.2.1 (q o) := by
  let k := (regularRegionTreeGauge R T hT htree o u).val
  have hr := root_translations R T hT htree o u c η q hα
  funext e
  by_cases ht : e.val.val.1 ∈ R
  · have h := hα ⟨e.val.val.1, ht⟩ ⟨e.val, Or.inl rfl⟩
    have hne : e.val.val.1 ≠ e.val.val.2 := ne_of_lt e.val.property.1
    simp only [regularTwistedLabels, ite_eq_right hne] at h
    rw [hr] at h
    by_cases hh : e.val.val.2 ∈ R
    · rw [regularRegionCoordinatesEquiv_symm_internal_tail R T hT htree o c ⟨e.val, ht, hh⟩]
        at h
      rw [reference_internal R u k c.1 c.2.1 (q o) ⟨e.val, ht, hh⟩]
      exact solve_translation _ _ _ _ _ h
    · rw [regularRegionCoordinatesEquiv_symm_boundary_tail R T hT htree o c e.val ht hh] at h
      rw [reference_boundary_tail R u k c.1 c.2.1 (q o) e.val ht hh]
      exact solve_translation _ _ _ _ _ h
  · have hh : e.val.val.2 ∈ R := e.property.resolve_left ht
    have h := hα ⟨e.val.val.2, hh⟩ ⟨e.val, Or.inr rfl⟩
    simp only [regularTwistedLabels, ↓reduceIte] at h
    rw [hr, regularRegionCoordinatesEquiv_symm_boundary_head R T hT htree o c e.val ht hh]
      at h
    rw [reference_boundary_head R u k c.1 c.2.1 (q o) e.val ht hh]
    have hs := solve_translation _ _ _ _ _ h
    calc
      _ = (u e.val)⁻¹ * (u e.val * η e) := by group
      _ = _ := by rw [hs]; dsimp only [k]; group

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem compatible_cycles (R : Finset V)
    (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (u : Edge Γ → G) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (η : RegionIncidentEdge Γ R → G) (q : RegionVertex R → G)
    (hα : ∀ w (f : IncidentEdge Γ w.val),
      (regularRegionCoordinatesEquiv R T hT htree o).symm c w f =
        q w * regularTwistedLabels u w.val
          (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f) :
    c.2.2.2 = fun e => q o * regularRegionTreeCycleResidual R T hT htree o u e * (q o)⁻¹ := by
  have hr := root_translations R T hT htree o u c η q hα
  have hη := compatible_reference R T hT htree o u c η q hα
  funext e
  have h := hα ⟨e.val.val.val.2, e.val.property.2⟩ ⟨e.val.val, Or.inr rfl⟩
  rw [regularRegionCoordinatesEquiv_symm_internal_head R T hT htree o c e.val] at h
  simp only [dite_eq_right e.property, regularTwistedLabels, ↓reduceIte] at h
  rw [hr, hη, reference_internal] at h
  have hright :
      (c.2.2.1.val ⟨e.val.val.val.2, e.val.property.2⟩ * q o *
        ((regularRegionTreeGauge R T hT htree o u).val ⟨e.val.val.val.2, e.val.property.2⟩)⁻¹) *
          (u e.val.val * ((regularRegionTreeGauge R T hT htree o u).val
            ⟨e.val.val.val.1, e.val.property.1⟩ * (q o)⁻¹ * c.2.1 e.val)) =
      c.2.2.1.val ⟨e.val.val.val.2, e.val.property.2⟩ *
        ((q o * regularRegionTreeCycleResidual R T hT htree o u e * (q o)⁻¹) * c.2.1 e.val) := by
    simp only [regularRegionTreeCycleResidual, regularRegionGaugeResidual]
    group
  rw [hright] at h
  exact mul_right_cancel (mul_left_cancel (by simpa only [mul_assoc] using h))

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem reference_boundary_iff (R : Finset V) (u : Edge Γ → G) (k : RegionVertex R → G)
    (y θ : RegionBoundaryEdge Γ R → G) (a : RegionInternalEdge Γ R → G) (x : G) :
    (fun e : RegionBoundaryEdge Γ R => regularRegionTreeReferenceLabels R u k y a x
      ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = θ ↔
        y = x • regularRegionBoundaryTransport R k u θ := by
  constructor
  · intro h
    funext e
    rcases e with ⟨e, he⟩
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have he := congrFun h ⟨e, Or.inl ⟨ht, hh⟩⟩
      rw [reference_boundary_tail R u k y a x e ht hh] at he
      change y ⟨e, Or.inl ⟨ht, hh⟩⟩ = x * regularRegionBoundaryTransport R k u θ _
      rw [regularRegionBoundaryTransport_tail R k u θ e ht hh]
      calc
        _ = x * (k ⟨e.val.1, ht⟩)⁻¹ *
            (k ⟨e.val.1, ht⟩ * x⁻¹ * y ⟨e, Or.inl ⟨ht, hh⟩⟩) := by group
        _ = _ := by rw [he]; group
    · have he := congrFun h ⟨e, Or.inr ⟨ht, hh⟩⟩
      rw [reference_boundary_head R u k y a x e ht hh] at he
      change y ⟨e, Or.inr ⟨ht, hh⟩⟩ = x * regularRegionBoundaryTransport R k u θ _
      rw [regularRegionBoundaryTransport_head R k u θ e ht hh]
      calc
        _ = x * (k ⟨e.val.2, hh⟩)⁻¹ * u e *
            ((u e)⁻¹ * k ⟨e.val.2, hh⟩ * x⁻¹ * y ⟨e, Or.inr ⟨ht, hh⟩⟩) := by group
        _ = _ := by rw [he]; group
  · intro h
    funext e
    rcases e with ⟨e, he⟩
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have he := congrFun h ⟨e, Or.inl ⟨ht, hh⟩⟩
      change y _ = x * regularRegionBoundaryTransport R k u θ _ at he
      rw [reference_boundary_tail R u k y a x e ht hh, he,
        regularRegionBoundaryTransport_tail R k u θ e ht hh]
      group
    · have he := congrFun h ⟨e, Or.inr ⟨ht, hh⟩⟩
      change y _ = x * regularRegionBoundaryTransport R k u θ _ at he
      rw [reference_boundary_head R u k y a x e ht hh, he,
        regularRegionBoundaryTransport_head R k u θ e ht hh]
      group

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem reconstruct_compatible (R : Finset V)
    (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (u : Edge Γ → G) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) (x : G)
    (hz : c.2.2.2 = fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹)
    (w : RegionVertex R) (f : IncidentEdge Γ w.val) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm c w f =
      (c.2.2.1.val w * x * ((regularRegionTreeGauge R T hT htree o u).val w)⁻¹) *
        regularTwistedLabels u w.val
          (fun e => regularRegionTreeReferenceLabels R u
            (regularRegionTreeGauge R T hT htree o u).val c.1 c.2.1 x
            ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f := by
  let k := (regularRegionTreeGauge R T hT htree o u).val
  rcases w with ⟨v, hv⟩
  rcases f with ⟨e, ht | hh⟩
  · change e.val.1 = v at ht
    subst v
    have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
    simp only [regularTwistedLabels, ite_eq_right hne]
    by_cases hi : e.val.2 ∈ R
    · rw [regularRegionCoordinatesEquiv_symm_internal_tail R T hT htree o c ⟨e, hv, hi⟩,
        reference_internal R u k c.1 c.2.1 x ⟨e, hv, hi⟩]
      dsimp only [k]
      group
    · rw [regularRegionCoordinatesEquiv_symm_boundary_tail R T hT htree o c e hv hi,
        reference_boundary_tail R u k c.1 c.2.1 x e hv hi]
      dsimp only [k]
      group
  · change e.val.2 = v at hh
    subst v
    simp only [regularTwistedLabels, ↓reduceIte]
    by_cases hi : e.val.1 ∈ R
    · let f : RegionInternalEdge Γ R := ⟨e, hi, hv⟩
      rw [regularRegionCoordinatesEquiv_symm_internal_head R T hT htree o c f,
        reference_internal R u k c.1 c.2.1 x f]
      dsimp only [f]
      by_cases he : T.Adj ⟨e.val.1, hi⟩ ⟨e.val.2, hv⟩
      · simp only [dite_eq_left he, mul_one]
        have hk : k ⟨e.val.2, hv⟩ * (k ⟨e.val.1, hi⟩)⁻¹ = u e :=
          regularRegionTreeGauge_gradient R T hT htree o u f he
        rw [← hk]
        dsimp only [k]
        group
      · simp only [dite_eq_right he]
        rw [congrFun hz ⟨f, he⟩]
        simp only [regularRegionTreeCycleResidual, regularRegionGaugeResidual]
        dsimp only [f, k]
        group
    · rw [regularRegionCoordinatesEquiv_symm_boundary_head R T hT htree o c e hi hv,
        reference_boundary_head R u k c.1 c.2.1 x e hi hv]
      dsimp only [k]
      group

/-- The literal weighted contraction is a sum over the common root translation.
Its scalar weight is evaluated at the actual reconstructed incident labels.
Source: SCP10, lines 1765–1920 and the diagonal insertion of lines 2569–2581. -/
theorem regularProjectorWeightedTwistedRegionMatrix_coordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (u : Edge Γ → G) (F : (RegionIncidentEdge Γ R → G) → ℂ)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularProjectorWeightedTwistedRegionMatrix R u F
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card * ∑ x : G,
        if c.1 = x • regularRegionBoundaryTransport R
            (regularRegionTreeGauge R T hT htree o u).val u θ ∧
          c.2.2.2 = (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹)
        then F (regularRegionTreeReferenceLabels R u
          (regularRegionTreeGauge R T hT htree o u).val c.1 c.2.1 x) else 0 := by
  classical
  let k := (regularRegionTreeGauge R T hT htree o u).val
  let P (p : (RegionIncidentEdge Γ R → G) × (RegionVertex R → G)) : Prop :=
    (fun e : RegionBoundaryEdge Γ R => p.1 ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R
      e.property⟩) = θ ∧
      ∀ w (f : IncidentEdge Γ w.val),
        (regularRegionCoordinatesEquiv R T hT htree o).symm c w f = p.2 w *
          regularTwistedLabels u w.val
            (fun e => p.1 ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f
  let f : G → (RegionIncidentEdge Γ R → G) × (RegionVertex R → G) := fun x =>
    (regularRegionTreeReferenceLabels R u k c.1 c.2.1 x, fun w => c.2.2.1.val w * x * (k w)⁻¹)
  have hroot (x : G) : (f x).2 o = x := by
    simp only [f, k, c.2.2.1.property, regularRegionTreeGauge_root, one_mul, inv_one, mul_one]
  have hf : Function.Injective f := by
    intro x y h
    simpa only [hroot] using congrArg (fun p => p.2 o) h
  have hPx (x : G) : P (f x) ↔
      c.1 = x • regularRegionBoundaryTransport R k u θ ∧
        c.2.2.2 = (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹) := by
    constructor
    · intro h
      refine ⟨(reference_boundary_iff R u k c.1 θ c.2.1 x).mp h.1, ?_⟩
      simpa only [hroot] using compatible_cycles R T hT htree o u c (f x).1 (f x).2 h.2
    · rintro ⟨hy, hz⟩
      exact ⟨(reference_boundary_iff R u k c.1 θ c.2.1 x).mpr hy,
        reconstruct_compatible R T hT htree o u c x hz⟩
  have hsum : (∑ p, if P p then F p.1 else 0) = ∑ x : G,
      if c.1 = x • regularRegionBoundaryTransport R k u θ ∧
        c.2.2.2 = (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹)
      then F (regularRegionTreeReferenceLabels R u k c.1 c.2.1 x) else 0 := by
    refine (Fintype.sum_of_injective f hf _ _ ?_ ?_).symm
    · intro p hp
      by_cases h : P p
      · have hη := compatible_reference R T hT htree o u c p.1 p.2 h.2
        have hq := root_translations R T hT htree o u c p.1 p.2 h.2
        have he : f (p.2 o) = p := Prod.ext hη.symm (funext hq).symm
        exact (hp ⟨p.2 o, he⟩).elim
      · simp only [h, ↓reduceIte]
    · intro x
      simp only [hPx x]
      rfl
  have hmatrix : regularProjectorWeightedTwistedRegionMatrix R u F
      ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
        (Fintype.card G : ℂ)⁻¹ ^ R.card * ∑ p, if P p then F p.1 else 0 :=
    regularProjectorWeightedTwistedRegionMatrix_apply R u F _ θ
  rw [hmatrix, hsum]

/-- The actual twisted canonical block, in the original spanning-tree physical
coordinates, is a sum over one common translation. Crossing operators transport
its boundary labels, and its cycle labels are simultaneous conjugates of the
residual operators. Source: SCP10, lines 1765–1920 and 1935–1990. -/
theorem regularProjectorTwistedRegionMatrix_coordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (u : Edge Γ → G) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularProjectorTwistedRegionMatrix R u
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card * ∑ x : G,
        if c.1 = x • regularRegionBoundaryTransport R
            (regularRegionTreeGauge R T hT htree o u).val u θ ∧
          c.2.2.2 = (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹)
        then 1 else 0  := by
  simpa only [regularProjectorWeightedTwistedRegionMatrix, regularProjectorTwistedRegionMatrix,
    one_mul] using regularProjectorWeightedTwistedRegionMatrix_coordinates
      R T hT htree o u (fun _ => 1) c θ

end RegularTwistedRegionProjectorCoordinates

section RegularTwistedRegionCrossGramCoordinates

/-!
## Mixed Gram matrices of actual twisted canonical blocks

In spanning-tree coordinates, the mixed Gram matrix sums pairs of translations
whose transported boundary labels and conjugated cycle residuals agree. Distinct
simultaneous conjugacy classes of cycle residuals therefore have orthogonal
physical ranges. All bond insertions, including crossing operators, remain arbitrary.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807,
`Papers/1001.3807/paper_v3.tex`, lines 1935–2072.
These are exact finite-contraction statements, without a supplied mixed Gram identity
or a topological assumption on the region.

### References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

private theorem delta_sum_pairing {H X Y : Type*}
    [Fintype H] [DecidableEq H] [Fintype X] [Fintype Y] (f : X → H) (g : Y → H) :
    (∑ h : H, (∑ x : X, if h = f x then (1 : ℂ) else 0) *
      (∑ y : Y, if h = g y then (1 : ℂ) else 0)) =
        ∑ x : X, ∑ y : Y, if f x = g y then (1 : ℂ) else 0 := by
  classical
  simp_rw [Fintype.sum_mul_sum]
  rw [Fintype.sum_reverse_three]
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

private def coordinatePairEquiv (Y A R Z : Type*) :
    (Y × A × R × Z) ≃ ((Y × Z) × (A × R)) where
  toFun c := ((c.1, c.2.2.2), (c.2.1, c.2.2.1))
  invFun p := (p.1.1, p.2.1, p.2.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem delta_sum_pairing_free {H A X Y : Type*}
    [Fintype H] [DecidableEq H] [Fintype A] [Fintype X] [Fintype Y]
    (f : X → H) (g : Y → H) :
    (∑ p : H × A, (∑ x : X, if p.1 = f x then (1 : ℂ) else 0) *
      (∑ y : Y, if p.1 = g y then (1 : ℂ) else 0)) =
        (Fintype.card A : ℂ) * ∑ x : X, ∑ y : Y,
          if f x = g y then (1 : ℂ) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  change (∑ h : H, ∑ _ : A, (∑ x : X, if h = f x then (1 : ℂ) else 0) *
    (∑ y : Y, if h = g y then (1 : ℂ) else 0)) = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, delta_sum_pairing]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

open scoped Classical in
/-- Exact mixed Gram entries of two actual twisted canonical blocks. The common
physical coordinates enforce equality of transported boundary labels and of
simultaneously conjugated cycle residuals. Source: SCP10, lines 1935–2072. -/
theorem regularProjectorTwistedRegionMatrix_crossGram_coordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (u w : Edge Γ → G) (θ ϑ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    ((regularProjectorTwistedRegionMatrix R u).conjTranspose *
      regularProjectorTwistedRegionMatrix R w) θ ϑ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card * (Fintype.card G : ℂ)⁻¹ ^ R.card *
        (Fintype.card (({e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G) ×
          RootedGroupLabels (G := G) o) : ℂ) *
        ∑ x : G, ∑ t : G,
          if x • regularRegionBoundaryTransport R
              (regularRegionTreeGauge R T hT htree o u).val u θ =
            t • regularRegionBoundaryTransport R
              (regularRegionTreeGauge R T hT htree o w).val w ϑ ∧
            (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹) =
              (fun e => t * regularRegionTreeCycleResidual R T hT htree o w e * t⁻¹)
          then 1 else 0 := by
  classical
  let Y := {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G
  let A := {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G
  let Q := RootedGroupLabels (G := G) o
  let Z := {e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} //
    ¬ T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩} → G
  let : Fintype Y := inferInstance
  let : Fintype A := inferInstance
  let : Fintype Q := inferInstance
  let : Fintype Z := inferInstance
  let : Fintype (Y × Z) := inferInstance
  let : Fintype (A × Q) := inferInstance
  let e := (regularRegionCoordinatesEquiv (G := G) R T hT htree o).trans
    (coordinatePairEquiv Y A Q Z)
  let Fu (x : G) : Y × Z :=
    (x • regularRegionBoundaryTransport R (regularRegionTreeGauge R T hT htree o u).val u θ,
      fun f => x * regularRegionTreeCycleResidual R T hT htree o u f * x⁻¹)
  let Fw (x : G) : Y × Z :=
    (x • regularRegionBoundaryTransport R (regularRegionTreeGauge R T hT htree o w).val w ϑ,
      fun f => x * regularRegionTreeCycleResidual R T hT htree o w f * x⁻¹)
  let β : ℂ := (Fintype.card G : ℂ)⁻¹ ^ R.card
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  rw [← Equiv.sum_comp e.symm]
  have hentry (p : (Y × Z) × (A × Q)) :
      star (regularProjectorTwistedRegionMatrix R u (e.symm p) θ) *
        regularProjectorTwistedRegionMatrix R w (e.symm p) ϑ =
      (β * β) * ((∑ x : G, if p.1 = Fu x then (1 : ℂ) else 0) *
        (∑ t : G, if p.1 = Fw t then (1 : ℂ) else 0)) := by
    change star (regularProjectorTwistedRegionMatrix R u
      ((regularRegionCoordinatesEquiv R T hT htree o).symm
        (p.1.1, p.2.1, p.2.2, p.1.2)) θ) *
      regularProjectorTwistedRegionMatrix R w
        ((regularRegionCoordinatesEquiv R T hT htree o).symm
          (p.1.1, p.2.1, p.2.2, p.1.2)) ϑ = _
    rw [regularProjectorTwistedRegionMatrix_coordinates,
      regularProjectorTwistedRegionMatrix_coordinates]
    simp only [Fu, Fw, Prod.ext_iff, β, star_mul, star_inv₀, star_pow, star_natCast,
      star_sum, apply_ite, star_one, star_zero]
    ring
  simp_rw [hentry]
  rw [← Finset.mul_sum, delta_sum_pairing_free]
  simp only [Fu, Fw, Prod.ext_iff, β, mul_assoc]
  simp only [Fintype.card_eq_nat_card, A, Q]

/-- If the residual cycle tuples are not simultaneously conjugate, two actual
canonical blocks have orthogonal physical ranges. Crossing operators remain
arbitrary. Source: SCP10, coherent closure comparison, lines 1935–2072. -/
theorem regularProjectorTwistedRegionMatrix_crossGram_eq_zero_of_cycles_not_conjugate
    (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (u w : Edge Γ → G)
    (hno : ¬ ∃ s : G, regularRegionTreeCycleResidual R T hT htree o u =
      fun e => s * regularRegionTreeCycleResidual R T hT htree o w e * s⁻¹) :
    (regularProjectorTwistedRegionMatrix R u).conjTranspose *
      regularProjectorTwistedRegionMatrix R w = 0 := by
  classical
  ext θ ϑ
  rw [regularProjectorTwistedRegionMatrix_crossGram_coordinates R T hT htree o u w θ ϑ]
  have hn (x t : G) : ¬ (fun e => x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹) =
      (fun e => t * regularRegionTreeCycleResidual R T hT htree o w e * t⁻¹) := by
    intro h
    apply hno
    refine ⟨x⁻¹ * t, ?_⟩
    funext e
    have he := congrFun h e
    calc
      _ = x⁻¹ * (x * regularRegionTreeCycleResidual R T hT htree o u e * x⁻¹) * x := by
        group
      _ = x⁻¹ * (t * regularRegionTreeCycleResidual R T hT htree o w e * t⁻¹) * x := by
        rw [he]
      _ = _ := by group
  simp only [hn, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero,
    Matrix.zero_apply]

end RegularTwistedRegionCrossGramCoordinates

section UntwistedCoordinates

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem regularRegionTreeGauge_one (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R}) :
    regularRegionTreeGauge (Γ := Γ) (G := G) R T hT htree o (fun _ => 1) = ⟨1, rfl⟩ := by
  apply (rootedTreeGradientEquiv T htree o).injective
  funext e
  let f : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} :=
    ⟨⟨(e.val.1.val, e.val.2.val), e.property.1, hT e.property.2⟩,
      e.val.1.property, e.val.2.property⟩
  have h := regularRegionTreeGauge_gradient (Γ := Γ) (G := G) R T hT htree o
    (fun _ => 1) f e.property.2
  simpa only [rootedTreeGradientEquiv, Equiv.ofBijective_apply, rootedTreeGradient,
    Pi.one_apply, inv_one, mul_one] using h

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G] in
private theorem regularRegionTreeCycleResidual_one (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R}) :
    regularRegionTreeCycleResidual (Γ := Γ) (G := G) R T hT htree o (fun _ => 1) = 1 := by
  funext e
  simp only [regularRegionTreeCycleResidual, regularRegionGaugeResidual,
    regularRegionTreeGauge_one, Pi.one_apply, inv_one, mul_one]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem regularRegionBoundaryTransport_one (R : Finset V)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularRegionBoundaryTransport (Γ := Γ) (G := G) R (1 : {v : V // v ∈ R} → G)
      (fun _ => 1) θ = θ := by
  funext ⟨e, he⟩
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · simpa only [Pi.one_apply, inv_one, one_mul] using
      regularRegionBoundaryTransport_tail R (1 : {v : V // v ∈ R} → G) (fun _ => 1) θ e ht hh
  · simpa only [Pi.one_apply, inv_one, one_mul] using
      regularRegionBoundaryTransport_head R (1 : {v : V // v ∈ R} → G) (fun _ => 1) θ e ht hh

/-- The actual canonical untwisted blocked tensor factors in spanning-tree physical coordinates.
The boundary factor is the regular projector, all reference and normalized vertex
labels are unrestricted, and all residual cycle labels must be the identity.
Source: SCP10, accessible virtual coordinates and blocking, lines 1765–1920. -/
theorem regularProjectorOpenRegionMatrix_coordinates (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularProjectorTwistedRegionMatrix R (fun _ => 1)
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
      (Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹ ^ R.card *
        regularLegProjector {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} c.1 θ *
        (if c.2.2.2 = 1 then 1 else 0) := by
  classical
  rw [regularProjectorTwistedRegionMatrix_coordinates, regularRegionTreeCycleResidual_one,
    regularRegionTreeGauge_one]
  simp only [regularRegionBoundaryTransport_one, Pi.one_apply, mul_one, mul_inv_cancel]
  by_cases hz : c.2.2.2 = 1
  · simp only [hz, Pi.one_def, and_true, ↓reduceIte, mul_one]
    rw [regularLegProjector_apply, ← mul_assoc]
    have hκ : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_right_comm (Fintype.card G : ℂ), mul_inv_cancel₀ hκ, one_mul]
  · have hne : c.2.2.2 ≠ fun _ => 1 := hz
    simp only [hz, hne, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]

/-- In spanning-tree physical coordinates, the actual untwisted canonical matrix is a positive
multiple of the boundary projector tensored with one normalized ancillary vector.
Source: SCP10, regular blocking and its ancillary factors, lines 1840–1920. -/
theorem regularProjectorOpenRegionMatrix_exists_normalized_ancilla (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R}) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ φ :
      (({e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G) ×
        RootedGroupLabels (G := G) o ×
        ({e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} //
          ¬ T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩} → G)) → ℂ,
      ∑ a, ∑ r, ∑ z, star (φ (a, r, z)) * φ (a, r, z) = 1 ∧
        ∀ (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
        (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G),
        regularProjectorTwistedRegionMatrix R (fun _ => 1)
            ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
          (γ : ℂ) * regularLegProjector {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} c.1 θ *
            φ c.2 := by
  classical
  let A := ({e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G) × RootedGroupLabels (G := G) o
  let _ : Nonempty (RootedGroupLabels (G := G) o) := ⟨⟨1, rfl⟩⟩
  have hN : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let b := Real.sqrt (Fintype.card A : ℝ)
  have hb : 0 < b := Real.sqrt_pos.mpr hN
  let β : ℂ := (b : ℂ)⁻¹
  let φ := fun s : ({e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} → G) ×
      RootedGroupLabels (G := G) o ×
      ({e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} //
        ¬ T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩} → G) =>
    β * (if s.2.2 = 1 then 1 else 0)
  have hβ : star β = β := by simp [β]
  have hββ : β * β = (Fintype.card A : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_natCast] using
      Complex.ofReal_sqrt_inv_mul_self (Fintype.card A : ℝ) hN.le
  have hnorm : ∑ a, ∑ r, ∑ z, star (φ (a, r, z)) * φ (a, r, z) = 1 := by
    simp only [φ]
    simp only [star_mul, hβ, apply_ite, star_one, star_zero]
    simp only [ite_mul, mul_one, mul_zero, zero_mul]
    simp only [Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod]
    simp only [↓reduceIte, one_mul, hββ]
    exact mul_inv_cancel₀
      (show (Fintype.card A : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let γ : ℝ := (Fintype.card G : ℝ) * (Fintype.card G : ℝ)⁻¹ ^ R.card * b
  have hκ : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨γ, mul_pos (mul_pos hκ (pow_pos (inv_pos.mpr hκ) _)) hb, φ, hnorm, ?_⟩
  intro c θ
  rw [regularProjectorOpenRegionMatrix_coordinates R T hT htree o c θ]
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hbβ : (b : ℂ) * β = 1 := mul_inv_cancel₀ hb0
  dsimp only [γ]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, φ]
  by_cases hz : c.2.2.2 = 1
  · simp only [hz, ↓reduceIte, mul_one]
    calc
      _ = ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹ ^ R.card) *
          regularLegProjector {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} c.1 θ *
          ((b : ℂ) * β) := by rw [hbβ, mul_one]
      _ = _ := by ring
  · simp only [hz, ↓reduceIte, mul_zero]

end UntwistedCoordinates

end TNLean.PEPS
