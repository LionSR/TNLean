/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.FoldDistance

/-!
# Folded interaction footprints

The diameter of the folded support is bounded by twice the walk
length from the anchor. To count anchors of a given support, choose
one site of that support and specify a sheet and an offset. This
gives at most `4*k^2` terms even when the support meets a fold.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

namespace Fold

variable {k m : ℕ} [NeZero m] (hk : 0 < k) (hs : k ≤ 2 * m)

/-- Sites under the translated interaction square. -/
def window (x : Site (2 * m)) : Point k ↪ Site (2 * m) :=
  Window.atSite (Function.Embedding.refl _) hs x

/-- The sites of the open square touched by this term. -/
def footprint (x : Site (2 * m)) : Finset (Point m) :=
  (Finset.univ.map (window hs x)).image owner

theorem mem_footprint (x : Site (2 * m)) (v : Point m) :
    v ∈ footprint hs x ↔ ∃ a : Point k, owner (window hs x a) = v := by
  simp [footprint]

private theorem radius (x : Site (2 * m)) {v : Point m} (h : v ∈ footprint hs x) :
    (squareLatticeGraph m m).edist (owner x) v ≤ ↑(2 * k) := by
  obtain ⟨a, rfl⟩ := (mem_footprint _ _ _).mp h
  exact (owner_offset x a.1.val a.2.val).trans (Nat.cast_le.mpr (by omega))

include hk in
theorem admissible (x : Site (2 * m)) : IsAdmissibleSupport (rectangularDomain m m) (4 * k)
    ((footprint hs x).map (rectangleSiteEquiv m m).toEmbedding) := by
  constructor
  · let a : Point k := (⟨0, hk⟩, ⟨0, hk⟩)
    exact ⟨_, Finset.mem_map.mpr ⟨_, (mem_footprint _ _ _).mpr ⟨a, rfl⟩, rfl⟩⟩
  · intro y hy z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    apply (exists_walk_length_le_iff_edist_le ..).mpr
    refine ((rectangleGraphIso m m).edist_eq u v).le.trans ?_
    have h := radius hs x hu
    rw [SimpleGraph.edist_comm] at h
    refine SimpleGraph.edist_triangle.trans ((add_le_add h (radius hs x hv)).trans ?_)
    rw [← Nat.cast_add, show 2 * k + 2 * k = 4 * k by omega]

/-- The index of the folded interaction in QICLean's plane model. -/
noncomputable def support (x : Site (2 * m)) :
    AdmissibleSupport (rectangularDomain m m) (4 * k) :=
  ⟨_, admissible hk hs x⟩

theorem anchors_le (S : AdmissibleSupport (rectangularDomain m m) (4 * k)) :
    (Finset.univ.filter fun x ↦ support hk hs x = S).card ≤ 4 * k ^ 2 := by
  obtain ⟨p, hp⟩ := S.property.1
  let v := (rectangleSiteEquiv m m).symm p
  let anchor (j : Sheet × Point k) : Site (2 * m) :=
    site m (v, j.1) - ((j.2.1.val : ZMod (2 * m)), (j.2.2.val : ZMod (2 * m)))
  have hsub : (Finset.univ.filter fun x ↦ support hk hs x = S) ⊆
      Finset.univ.image anchor := by
    intro x hx
    have hm : p ∈ (support hk hs x).val := (Finset.mem_filter.mp hx).2.symm ▸ hp
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hm
    have hv : u = v := (rectangleSiteEquiv m m).injective
      (he.trans ((rectangleSiteEquiv m m).apply_symm_apply _).symm)
    obtain ⟨a, ha⟩ := (mem_footprint hs x v).mp (hv ▸ hu)
    let y := (site m).symm (window hs x a)
    have hy : (v, y.2) = y := Prod.ext ha.symm rfl
    refine Finset.mem_image.mpr ⟨(y.2, a), Finset.mem_univ _, ?_⟩
    simp only [anchor, hy, y, Equiv.apply_symm_apply]
    exact add_sub_cancel_right x ((a.1.val : ZMod (2 * m)), (a.2.val : ZMod (2 * m)))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Sheet, Point, SquareLatticeVertex, sq]

end Fold

end TNLean.PEPS.Approximation.Projection
