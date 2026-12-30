/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleDirichlet
public import TNLean.Algebra.SparseLayers

/-!
# Two replacement sites for an interacting pair on a ring

For a pair at distance less than `L` choose the sites `L` steps to
either side of its first endpoint. They are far enough from each other
and from the opposite endpoints when `N ≥ 3L`.
-/

@[expose] public section

open Finset

namespace ZMod

variable {V ι : Type*} [DecidableEq V] {N L : ℕ} [NeZero N]
  {e : V ≃ ZMod N} {D : Finset V} {i j : V}

omit [NeZero N] in
/-- Within an interval either site is fewer than `L` forward steps
from the other, for one of the two choices of orientation. -/
theorem FitsCyclicInterval.forward_or_reverse (h : FitsCyclicInterval e D L)
    (hi : i ∈ D) (hj : j ∈ D) :
    (∃ d : ℕ, d < L ∧ e j = e i + d) ∨ (∃ d : ℕ, d < L ∧ e i = e j + d) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (hx hi)
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (hx hj)
  simp only [mem_range] at ha hb
  rcases le_total a b with h | h
  · exact Or.inl ⟨b - a, by omega, by simp [Nat.cast_sub h]⟩
  · exact Or.inr ⟨a - b, by omega, by simp [Nat.cast_sub h]⟩

omit [NeZero N] in
/-- An interval cannot contain both endpoints of a displacement
whose two oriented lengths are at least `L`. -/
theorem FitsCyclicInterval.not_both (h : FitsCyclicInterval e D L) {d : ℕ}
    (hL : L ≤ d) (hN : d + L ≤ N) (he : e j = e i + d) :
    ¬(i ∈ D ∧ j ∈ D) := by
  rintro ⟨hi, hj⟩
  rcases h.forward_or_reverse hi hj with ⟨a, ha, h'⟩ | ⟨a, ha, h'⟩
  · have ht := congrArg ZMod.val (add_left_cancel (he.symm.trans h'))
    rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at ht
    omega
  · rw [he, add_assoc, ← Nat.cast_add] at h'
    have ht := congrArg ZMod.val (add_left_cancel ((add_zero (e i)).trans h'))
    rw [val_zero, val_natCast_of_lt (by omega)] at ht
    omega

variable [Fintype V] {T : ι → Finset V}

private theorem oriented (hT : ∀ t, FitsCyclicInterval e (T t) L) (hN : 3 * L ≤ N)
    {d : ℕ} (hd : d < L) (he : e j = e i + d) :
    ∃ (D : Finset V) (x y : V), D.card + L ≤ Fintype.card V ∧
      (∀ t, i ∈ T t → j ∈ T t → T t ⊆ D) ∧
      x ∉ D ∧ y ∉ D ∧ x ≠ y ∧
      (∀ t, ¬(i ∈ T t ∧ y ∈ T t)) ∧
      (∀ t, ¬(x ∈ T t ∧ j ∈ T t)) ∧
      (∀ t, ¬(x ∈ T t ∧ y ∈ T t)) := by
  classical
  let x := e.symm (e i - L)
  let y := e.symm (e i + L)
  let B := (range L).image (fun a : ℕ ↦ e.symm (e i + a)) ∪
    (range L).image (fun a : ℕ ↦ e.symm (e i - a))
  let U := univ.filter fun v ↦ ∃ t, i ∈ T t ∧ v ∈ T t
  have hx : e x = e i - L := e.apply_symm_apply _
  have hy : e y = e i + L := e.apply_symm_apply _
  have hxy : e y = e x + ((L + L : ℕ) : ZMod N) := by
    rw [hx, hy, Nat.cast_add]; abel
  have hix (t) : ¬(x ∈ T t ∧ i ∈ T t) :=
    (hT t).not_both (le_refl L) (by omega) (by rw [hx, sub_add_cancel])
  have hiy (t) : ¬(i ∈ T t ∧ y ∈ T t) :=
    (hT t).not_both (le_refl L) (by omega) hy
  refine ⟨U, x, y, ?_, fun t hi _ v hv ↦ mem_filter.mpr ⟨mem_univ _, t, hi, hv⟩,
    ?_, ?_, ?_, hiy, ?_, fun t ↦ (hT t).not_both (by omega) (by omega) hxy⟩
  · have hu : U ⊆ B := by
      intro v hv
      obtain ⟨t, hi, hv⟩ := (mem_filter.mp hv).2
      rcases (hT t).forward_or_reverse hi hv with ⟨a, ha, hh⟩ | ⟨a, ha, hh⟩
      · exact mem_union_left _ (mem_image.mpr ⟨a, mem_range.mpr ha, by rw [← hh]; simp⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a, mem_range.mpr ha, by rw [hh]; simp⟩)
    have hb : B.card ≤ L + L := (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq (card_range L)) (card_image_le.trans_eq (card_range L)))
    rw [Fintype.card_congr e, ZMod.card]
    have := (card_le_card hu).trans hb
    omega
  · intro h
    obtain ⟨t, hi, ht⟩ := (mem_filter.mp h).2
    exact hix t ⟨ht, hi⟩
  · intro h
    obtain ⟨t, hi, ht⟩ := (mem_filter.mp h).2
    exact hiy t ⟨hi, ht⟩
  · intro h
    rw [h] at hxy
    have hh := congrArg ZMod.val (add_left_cancel ((add_zero (e y)).trans hxy))
    rw [val_zero, val_natCast_of_lt (by omega)] at hh
    omega
  · exact fun t ↦ (hT t).not_both (d := L + d) (by omega) (by omega)
      (by rw [he, hx, Nat.cast_add]; abel)

/-- **Sparse support on a ring.** Arbitrary intervals, including
ones with holes and ones winding across the cut, suffice. -/
theorem FitsCyclicInterval.sparseSupports (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hN : 3 * L ≤ N) : SparseSupports T L where
  card_le t := (hT t).card_le
  buffers i j _ h := by
    obtain ⟨t, hi, hj⟩ := h
    rcases (hT t).forward_or_reverse hi hj with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
    · exact oriented hT hN hd he
    · obtain ⟨U, x, y, hu, ht, hx, hy, hxy, h₁, h₂, h₃⟩ := oriented hT hN hd he
      exact ⟨U, y, x, hu, fun t hi hj ↦ ht t hj hi, hy, hx, hxy.symm,
        fun t h ↦ h₂ t h.symm, fun t h ↦ h₁ t h.symm, fun t h ↦ h₃ t h.symm⟩

end ZMod
