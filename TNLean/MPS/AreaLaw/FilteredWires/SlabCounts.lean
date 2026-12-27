/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Slabs

/-!
# Local counts from physical gate data

A gate meeting at most `s` sites can see at most `3s` private events.
By charging each incident gate to a site, a cell of height `a` encounters
at most `a d` occurrences for site congestion `d`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

variable {W C : Type*} [DecidableEq W] [DecidableEq C] {L q t d s : ℕ}
  {l : List (Gate W L q)}

/-- Nonempty supports of size at most `s`, with at most `d` gate occurrences
per physical site. -/
structure Sparse (l : List (Gate W L q)) (s d : ℕ) : Prop where
  nonempty : ∀ h ∈ l, h.S.Nonempty
  size : ∀ h ∈ l, h.S.card ≤ s
  depth : ∀ v, l.countP (fun h ↦ decide (v ∈ h.S)) ≤ d

theorem Sparse.doubled (h : Sparse l s d) : Sparse (Gate.doubled l) s (2 * d) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      exact h.nonempty b hb
    exact h.nonempty a ha
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      exact h.size b hb
    exact h.size a ha
  · intro v
    rw [Gate.doubled, List.countP_append, List.countP_reverse, List.countP_map, two_mul]
    exact Nat.add_le_add (h.depth v) (h.depth v)

theorem Sparse.site (h : Sparse l s d) (v : W × Fin L) :
    (univ.filter fun i : Fin l.length ↦ v ∈ (l.get i).S).card ≤ d := by
  simpa only [List.ofFn_get, decide_eq_true_eq] using
    (List.countP_ofFn l.get (fun g ↦ decide (v ∈ g.S))).symm.trans_le
      (by rw [List.ofFn_get]; exact h.depth v)

namespace Slabs

variable (o : Slabs C L t)

theorem hits_le (h : Sparse l s d) (p : W × C) :
    (o.hits l p).card ≤ 2 * (t + 1) * d := by
  let f (v : Fin L) := univ.filter fun i : Fin l.length ↦ (p.1, v) ∈ (l.get i).S
  have he : o.hits l p ⊆ (o.heights p.2).biUnion f := by
    intro i hi
    obtain ⟨⟨j, a⟩, ha, rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨a, (o.owns _ _).mpr rfl, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact (card_le_card he).trans ((card_biUnion_le_card_mul _ f d
    (fun v _ ↦ h.site (p.1, v))).trans
      (Nat.mul_le_mul_right _ ((card_interval_le _ _).trans (o.width _))))

theorem alternatives_le (h : Sparse l s d) (hq : 1 ≤ q) (p : W × C) :
    (o.alternatives l p).card ≤ 2 * (t + 1) * d * (q ^ s * q ^ s) := by
  refine le_trans (card_biUnion_le_card_mul _ _ (q ^ s * q ^ s) ?_)
    (Nat.mul_le_mul_right _ (o.hits_le h p))
  intro i _
  have hx := Nat.pow_le_pow_right hq (h.size _ (List.get_mem l i))
  rw [Event.card_group]
  exact Nat.mul_le_mul hx hx

variable (l)

/-- Neighbouring cells on the same column, including the cell itself. -/
def near (p : W × C) : Finset (W × C) := (o.adj p.2).image (Prod.mk p.1)

def region (x : Event l C) := (o.touches l x).biUnion o.near

def adjacent (x : Event l C) := (o.region l x).biUnion (o.incident l)

variable {o l} {j : W} {c e : C} {x : Event l C}

theorem contacts (hx : x ∈ o.incident l (j, c)) (he : e ∈ o.adj c) :
    o.incident l (j, e) ⊆ o.adjacent l x := by
  intro y hy
  exact mem_biUnion.mpr ⟨(j, e), mem_biUnion.mpr ⟨(j, c), mem_incident.mp hx,
    mem_image.mpr ⟨e, he, rfl⟩⟩, hy⟩

theorem closed (o : Slabs C L t) (h : Sparse l s d) (x : Event l C) :
    insert x (o.adjacent l x) = o.adjacent l x := by
  have he : (o.touches l x).Nonempty := by
    rcases x with p | ⟨i, u⟩
    · exact singleton_nonempty _
    exact (h.nonempty _ (List.get_mem l i)).image _
  obtain ⟨⟨j, c⟩, hc⟩ := he
  have hx := mem_incident.mpr hc
  exact insert_eq_of_mem (contacts hx (o.self c) hx)

theorem region_le (o : Slabs C L t) (h : Sparse l s d) (hs : 1 ≤ s) (x : Event l C) :
    (o.region l x).card ≤ s * 3 := by
  refine (card_biUnion_le_card_mul _ o.near 3 (fun p _ ↦
    card_image_le.trans (o.degree _))).trans (Nat.mul_le_mul_right _ ?_)
  rcases x with p | ⟨i, u⟩
  · simpa only [touches, card_singleton] using hs
  exact card_image_le.trans (h.size _ (List.get_mem l i))

theorem private_le (o : Slabs C L t) (h : Sparse l s d) (hs : 1 ≤ s) (x : Event l C) :
    (insert x (o.adjacent l x) \ events (Event.groups l C)).card ≤ s * 3 := by
  rw [o.closed h]
  refine le_trans (card_le_card ?_)
    ((card_image_le (f := fun p ↦ (Sum.inl p : Event l C))).trans (o.region_le h hs x))
  intro y hy
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hy
  obtain ⟨p, hp, hi⟩ := mem_biUnion.mp ha
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_image.mpr ⟨p, hp, rfl⟩
  · exact (hn (alt_subset hi)).elim

theorem gate_le (o : Slabs C L t) (h : Sparse l s d) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (x : Event l C) :
    (insert x (o.adjacent l x) ∩ events (Event.groups l C)).card ≤
      s * 3 * (2 * (t + 1) * d * (q ^ s * q ^ s)) := by
  rw [o.closed h]
  refine (card_le_card ?_).trans ((card_biUnion_le_card_mul _ (o.alternatives l)
    _ (fun p _ ↦ o.alternatives_le h hq p)).trans (Nat.mul_le_mul_right _ (o.region_le h hs x)))
  intro y hy
  obtain ⟨ha, hg⟩ := mem_inter.mp hy
  obtain ⟨p, hp, hi⟩ := mem_biUnion.mp ha
  rcases mem_insert.mp hi with rfl | hi
  · exact (Event.private_not_mem _ _ hg).elim
  exact mem_biUnion.mpr ⟨p, hp, hi⟩

end Slabs
end TNLean.MPS.AreaLaw.FilteredWires

end
