/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Occurrences

/-!
# Common horizontal slabs and physical incidence

Choose consecutive height intervals, with the two exterior neighbours
of the region distinguished. Slabs are repeated on all columns, even
on those outside the footprint. A gate meets precisely the cells
containing the sites of its physical support.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

/-- An ordered decomposition of a segment of heights. -/
inductive Consecutive {C : Type*} (lo hi : C → ℕ) : ℕ → ℕ → List C → Prop
  | nil (n) : Consecutive lo hi n n []
  | cons {c b l} (tail : Consecutive lo hi (hi c) b l) :
      Consecutive lo hi (lo c) b (c :: l)

/-- Purely geometric specification of a partition of the vertical axis.
`adj c` includes the slab itself and its two immediate neighbours when
present. Endpoint slabs can be empty. -/
structure Slabs (C : Type*) [DecidableEq C] (L t : ℕ) where
  lo : C → ℕ
  hi : C → ℕ
  ordered : ∀ c, lo c ≤ hi c
  length : ∀ c, lo c + t + 1 ≤ hi c ∨ lo c = 0 ∨ hi c = L
  width : ∀ c, hi c - lo c ≤ 2 * (t + 1)
  b : ℕ
  d : ℕ
  before : List C
  lower : C
  middle : List C
  upper : C
  after : List C
  first : Consecutive lo hi 0 b (before ++ [lower])
  second : Consecutive lo hi b d middle
  last : Consecutive lo hi d L (upper :: after)
  once : ∀ c, (before ++ [lower] ++ middle ++ [upper] ++ after).count c = 1
  owner : Fin L → C
  owns : ∀ c i, i ∈ interval L (lo c) (hi c) ↔ owner i = c
  adj : C → Finset C
  self : ∀ c, c ∈ adj c
  degree : ∀ c, (adj c).card ≤ 3
  neighbours : (before ++ [lower] ++ middle ++ [upper] ++ after).IsChain
    (fun c e ↦ e ∈ adj c ∧ c ∈ adj e)

namespace Slabs

variable {W C : Type*} [DecidableEq W] [DecidableEq C] {L q t : ℕ}
  (o : Slabs C L t) (l : List (Gate W L q))

def order := o.before ++ [o.lower] ++ o.middle ++ [o.upper] ++ o.after

theorem member (c : C) : c ∈ o.order :=
  List.count_pos_iff.mp (by rw [order, o.once]; decide)

def heights (c : C) := interval L (o.lo c) (o.hi c)

def cells (S : Finset (W × Fin L)) := S.image fun p ↦ (p.1, o.owner p.2)

/-- The cells of an event. -/
def touches : Event l C → Finset (W × C)
  | .inl p => {p}
  | .inr ⟨i, _⟩ => o.cells (l.get i).S

/-- Physical gate occurrences meeting one cell. -/
def hits (p : W × C) := univ.filter fun i : Fin l.length ↦ p ∈ o.cells (l.get i).S

/-- Every matrix unit of an incident gate is visible. -/
def alternatives (p : W × C) := (o.hits l p).biUnion (Event.group l C)

def incident (p : W × C) := insert (Sum.inl p) (o.alternatives l p)

variable {o l} {p : W × C} {x : Event l C}

theorem alt_subset : o.alternatives l p ⊆ events (Event.groups l C) := by
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  obtain ⟨u, rfl⟩ := (Event.mem_group l).mp hi
  exact Event.tag_mem l i u

theorem mem_alt {i : Fin l.length} {u : Entry l i} :
    Sum.inr ⟨i, u⟩ ∈ o.alternatives l p ↔ p ∈ o.cells (l.get i).S := by
  constructor
  · intro hx
    obtain ⟨k, hk, hv⟩ := mem_biUnion.mp hx
    obtain ⟨v, e⟩ := (Event.mem_group l).mp hv
    have he : i = k := congrArg Sigma.fst (Sum.inr.inj e)
    subst k
    exact (mem_filter.mp hk).2
  · exact fun h ↦ mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩,
      (Event.mem_group l).mpr ⟨u, rfl⟩⟩

theorem mem_incident : x ∈ o.incident l p ↔ p ∈ o.touches l x := by
  cases x with
  | inl z =>
    have hn : Sum.inl z ∉ o.alternatives l p :=
      fun h ↦ Event.private_not_mem _ _ (alt_subset h)
    simp [incident, hn, touches, eq_comm]
  | inr z =>
    obtain ⟨i, u⟩ := z
    simp [incident, mem_alt, touches]

theorem visible {j : W} {c : C} {a : Fin L} (ha : a ∈ o.heights c)
    (hx : x ∉ o.incident l (j, c)) : Event.factor l x (j, a) = 1 := by
  cases x with
  | inl => rfl
  | inr z =>
    obtain ⟨i, u⟩ := z
    have hn : (j, a) ∉ (l.get i).S := fun h ↦ hx (mem_incident.mpr
      (mem_image.mpr ⟨(j, a), h, Prod.ext rfl ((o.owns _ _).mp ha)⟩))
    simp only [Event.factor, unitAt, dite_eq_right hn]

theorem shared (h : ∀ a ∈ l, a.S.Nonempty) {S : Finset (Event l C)}
    (hs : S ∈ Event.groups l C) (o : Slabs C L t) :
    ∃ j : W, ∃ c : C, S ⊆ o.incident l (j, c) ∧ (o.heights c).Nonempty := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  obtain ⟨⟨j, a⟩, ha⟩ := h (l.get i) (List.get_mem ..)
  refine ⟨j, o.owner a, ?_, a, (o.owns _ _).mpr rfl⟩
  intro x hx
  obtain ⟨u, rfl⟩ := (Event.mem_group l).mp hx
  exact mem_incident.mpr (mem_image.mpr ⟨(j, a), ha, rfl⟩)

end Slabs
end TNLean.MPS.AreaLaw.FilteredWires

end
