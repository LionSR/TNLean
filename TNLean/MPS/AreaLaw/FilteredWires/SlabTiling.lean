/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.SlabArray

/-!
# Consecutive placement and the two surface marks

Apply the canonical matrix-unit cell rule along each column. The two
distinguished slabs determine a set of at most twice the footprint size
whose event neighbourhoods include all contacts with pins.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody ContinuousLinearMap

namespace TNLean.MPS.AreaLaw.FilteredWires.SlabArray

open Gate

variable {W C : Type*} [DecidableEq W] [DecidableEq C] {L q t d s : ℕ} {g : ℝ}
  (a : SlabArray W C L q t s d g)

/-- Centres of the marked cells. -/
def centres : Finset a.Index :=
  a.footprint.image (fun j ↦ Sum.inl (j, a.o.lower)) ∪
  a.footprint.image (fun j ↦ Sum.inl (j, a.o.upper))

theorem card_centres : a.centres.card ≤ 2 * a.footprint.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- The incident indices are independent of the labels. -/
def Matches (j : W) (c : C) (x : Cell a.Index (WireSpace L q)) : Prop :=
  x.incident = a.o.incident a.gates (j, c) ∧ (x.marked = true → Sum.inl (j, c) ∈ a.centres)

private theorem plain (j : W) (cs : List C) :
    List.Forall₂ (a.Matches j) cs
      ((cs.map (a.block j)).map (Block.cell (a.Ω j) false 1 1)) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons ⟨rfl, by simp [Block.cell]⟩ ih

theorem alignment (j : W) (i : (a.wire j).Labels) :
    List.Forall₂ (a.Matches j) a.o.order ((a.wire j).cells i) := by
  have hl : a.Matches j a.o.lower ((a.wire j).lower.cell (a.Ω j)
      (a.wire j).marked 1 i.left.select) := by
    refine ⟨rfl, fun h ↦ mem_union_left _ (mem_image.mpr ⟨j, ?_, rfl⟩)⟩
    exact of_decide_eq_true h
  have hu : a.Matches j a.o.upper ((a.wire j).upper.cell (a.Ω j)
      (a.wire j).marked i.right.select 1) := by
    refine ⟨rfl, fun h ↦ mem_union_right _ (mem_image.mpr ⟨j, ?_, rfl⟩)⟩
    exact of_decide_eq_true h
  exact List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (a.plain j a.o.before) (.cons hl .nil)) (a.plain j a.o.middle)) (.cons hu .nil))
      (a.plain j a.o.after)

variable {a} {j : W} {c e : C} {x y : Cell a.Index (WireSpace L q)}

private theorem meet (hx : a.Matches j c x) (hy : a.Matches j e y) (he : e ∈ a.o.adj c) :
    Cell.Contacts (a.o.adjacent a.gates) (a.centres.biUnion (a.o.adjacent a.gates)) x y := by
  rw [Cell.Contacts, hx.1, hy.1]
  refine ⟨fun _ h ↦ Slabs.contacts h he, ?_⟩
  intro hm
  have hh : (Sum.inl (j, c) : a.Index) ∈ a.o.incident a.gates (j, c) := mem_insert_self _ _
  exact fun z hz ↦ mem_biUnion.mpr ⟨_, hx.2 hm, Slabs.contacts hh he hz⟩

private theorem local_list {cs : List C} {xs : List (Cell a.Index (WireSpace L q))}
    (h : List.Forall₂ (a.Matches j) cs xs)
    (hc : cs.IsChain fun c e ↦ e ∈ a.o.adj c ∧ c ∈ a.o.adj e) :
    Cell.Local (a.o.adjacent a.gates) (a.centres.biUnion (a.o.adjacent a.gates)) xs := by
  induction h with
  | nil => trivial
  | cons hx ht ih =>
    refine ⟨meet hx hx (a.o.self _), ?_, ih hc.tail⟩
    cases ht with
    | nil => simp
    | cons hy _ =>
      intro y h
      obtain rfl := Option.mem_some_iff.mp h
      exact ⟨meet hx hy hc.rel.1, meet hy hx hc.rel.2⟩

variable (a)

theorem local_cells (j : W) (i : (a.wire j).Labels) :
    Cell.Local (a.o.adjacent a.gates) (a.centres.biUnion (a.o.adjacent a.gates))
      ((a.wire j).cells i) :=
  local_list (a.alignment j i) a.o.neighbours

variable [Fintype W] [Fintype C] (D : Finset (W × Fin L))

private theorem placed_cell (j : W) (c : C) :
    ((a.presentation.expand D).plan j (a.Φ j) (s * 3) t).Cell
      (a.o.lo c) (a.o.hi c) (a.block j c) := by
  have hx : a.block j c ∈ (a.wire j).blocks := by
    rw [a.blocks]
    exact List.mem_map.mpr ⟨c, a.o.member _, rfl⟩
  refine a.presentation.cell (H := a.o.alternatives a.gates (j, c))
    (Y := a.clean j c) hx (a.o.ordered c) Slabs.alt_subset rfl ?_ ?_ ?_
  · change a.o.heights (a.name j (a.block j c)) ⊆ _
    rw [a.name_block]
    exact Subset.rfl
  · rw [clean]
    split
    · exact Or.inl ⟨by assumption, rfl⟩
    exact Or.inr ⟨(a.o.length c).resolve_left (by assumption), rfl⟩
  · simp only [presentation, key, name_block]
    rfl

theorem placed (j : W) {b e : ℕ} {cs : List C} (h : Consecutive a.o.lo a.o.hi b e cs) :
    ((a.presentation.expand D).plan j (a.Φ j) (s * 3) t).Placed b e (cs.map (a.block j)) := by
  induction h with
  | nil => exact .nil _
  | cons _ ih => exact .cons (a.placed_cell D j _) ih

/-- All operator and sweep conditions of the three segments. -/
def tiling (j : W) : Tiling (a.presentation.expand D) g (s * 3) t j where
  Φ := a.Φ j
  nonneg := a.nonneg j
  le := a.le j
  ff := a.ff j
  gap := a.gap j
  b := a.o.b
  c := a.o.d
  before := by simpa only [List.map_append, List.map_singleton] using! a.placed D j a.o.first
  middle := a.placed D j a.o.second
  after := a.placed D j a.o.last

end TNLean.MPS.AreaLaw.FilteredWires.SlabArray

end
