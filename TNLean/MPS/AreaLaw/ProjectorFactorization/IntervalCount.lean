/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Chain

/-!
# Counting intervals instead of sites

The number of intervals in a minimal representation of a subset of an open
chain controls the number of boundaries of each of its neighbourhoods.
Project results for Hastings, arXiv:0705.2024v4, eq. `lrb`.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {L : ℕ}

/-- An exact union representation by intervals. -/
def IsIntervalUnion (S : Finset (Fin L)) (I : Finset (ℕ × ℕ)) : Prop :=
  ∀ x, x ∈ S ↔ ∃ i ∈ I, x ∈ interval L i.1 i.2

private theorem exists_interval_union (S : Finset (Fin L)) :
    ∃ I : Finset (ℕ × ℕ), I.card ≤ S.card ∧ IsIntervalUnion S I := by
  refine ⟨S.image (fun x ↦ (x.val, x.val + 1)), card_image_le, ?_⟩
  intro x
  simp only [mem_image, mem_interval]
  constructor
  · exact fun hx ↦ ⟨(x.val, x.val + 1), ⟨x, hx, rfl⟩, le_rfl, Nat.lt_succ_self _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, h₁, h₂⟩
    have hxy : x = y := by dsimp at h₁ h₂; omega
    exact hxy ▸ hy

open Classical in
/-- The least number of intervals whose union equals `S`. -/
noncomputable def intervalCount (S : Finset (Fin L)) :=
  sInf {n : ℕ | ∃ I : Finset (ℕ × ℕ), I.card ≤ n ∧ IsIntervalUnion S I}

/-- An optimal interval representation exists. -/
theorem intervalCount_spec (S : Finset (Fin L)) :
    ∃ I : Finset (ℕ × ℕ), I.card ≤ intervalCount S ∧ IsIntervalUnion S I := by
  classical
  unfold intervalCount
  exact Nat.sInf_mem (s := {n : ℕ | ∃ I : Finset (ℕ × ℕ), I.card ≤ n ∧ IsIntervalUnion S I})
    ⟨S.card, exists_interval_union S⟩

/-- An explicit interval representation bounds the cost. -/
theorem IsIntervalUnion.count_le {S : Finset (Fin L)} {I : Finset (ℕ × ℕ)}
    (h : IsIntervalUnion S I) : intervalCount S ≤ I.card := by
  classical
  exact Nat.sInf_le (s := {n : ℕ | ∃ J : Finset (ℕ × ℕ), J.card ≤ n ∧ IsIntervalUnion S J})
    ⟨I, le_rfl, h⟩

/-- Using individual sites never improves on a minimal interval representation. -/
theorem intervalCount_le_card (S : Finset (Fin L)) : intervalCount S ≤ S.card := by
  obtain ⟨_, hi, hu⟩ := exists_interval_union S
  exact hu.count_le.trans hi

/-- The empty set is the only set with zero cost. -/
theorem intervalCount_pos {S : Finset (Fin L)} (hs : S.Nonempty) : 0 < intervalCount S := by
  obtain ⟨I, hi, hu⟩ := intervalCount_spec S
  obtain ⟨x, hx⟩ := hs
  obtain ⟨i, hm, -⟩ := (hu x).mp hx
  exact lt_of_lt_of_le (card_pos.mpr ⟨i, hm⟩) hi

/-- A single interval costs at most one, even after clipping. -/
theorem intervalCount_interval_le (L a z : ℕ) : intervalCount (interval L a z) ≤ 1 := by
  have h : IsIntervalUnion (interval L a z) {(a,z)} := by
    intro x
    simp
  simpa using h.count_le

/-- Subadditivity of the number of intervals. -/
theorem intervalCount_union_le (S T : Finset (Fin L)) :
    intervalCount (S ∪ T) ≤ intervalCount S + intervalCount T := by
  obtain ⟨I, hi, hu⟩ := intervalCount_spec S
  obtain ⟨J, hj, hv⟩ := intervalCount_spec T
  have h : IsIntervalUnion (S ∪ T) (I ∪ J) := by
    intro x
    simp only [mem_union, hu x, hv x, or_and_right, exists_or]
  exact h.count_le.trans ((card_union_le _ _).trans (Nat.add_le_add hi hj))

/-- Thickening every component by the same radius needs no additional intervals. -/
theorem intervalCount_neighborhood_le (S : Finset (Fin L)) (p : ℕ) :
    intervalCount (graphNeighborhood (SimpleGraph.pathGraph L) S p) ≤ intervalCount S := by
  classical
  obtain ⟨I, hi, hu⟩ := intervalCount_spec S
  let grow (i : ℕ × ℕ) := if (interval L i.1 i.2).Nonempty
    then (i.1 - p, i.2 + p) else (0, 0)
  have he (i : ℕ × ℕ) :
      interval L (grow i).1 (grow i).2 =
        graphNeighborhood (SimpleGraph.pathGraph L) (interval L i.1 i.2) p := by
    have h := graphNeighborhood_pathGraph_interval_eq (L := L) i.1 i.2 (p : ℝ)
    rw [Nat.floor_natCast] at h
    rw [h]
    unfold grow
    split
    · rfl
    · ext; simp [mem_interval]
  have h : IsIntervalUnion (graphNeighborhood (SimpleGraph.pathGraph L) S p) (I.image grow) := by
    intro x
    simp only [mem_graphNeighborhood, hu _, mem_image]
    constructor
    · rintro ⟨y, ⟨i, hi, hy⟩, hd⟩
      exact ⟨grow i, ⟨i, hi, rfl⟩, (he i).symm ▸ mem_graphNeighborhood.mpr ⟨y, hy, hd⟩⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      rw [he, mem_graphNeighborhood] at hx
      obtain ⟨y, hy, hd⟩ := hx
      exact ⟨y, ⟨i, hi, hy⟩, hd⟩
  exact h.count_le.trans (card_image_le.trans hi)

end ManyBody
