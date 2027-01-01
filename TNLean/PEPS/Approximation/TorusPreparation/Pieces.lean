/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Join
public import TNLean.PEPS.Approximation.TorusHorizontal.Rectangle

/-!
# Two rows of insertion gates

Each insertion fills a tapered gap from its rectangular shoulder.
The pieces can be grouped in two lists, one per horizontal cut.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open Approximation TorusInformation TorusHorizontal TorusExtension

variable {m n b h q R : ℕ} [NeZero m] [NeZero n]
  {I : Type} (σ : Cells m h I) (Y : Rows n h)

/-- A horizontal collar of height `4 * h` centered on one cut. -/
def collar (m : ℕ) [NeZero m] (Y : Rows n h) (c : Bool) : Finset (TorusVertex m n) :=
  Finset.univ.filter fun x ↦ (x.2 - (Y.line c - ↑(2 * h))).val < 4 * h

theorem collars (m : ℕ) [NeZero m] :
    Disjoint (collar m Y false) (collar m Y true) := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ separate_rows (Y := Y) (y := x.2)
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2

/-- One tapered gap and its shoulder in a cell. -/
noncomputable def piece (p : Bool × I) : Piece (TorusVertex m n) where
  S := (slab σ Y p).sites \ gap h (slab σ Y p)
  B := gap h (slab σ Y p)
  separate := Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2

theorem piece_support (p : Bool × I) : (piece σ Y p).support = (slab σ Y p).sites :=
  Finset.sdiff_union_of_subset (fun _ hx ↦ (mem_gap.mp hx).1)

theorem piece_collar (p : Bool × I) : (piece σ Y p).support ⊆ collar m Y p.1 := by
  rw [piece_support]
  exact fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Box.mem_sites.mp hx).2⟩

variable [Fintype I]

/-- One list per cut. Its order is immaterial to disjointness. -/
noncomputable def side (c : Bool) : List (Piece (TorusVertex m n)) :=
  Finset.univ.toList.map fun i ↦ piece σ Y (c, i)

/-- The concatenated layer, with the first cut listed first. -/
noncomputable def both := side σ Y false ++ side σ Y true

theorem side_collar (c : Bool) : ∀ i ∈ side σ Y c, i.support ⊆ collar m Y c := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact piece_collar σ Y (c, j)

theorem mem_both {i : Piece (TorusVertex m n)} :
    i ∈ both σ Y ↔ ∃ p, piece σ Y p = i := by
  simp only [both, side, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨(false, j), hj⟩
    · exact ⟨(true, j), hj⟩
  · rintro ⟨⟨c, j⟩, hj⟩
    cases c
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨j, hj⟩

theorem independent_pieces :
    (both σ Y).Pairwise (fun i j ↦ Disjoint i.support j.support) := by
  have hs (c : Bool) : (side σ Y c).Pairwise (fun i j ↦ Disjoint i.support j.support) := by
    rw [side, List.pairwise_map]
    refine (Finset.nodup_toList Finset.univ).imp fun {i j} hij ↦ ?_
    rw [piece_support, piece_support]
    exact slabs_disjoint σ Y (fun e ↦ hij (Prod.mk.inj e).2)
  refine List.pairwise_append.mpr ⟨hs _, hs _, ?_⟩
  intro i hi j hj
  exact (collars Y m).mono (side_collar σ Y _ _ hi) (side_collar σ Y _ _ hj)

end TNLean.PEPS.TorusPreparation
