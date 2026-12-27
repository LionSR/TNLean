/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distance by edits at the ends of words

Each edge inserts or deletes one letter at either end. Every word can be
reduced to the empty word, so the natural-valued graph distance counts the
fewest edits between any two words.
-/

@[expose] public section

namespace WordRecord

/-- Single-letter insertions and deletions at either end of a word. -/
def graph (α : Type*) : SimpleGraph (List α) where
  Adj x y := ∃ a : α, y = a :: x ∨ y = x ++ [a] ∨ x = a :: y ∨ x = y ++ [a]
  symm.symm := by
    rintro x y ⟨a, h⟩
    exact ⟨a, by grind⟩
  loopless.irrefl := by
    rintro x ⟨a, h | h | h | h⟩ <;> simpa using congrArg List.length h

variable {α : Type*}

/-- Deleting from the left, then inserting from the left, connects any two words. -/
theorem reachable (x y : List α) : (graph α).Reachable x y := by
  have nil (z : List α) : (graph α).Reachable [] z := by
    induction z with
    | nil => exact .rfl
    | cons a z ih => exact ih.trans (SimpleGraph.Adj.reachable ⟨a, .inl rfl⟩)
  exact (nil x).symm.trans (nil y)

/-- The minimum number of end edits. -/
noncomputable abbrev dist (x y : List α) : ℕ := (graph α).dist x y

theorem dist_self (x : List α) : dist x x = 0 := SimpleGraph.dist_self

theorem dist_comm (x y : List α) : dist x y = dist y x := SimpleGraph.dist_comm

theorem dist_triangle (x y z : List α) : dist x z ≤ dist x y + dist y z :=
  (reachable x y).dist_triangle_left z

end WordRecord
