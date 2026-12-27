/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TNLean.PEPS.AreaLaw.WordRecord.Edit

/-!
# Cancellation in a column word

Encode each pair of inverse colours by the two signs of one generator.
Use a separate positive generator for each kind and direction of domino
endpoint. Deleting a neighbouring inverse pair preserves the reduced word
by `FreeGroup.reduce.Step.eq`. All endpoint letters survive in order.

An insertion at either end adds one letter to the reduced word or removes
its outermost letter. Consequently the distance between two reduced words
with a common unreduced middle is bounded by the lengths of the four ends.
-/

@[expose] public section

namespace WordRecord

open FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Generators occurring only with positive sign survive reduction in order. -/
theorem filter_reduce_eq (p : α → Bool) (x : List (α × Bool))
    (h : ∀ a, (a, false) ∈ x → p a = false) :
    (reduce x).filter (fun a ↦ p a.1) = x.filter (fun a ↦ p a.1) := by
  suffices ∀ {y}, Red x y → y.filter (fun a ↦ p a.1) = x.filter (fun a ↦ p a.1) from
    this reduce.red
  intro y hy
  induction hy with
  | refl => rfl
  | tail hxy hstep ih =>
    cases hstep with
    | @not l r a b =>
      have ha := h a ((Red.sublist hxy).subset (by cases b <;> simp))
      rw [← ih]
      simp [ha]

/-- Free reduction cannot increase the number of end edits. -/
theorem dist_reduce_le (x y : List (α × Bool)) :
    dist (reduce x) (reduce y) ≤ dist x y := by
  have left (a : α × Bool) (w : List (α × Bool)) :
      (graph _).Adj (reduce w) (reduce (a :: w)) := by
    rw [reduce.cons]
    cases reduce w with
    | nil => exact ⟨a, .inl rfl⟩
    | cons b z =>
      dsimp only
      split
      · exact ⟨b, .inr (.inr (.inl rfl))⟩
      · exact ⟨a, .inl rfl⟩
  have right (a : α × Bool) (w : List (α × Bool)) :
      (graph _).Adj (reduce w) (reduce (w ++ [a])) := by
    obtain ⟨g, b⟩ := a
    rw [← toWord_mk, ← toWord_mk, ← mul_mk, toWord_mul_mk_eq]
    split
    · rename_i h
      exact ⟨(g, !b), .inr (.inr (.inr (List.dropLast_append_getLast? _ h).symm))⟩
    · exact ⟨(g, b), .inr (.inl List.concat_eq_append)⟩
  let f : SimpleGraph.Hom (graph (α × Bool)) (graph (α × Bool)) :=
    ⟨reduce, by
      rintro u v ⟨a, rfl | rfl | rfl | rfl⟩
      · exact left a _
      · exact right a _
      · exact (left a _).symm
      · exact (right a _).symm⟩
  exact f.dist_le (reachable x y)

private theorem dist_middle_le {β : Type*} (x z y : List β) :
    dist z (x ++ z ++ y) ≤ x.length + y.length := by
  induction x with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add]
    induction y using List.reverseRecOn with
    | nil => simp
    | append_singleton y b ih =>
      rw [← List.append_assoc, List.length_append, List.length_singleton]
      have h : dist (z ++ y) (z ++ y ++ [b]) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr ⟨b, .inr (.inl rfl)⟩
      exact (dist_triangle _ (z ++ y) _).trans (Nat.add_le_add ih h.le)
  | cons a x ih =>
    rw [List.cons_append, List.cons_append, List.length_cons, Nat.succ_add]
    have h : dist (x ++ z ++ y) (a :: (x ++ z ++ y)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ⟨a, .inl rfl⟩
    exact (dist_triangle _ (x ++ z ++ y) _).trans (Nat.add_le_add ih h.le)

/-- Changing the top and bottom of a column costs at most the lengths
of the old and new ends, however far cancellation reaches into the middle. -/
theorem dist_reduce_append_append_le (x z y x' y' : List (α × Bool)) :
    dist (reduce (x ++ z ++ y)) (reduce (x' ++ z ++ y')) ≤
      x.length + y.length + x'.length + y'.length := by
  apply (dist_reduce_le _ _).trans
  apply (dist_triangle _ z _).trans
  rw [dist_comm _ z, add_assoc _ x'.length]
  exact Nat.add_le_add (dist_middle_le _ _ _) (dist_middle_le _ _ _)

end WordRecord
