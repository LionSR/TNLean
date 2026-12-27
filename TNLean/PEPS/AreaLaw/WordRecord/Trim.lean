/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Edit
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Induction

/-!
# Uniform trimming of both ends of a word

Remove between zero and `k - 1` letters at each end, counting the empty
word whenever the removals exhaust the word. Inserting a letter shifts
the square of choices by one row or column. The difference of the two
histograms telescopes to the two opposite sides of the square.
-/

@[expose] public section

open Finset

namespace WordRecord

variable {α : Type*}

private def trim (x : List α) (i j : ℕ) := (x.rdrop j).drop i

private theorem trim_cons (a : α) (x : List α) (i j : ℕ) :
    trim (a :: x) (i + 1) j = trim x i j := by
  simp only [trim, List.rdrop, List.drop_take, List.drop_succ_cons, List.length_cons]
  congr 1
  omega

private theorem dist_trim_le (x : List α) (i j : ℕ) : dist x (trim x i j) ≤ j + i := by
  have left (y : List α) (n : ℕ) : dist y (y.drop n) ≤ n := by
    induction y generalizing n with
    | nil => simp
    | cons a y ih =>
      cases n with
      | zero => exact (dist_self _).le
      | succ n =>
        rw [List.drop_succ_cons]
        have h : dist (a :: y) y = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr ⟨a, .inr (.inr (.inl rfl))⟩
        exact (dist_triangle _ y _).trans (by rw [h, add_comm]; exact Nat.succ_le_succ (ih n))
  have right : dist x (x.rdrop j) ≤ j := by
    induction x using List.reverseRecOn generalizing j with
    | nil => simp
    | append_singleton x a ih =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.rdrop_concat_succ]
        have h : dist (x ++ [a]) x = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr ⟨a, .inr (.inr (.inr rfl))⟩
        exact (dist_triangle _ x _).trans (by rw [h, add_comm]; exact Nat.succ_le_succ (ih j))
  exact (dist_triangle _ (x.rdrop j) _).trans (Nat.add_le_add right (left _ _))

variable {β : Type*} [DecidableEq β]

private def hits (f : ℕ → ℕ → β) (k : ℕ) (u : β) : ℕ :=
  ∑ i ∈ range k, ∑ j ∈ range k, if f i j = u then 1 else 0

private theorem hits_shift (s : Finset β) (f g : ℕ → ℕ → β)
    (h : ∀ i j, g (i + 1) j = f i j) (k : ℕ) :
    ∑ u ∈ s, |(hits f k u : ℝ) - hits g k u| ≤ 2 * k := by
  let row (u : β) (i : ℕ) : ℝ := ↑(∑ j ∈ range k, if g i j = u then 1 else (0 : ℕ))
  have hrow (i : ℕ) : ∑ u ∈ s, row u i ≤ k := by
    simp only [row, ← Nat.cast_sum, Nat.cast_le]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 (fun j _ ↦ ?_)).trans (by simp)
    rw [sum_ite_eq]
    split <;> simp
  have hsub (u : β) : (hits f k u : ℝ) - hits g k u = row u k - row u 0 := by
    rw [← sum_range_sub (row u) k, sum_sub_distrib]
    simp only [row, h, hits, Nat.cast_sum]
  simp_rw [hsub]
  refine (sum_le_sum (fun u _ ↦ abs_sub (row u k) (row u 0))).trans ?_
  have hpos (u : β) (i : ℕ) : 0 ≤ row u i := Nat.cast_nonneg _
  simp_rw [abs_of_nonneg (hpos _ _)]
  rw [sum_add_distrib, two_mul]
  exact add_le_add (hrow k) (hrow 0)

section

variable [DecidableEq α]

private theorem hits_adj_le (s : Finset (List α)) (k : ℕ) {x y : List α}
    (h : (graph α).Adj x y) :
    ∑ u ∈ s, |(hits (trim x) k u : ℝ) - hits (trim y) k u| ≤ 2 * k := by
  have left (a : α) (z : List α) := hits_shift s _ _ (trim_cons a z) k
  have right (a : α) (z : List α) :
      ∑ u ∈ s, |(hits (trim z) k u : ℝ) - hits (trim (z ++ [a])) k u| ≤ 2 * k := by
    have swap (w : List α) (u : List α) :
        hits (trim w) k u = hits (fun i j ↦ trim w j i) k u := sum_comm
    simp_rw [swap]
    apply hits_shift
    intro i j
    simp [trim]
  rcases h with ⟨a, rfl | rfl | rfl | rfl⟩
  · exact left a _
  · exact right a _
  · simp_rw [abs_sub_comm]
    exact left a _
  · simp_rw [abs_sub_comm]
    exact right a _

private theorem hits_dist_le (s : Finset (List α)) (k : ℕ) (x y : List α) :
    ∑ u ∈ s, |(hits (trim x) k u : ℝ) - hits (trim y) k u| ≤ 2 * k * dist x y := by
  obtain ⟨p, hp⟩ := (reachable x y).exists_walk_length_eq_dist
  rw [dist, ← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    refine (sum_le_sum (fun u _ ↦ abs_sub_le _ (hits (trim z) k u : ℝ) _)).trans ?_
    rw [sum_add_distrib, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add,
      mul_one, add_comm]
    exact add_le_add ih (hits_adj_le s k h)

private theorem dist_le_of_hits_ne_zero {x u : List α} {k : ℕ}
    (h : hits (trim x) k u ≠ 0) : dist x u ≤ 2 * (k - 1) := by
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero hi'
  have hu : trim x i j = u := by by_contra ht; simp [ht] at hj'
  rw [← hu]
  rw [mem_range] at hi hj
  exact (dist_trim_le x i j).trans (by omega)

end

/-- Uniform two-sided trimming gives integer histograms of mass `k²`. Words
at distance greater than `4(k - 1)` have disjoint supports. For positive
`k` the normalized histograms have total variation distance at most `dist x y / k`. -/
theorem exists_trim {X : Type*} [Finite X] (w : X → List α) (k : ℕ) :
    ∃ (T : Finset (List α)) (a : X → T → ℕ),
      (∀ x, ∑ t, a x t = k ^ 2) ∧
      (∀ x t, a x t ≠ 0 → dist (w x) t ≤ 2 * (k - 1)) ∧
      (∀ x y, ∑ t, |(a x t : ℝ) - a y t| ≤ 2 * (k : ℝ) * dist (w x) (w y)) := by
  classical
  let := Fintype.ofFinite X
  let s := univ.image fun p : X × Fin k × Fin k ↦ trim (w p.1) p.2.1 p.2.2
  have hs (x : X) (i j : ℕ) (hi : i ∈ range k) (hj : j ∈ range k) : trim (w x) i j ∈ s :=
    mem_image.mpr ⟨(x, ⟨i, mem_range.mp hi⟩, ⟨j, mem_range.mp hj⟩), mem_univ _, rfl⟩
  refine ⟨s, fun x t ↦ hits (trim (w x)) k t, ?_, ?_, ?_⟩
  · intro x
    rw [sum_coe_sort]
    unfold hits
    rw [sum_comm]
    refine (sum_congr rfl fun i hi ↦ ?_).trans (show ∑ _ ∈ range k, k = _ by simp [sq])
    rw [sum_comm]
    refine (sum_congr rfl fun j hj ↦ ?_).trans (show ∑ _ ∈ range k, 1 = _ by simp)
    rw [sum_ite_eq, ite_eq_left (hs x i j hi hj)]
  · exact fun _ _ h ↦ dist_le_of_hits_ne_zero h
  · intro x y
    rw [s.sum_coe_sort fun u ↦ |(hits (trim (w x)) k u : ℝ) - hits (trim (w y)) k u|]
    exact hits_dist_le s k (w x) (w y)

end WordRecord
