/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.TorusCommutation

/-!
# From one nonempty square to every large rectangle

Suppose the translates of a fixed orthogonal projection commute on a reference
square, the joint space on that square is nonempty, and no large square has a
degenerate joint space. Every large rectangle then has exactly one joint line.
In particular the argument handles prime side lengths and unrelated aspect ratios.

The rank bound descends from a common square multiple. Existence propagates
first horizontally and then vertically by joining and closing cylinders.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.CommutingTorus

variable {m n k r N B : ℕ} [NeZero m] [NeZero n] [NeZero k] [NeZero N]
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}

/-- The joint projection has rank one at all large rectangular periods. -/
structure SimpleTori (B : ℕ) (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) :
    Prop where
  large : 2 * r ≤ B
  compatible : ∀ (m n : ℕ) [NeZero m] [NeZero n] (hm : B ≤ m) (hn : B ≤ n),
    Compatible (translates (show r ≤ m by omega) (show r ≤ n by omega) P)
  rank : ∀ (m n : ℕ) [NeZero m] [NeZero n] (hm : B ≤ m) (hn : B ≤ n),
    (joint (translates (show r ≤ m by omega) (show r ≤ n by omega) P)).rank = 1

private theorem descend_width {hm : r ≤ m} {hn : r ≤ n} {hk : r ≤ k * m}
    (hx : 2 * r ≤ m) (h : Compatible (translates hm hn P))
    (h' : Compatible (translates hk hn P)) (hr : (joint (translates hk hn P)).rank ≤ 1) :
    (joint (translates hm hn P)).rank ≤ 1 := by
  rw [translates_eq_ring] at h h' hr ⊢
  exact (joined_ringTests hm hk hx _).rank_le_one h h' hr

/-- Every rectangle repeats to a square. A second line on the rectangle would
force a second line on that square. -/
theorem rank_le_one_of_squares (hB : 2 * r ≤ B)
    (hc : ∀ (i j : ℕ) [NeZero i] [NeZero j] (hi : B ≤ i) (hj : B ≤ j),
      Compatible (translates (show r ≤ i by omega) (show r ≤ j by omega) P))
    (hs : ∀ (i : ℕ) [NeZero i] (hi : B ≤ i),
      (joint (translates (show r ≤ i by omega) (show r ≤ i by omega) P)).rank ≤ 1)
    (hm : B ≤ m) (hn : B ≤ n) :
    (joint (translates (show r ≤ m by omega) (show r ≤ n by omega) P)).rank ≤ 1 := by
  have heq {i j : ℕ} [NeZero i] [NeZero j] (hi : B ≤ i) (hj : B ≤ j) (h : i = j) :
      (joint (translates (show r ≤ i by omega) (show r ≤ j by omega) P)).rank ≤ 1 := by
    subst j
    exact hs i hi
  have hm' := hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos n))
  have hn' := hn.trans (Nat.le_mul_of_pos_left n (NeZero.pos m))
  apply descend_width (hB.trans hm) (hc _ _ hm hn) (hc _ _ hm' hn)
  rw [← rank_swapAxes_joint (hc _ _ hm' hn)]
  apply descend_width (hB.trans hn) (hc _ _ hm' hn).swapAxes (hc _ _ hm' hn').swapAxes
  rw [rank_swapAxes_joint (hc _ _ hm' hn')]
  exact heq hm' hn' (Nat.mul_comm n m)

private theorem all_widths (hB : 2 * r ≤ B)
    {hn : r ≤ n}
    (hc : ∀ (i : ℕ) [NeZero i] (hi : B ≤ i),
      Compatible (translates (show r ≤ i by omega) hn P))
    (hr : ∀ (i : ℕ) [NeZero i] (hi : B ≤ i),
      (joint (translates (show r ≤ i by omega) hn P)).rank ≤ 1)
    (hN : B ≤ N) (hseed : joint (translates (show r ≤ N by omega) hn P) ≠ 0)
    (hm : B ≤ m) :
    (joint (translates (show r ≤ m by omega) hn P)).rank = 1 := by
  simp only [translates_eq_ring] at hc hr hseed ⊢
  exact all_periods_of_one hB hc hr hN hseed hm

/-- It suffices to test uniqueness on squares. Only one of the large squares is
assumed to have a nonzero joint space. -/
theorem simpleTori_of_squares [Nonempty α] (hB : 2 * r ≤ B)
    (hp : IsStarProjection P) (hN : B ≤ N)
    (hc : ∀ x y, Commute (translates (show r ≤ N by omega) (show r ≤ N by omega) P x)
      (translates (show r ≤ N by omega) (show r ≤ N by omega) P y))
    (hseed : joint (translates (show r ≤ N by omega) (show r ≤ N by omega) P) ≠ 0)
    (hs : ∀ (i : ℕ) [NeZero i] (hi : B ≤ i),
      (joint (translates (show r ≤ i by omega) (show r ≤ i by omega) P)).rank ≤ 1) :
    SimpleTori B P := by
  have hall (i j : ℕ) [NeZero i] [NeZero j] (hi : B ≤ i) (hj : B ≤ j) :
      Compatible (translates (show r ≤ i by omega) (show r ≤ j by omega) P) :=
    compatible_translates hp (hB.trans hN) hc (hB.trans hi) (hB.trans hj)
  have hle (i j : ℕ) [NeZero i] [NeZero j] (hi : B ≤ i) (hj : B ≤ j) :=
    rank_le_one_of_squares hB hall hs hi hj
  refine ⟨hB, hall, ?_⟩
  intro i j _ _ hi hj
  have hrow := all_widths hB (fun a _ ha ↦ hall a N ha hN)
    (fun a _ ha ↦ hle a N ha hN) hN hseed hi
  rw [← rank_swapAxes_joint (hall i j hi hj)]
  apply all_widths hB (fun a _ ha ↦ (hall i a hi ha).swapAxes) _ hN _ hj
  · intro a _ ha
    rw [rank_swapAxes_joint (hall i a hi ha)]
    exact hle i a hi ha
  · intro hz
    rw [← rank_swapAxes_joint (hall i N hi hN), hz, Matrix.rank_zero] at hrow
    exact Nat.zero_ne_one hrow

/-- The rank and compatibility conditions are symmetric in the two axes. -/
theorem SimpleTori.swapAxes (h : SimpleTori B P) : SimpleTori B (swapAxes P) where
  large := h.large
  compatible i j _ _ hi hj := (h.compatible j i hj hi).swapAxes
  rank i j _ _ hi hj := (rank_swapAxes_joint (h.compatible j i hj hi)).trans
    (h.rank j i hj hi)

end TNLean.PEPS.CommutingTorus
