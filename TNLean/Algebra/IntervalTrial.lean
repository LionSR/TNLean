/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ContractionTest
public import TNLean.Algebra.RealFormAverage

/-!
# Scalar tests on rectangular arrays of translated profiles

Each row is an interval of consecutive entries of a pair profile.
Compressing the rows by a real weight reduces the problem to four
scalar moments. The tests below are for a cubic upper bound, keeping
the two length parameters independent.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

open scoped ComplexOrder MatrixOrder

/-- A trial vanishing at collision and invariant under reflection. -/
def Symmetric (N : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ i ≤ N, f (N - i) = f i

/-- Restricted pair profile with one site fixed outside the window. -/
def row (L d : ℕ) (f : ℕ → ℝ) (i : Fin d) (j : Fin L) : ℝ :=
  f (i.val + 1 + j.val)

/-- Normalizing mass including the boundary contribution. -/
def mass (L d : ℕ) (f : ℕ → ℝ) : ℝ :=
  L * (∑ i : Fin (L + d), f i.val ^ 2) + ∑ i, ∑ j, row L d f i j ^ 2

/-- Positive mass as soon as the nearest-neighbour amplitude is nonzero. -/
theorem mass_pos (hL : 0 < L) (hN : 2 ≤ L + d) {f : ℕ → ℝ} (hf : 0 < f 1) :
    0 < mass L d f := by
  refine add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hL) ?_)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨1, hN⟩, mem_univ _, pow_pos hf 2⟩

/-- Weighted combination of the interval rows. -/
def mix (L : ℕ) (f : ℕ → ℝ) (b : Fin d → ℝ) (j : Fin L) : ℝ :=
  ∑ i, b i * row L d f i j

/-- The two moment inequalities after clearing the denominators
of the proposed cubic upper bound. -/
def Passes (L d : ℕ) (f : ℕ → ℝ) (b : Fin d → ℝ) : Prop :=
  let n := (L : ℝ) + d
  let A := ∑ i, b i ^ 2
  let g := mix L f b
  0 < A ∧ 0 < mass L d f ∧
    (n ^ 2 - (L : ℝ) ^ 2) *
      (2 * n ^ 2 * L * (∑ j, g j ^ 2) + (L : ℝ) ^ 3 * mass L d f * A) <
        2 * n ^ 4 * (∑ j, g j) ^ 2

/-- Eliminate the unknown positive contraction by a weighted Cauchy
bound followed by a difference of rank-one forms. -/
theorem Passes.lt_cubic {f : ℕ → ℝ} {b : Fin d → ℝ}
    {X : Matrix (Fin L) (Fin L) ℂ} {δ : ℝ} (h : Passes L d f b)
    (hl : 0 < L) (hd : 0 < d) (hp : 0 ≤ X) (hu : X ≤ 1)
    (hr : 2 * L * (∑ i, X.realForm (row L d f i)) ≤
      (X.realForm (fun _ ↦ 1) - δ) * mass L d f) :
    δ < (L : ℝ) ^ 3 / ((L : ℝ) + d) ^ 2 := by
  obtain ⟨ha, hm, he⟩ := h
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hD : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine Matrix.realForm_const_lt_of_profile hp hu (mix L f b) (a := mass L d f * ∑ i, b i ^ 2)
    (b := 2 * L) (by positivity) ?_ (mul_pos hm ha) (by positivity) ?_ ?_
  · rw [Fintype.card_fin, div_lt_iff₀ (by positivity)]
    calc
      _ = (L : ℝ) * L ^ 2 := by ring
      _ < _ := by gcongr; exact lt_add_of_pos_right _ hD
  · rw [Fintype.card_fin]
    field_simp
    linarith only [he]
  have hx := Matrix.realForm_weighted_le hp (row L d f) b ha
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * (L : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hr ha.le]

end IntervalTrial
