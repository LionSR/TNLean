/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Testing a complex operator on real amplitudes

The trace pairing of a positive contraction against the difference
of two rank-one projectors admits a sharp upper bound by polarization.
A free positive scale lets us estimate the resulting rank-one term
without computing an eigenvalue.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

/-- Real part of the quadratic form on a real vector. -/
def realForm (A : Matrix ι ι ℂ) (f : ι → ℝ) : ℝ :=
  (star (fun i ↦ (f i : ℂ)) ⬝ᵥ A *ᵥ (fun i ↦ (f i : ℂ))).re

theorem realForm_rows (A : Matrix ι ι ℂ) (f : ι → ℝ) :
    A.realForm f = ∑ i, f i * ((A *ᵥ (fun j ↦ (f j : ℂ))) i).re := by
  simp only [realForm, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul]

theorem realForm_eq_sum (A : Matrix ι ι ℂ) (f : ι → ℝ) :
    A.realForm f = ∑ i, ∑ j, f i * f j * (A i j).re := by
  rw [realForm_rows]
  simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem realForm_add (A B : Matrix ι ι ℂ) (f : ι → ℝ) :
    (A + B).realForm f = A.realForm f + B.realForm f := by
  rw [realForm, add_mulVec, dotProduct_add, Complex.add_re, realForm, realForm]

theorem realForm_sub (A B : Matrix ι ι ℂ) (f : ι → ℝ) :
    (A - B).realForm f = A.realForm f - B.realForm f := by
  rw [realForm, sub_mulVec, dotProduct_sub, Complex.sub_re, realForm, realForm]

theorem realForm_sum {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℂ) (f : ι → ℝ) :
    (∑ a ∈ s, A a).realForm f = ∑ a ∈ s, (A a).realForm f := by
  simp only [realForm, sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem realForm_smul (r : ℝ) (A : Matrix ι ι ℂ) (f : ι → ℝ) :
    (r • A).realForm f = r * A.realForm f := by
  rw [realForm, smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul, realForm]

theorem realForm_one [DecidableEq ι] (f : ι → ℝ) :
    (1 : Matrix ι ι ℂ).realForm f = ∑ i, f i ^ 2 := by
  simp only [realForm_rows, one_mulVec, Complex.ofReal_re, sq]

theorem realForm_nonneg (h : 0 ≤ A) (f : ι → ℝ) : 0 ≤ A.realForm f :=
  (Complex.nonneg_iff.mp ((nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg _)).1

theorem realForm_mono (h : A ≤ B) (f : ι → ℝ) : A.realForm f ≤ B.realForm f := by
  have hb := realForm_nonneg (sub_nonneg.mpr h) f
  rwa [realForm_sub, sub_nonneg] at hb

/-- Polarization with a free scale. Applied to a difference of
rank-one states this retains only the positive direction. -/
theorem realForm_sub_le [DecidableEq ι] (hp : 0 ≤ A) (hu : A ≤ 1) (f g : ι → ℝ) (r : ℝ) :
    4 * r * (A.realForm f - A.realForm g) ≤
      ∑ i, ((f i + g i) ^ 2 + 2 * r * (f i ^ 2 - g i ^ 2) + r ^ 2 * (f i - g i) ^ 2) := by
  let p (i : ι) := f i + g i + r * (f i - g i)
  let q (i : ι) := f i + g i - r * (f i - g i)
  calc
    _ = A.realForm p - A.realForm q := by
      simp only [realForm_eq_sum, ← sum_sub_distrib, mul_sum, p, q]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 : Matrix ι ι ℂ).realForm p :=
      (sub_le_self _ (realForm_nonneg hp q)).trans (realForm_mono hu p)
    _ = _ := by
      rw [realForm_one]
      exact sum_congr rfl fun _ _ ↦ by unfold p; ring

end Matrix
