/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.RealQuadraticForm

/-!
# Averaging trials for a positive semidefinite form

Compress a family of tests into a single weighted sum. The exact
difference in the Cauchy inequality is a sum of nonnegative forms.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {X : Matrix ι ι ℂ}

/-- Cauchy inequality for a weighted sum with an arbitrary complex
positive semidefinite form on real inputs. -/
theorem realForm_weighted_le (hX : 0 ≤ X) (f : κ → ι → ℝ) (b : κ → ℝ)
    (hb : 0 < ∑ i, b i ^ 2) :
    X.realForm (fun x ↦ ∑ i, b i * f i x) ≤ (∑ i, b i ^ 2) * ∑ i, X.realForm (f i) := by
  let a := ∑ i, b i ^ 2
  let g (x : ι) := ∑ i, b i * f i x
  let h (i : κ) (x : ι) := a * f i x - b i * g x
  have he (x y : ι) : ∑ i, h i x * h i y =
      a * (a * ∑ i, f i x * f i y) - a * (g x * g y) := by
    have hx (i : κ) : h i x * h i y =
        a ^ 2 * (f i x * f i y) - a * g x * (b i * f i y) -
          a * g y * (b i * f i x) + g x * g y * b i ^ 2 := by unfold h; ring
    simp only [hx, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold g a
    ring
  have hs (p : κ → ι → ℝ) :
      ∑ i, X.realForm (p i) =
        ∑ x, ∑ y, (∑ i, p i x * p i y) * (X x y).re := by
    simp only [realForm_eq_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have hu := sum_nonneg (s := univ) fun i _ ↦ realForm_nonneg hX (h i)
  change X.realForm g ≤ a * ∑ i, X.realForm (f i)
  apply le_of_mul_le_mul_left _ hb
  rw [← sub_nonneg]
  refine hu.trans_eq ?_
  rw [hs, hs]
  simp only [he, realForm_eq_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    simp only [← mul_sum]
    unfold a
    ring

end Matrix
