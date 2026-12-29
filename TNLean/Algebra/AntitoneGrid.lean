/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interior grids for decreasing functions

A single integral traps a sum over the open unit interval up to two
explicit endpoint contributions. No continuity is required.
-/

@[expose] public section

open Finset

/-- Add the left or right endpoint of a decreasing function on the
unit interval to bracket its integral by rectangular quadrature. -/
theorem AntitoneOn.sum_interior_grid_bounds {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc 0 1)) {N : ℕ} (hN : 0 < N) :
    let S := ∑ i : Fin (N - 1), f (((i.val : ℝ) + 1) / N)
    S + f 1 ≤ N * ∫ x in (0 : ℝ)..1, f x ∧
      N * (∫ x in (0 : ℝ)..1, f x) ≤ S + f 0 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hg : AntitoneOn (fun x ↦ f (x / N)) (Set.Icc 0 (0 + (N : ℝ))) := by
    have hm : Set.MapsTo (fun x : ℝ ↦ x / N) (Set.Icc 0 (0 + (N : ℝ))) (Set.Icc 0 1) :=
      fun x hx ↦ ⟨div_nonneg hx.1 hn.le, (div_le_one hn).mpr (by simpa using hx.2)⟩
    exact fun _ hx _ hy h ↦ hf (hm hx) (hm hy) (div_le_div_of_nonneg_right h hn.le)
  have h := And.intro hg.sum_le_integral hg.integral_le_sum
  simp only [zero_add, intervalIntegral.integral_comp_div f hn.ne', zero_div, div_self hn.ne',
    smul_eq_mul] at h
  cases N with
  | zero => omega
  | succ n =>
    rw [sum_range_succ, sum_range_succ' (fun i ↦ f ((i : ℝ) / (n.succ : ℝ))) n] at h
    simp only [Nat.cast_zero, zero_div, Nat.cast_succ] at h
    dsimp only [Nat.succ_sub_one]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (((i : ℝ) + 1) / (n.succ : ℝ)))]
    simpa [Nat.cast_succ, div_self (show (n : ℝ) + 1 ≠ 0 by positivity)] using h
