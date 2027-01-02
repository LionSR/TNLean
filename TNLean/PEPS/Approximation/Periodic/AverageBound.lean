/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import Mathlib.Algebra.BigOperators.Expect
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Keeping the average over the interior

The norm of the average error on the interior is sufficient.
An estimate on the average of the individual trace distances
would be stronger and is unnecessary.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace TNLean.PEPS.Approximation.Periodic

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

theorem traceNorm_sum_eq_card_mul (f : A → Matrix I I ℂ) :
    traceNorm (∑ i, f i) = Fintype.card A * traceNorm (𝔼 i, f i) := by
  rw [← card_smul_expect, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, traceNorm_smul,
    Complex.norm_natCast]

theorem traceNorm_expect_sub [Nonempty A] (f : A → Matrix I I ℂ) (ρ : Matrix I I ℂ) :
    traceNorm (∑ i, (f i - ρ)) = Fintype.card A * traceNorm ((𝔼 i, f i) - ρ) := by
  rw [traceNorm_sum_eq_card_mul, expect_sub_distrib, Fintype.expect_const]

theorem traceNorm_expect_le [Nonempty A] (f : A → Matrix I I ℂ) {δ : ℝ}
    (h : ∀ i, traceNorm (f i) ≤ δ) : traceNorm (𝔼 i, f i) ≤ δ := by
  have hpos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  rw [← traceNorm_sum_eq_card_mul]
  refine (traceNorm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ h i).trans ?_)
  simp

/-- Removing a small exceptional set costs at most twice its relative size.
The smaller average is taken before the trace norm. -/
theorem traceNorm_expect_subset [Nonempty A] [Nonempty B] (e : A ↪ B)
    (f : B → Matrix I I ℂ) (hf : ∀ i, traceNorm (f i) = 1)
    (ρ : Matrix I I ℂ) (hρ : traceNorm ρ = 1) :
    traceNorm ((𝔼 i, f i) - ρ) ≤ traceNorm ((𝔼 i, f (e i)) - ρ) +
      2 * (1 - (Fintype.card A : ℝ) / Fintype.card B) := by
  classical
  have hp : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hab := Fintype.card_le_of_injective e e.injective
  have h (i : B) : traceNorm (f i - ρ) ≤ 2 := by
    rw [sub_eq_add_neg]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_neg, hf, hρ, one_add_one_eq_two]
  apply le_of_mul_le_mul_left _ hp
  rw [← traceNorm_expect_sub, ← sum_add_sum_compl (univ.map e), sum_map]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_expect_sub (fun i ↦ f (e i))]
  refine (add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hab) (traceNorm_nonneg _))
    ((traceNorm_sum_le _ _).trans (sum_le_sum fun i _ ↦ h i))).trans ?_
  rw [sum_const, card_compl, card_map, card_univ, nsmul_eq_mul, Nat.cast_sub hab]
  field_simp
  linarith

end TNLean.PEPS.Approximation.Periodic
