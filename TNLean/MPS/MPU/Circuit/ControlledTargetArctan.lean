/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Finset.Range
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Geometric convergence of the reduced arctangent series

The half-angle change of argument brings the Taylor expansion within
the interval of radius one half. Summing a geometric majorant gives
an explicit uniform error bound. Reciprocal range reduction extends
the bound to the real line.

Source: the angle calculation in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open scoped BigOperators

namespace MPUCircuit

/-- The half-angle change of argument for arctangent. -/
noncomputable def arctanReducedArgument (x : ℝ) : ℝ :=
  x / (1 + Real.sqrt (1 + x ^ 2))

/-- The reduced argument has modulus at most one half on the unit interval. -/
theorem norm_arctanReducedArgument_le (x : ℝ) (hx : ‖x‖ ≤ 1) :
    ‖arctanReducedArgument x‖ ≤ 1 / 2 := by
  have hs : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    simpa only [Real.sqrt_one] using
      (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by linarith [sq_nonneg x]))
  have hd : 0 < 1 + Real.sqrt (1 + x ^ 2) := by linarith
  rw [arctanReducedArgument, norm_div, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
  linarith

/-- On the unit interval arctangent equals twice the arctangent of the
reduced argument. -/
theorem arctan_eq_two_mul_arctanReducedArgument (x : ℝ) (hx : ‖x‖ ≤ 1) :
    Real.arctan x = 2 * Real.arctan (arctanReducedArgument x) := by
  let s := Real.sqrt (1 + x ^ 2)
  let r := arctanReducedArgument x
  have hs : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 0 < 1 + s := by dsimp [s]; positivity
  have hnorm := norm_arctanReducedArgument_le x hx
  change ‖r‖ ≤ 1 / 2 at hnorm
  have hr : r * r < 1 := by
    rw [Real.norm_eq_abs, abs_le] at hnorm
    linarith [mul_nonneg (show 0 ≤ r + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - r by linarith)]
  have heq : (r + r) / (1 - r * r) = x := by
    apply (div_eq_iff (by linarith : 1 - r * r ≠ 0)).2
    change x / (1 + s) + x / (1 + s) = x * (1 - x / (1 + s) * (x / (1 + s)))
    field_simp
    linear_combination -x * hs
  rw [two_mul, Real.arctan_add hr, heq]

/-- The `n`-th term of the power series of the arctangent at `r`. -/
noncomputable def arctanTerm (r : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * r ^ (2 * n + 1) / ↑(2 * n + 1)

private theorem norm_arctanTerm_le (r : ℝ) (hr : ‖r‖ ≤ 1 / 2) (n : ℕ) :
    ‖arctanTerm r n‖ ≤ (1 / 2 : ℝ) ^ (2 * n + 1) := by
  have hd : 1 ≤ (↑(2 * n + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  simp only [arctanTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (show 0 ≤ (↑(2 * n + 1) : ℝ) by positivity)]
  exact (div_le_self (by positivity) hd).trans
    (pow_le_pow_left₀ (norm_nonneg r) hr _)

private theorem arctan_tail_geometric (r : ℝ) (hr : ‖r‖ ≤ 1 / 2) (N : ℕ) :
    ‖∑' n : ℕ, arctanTerm r (n + N)‖ ≤ (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  let a := (1 / 2 : ℝ) ^ (2 * N + 1)
  have hmajor (n : ℕ) : ‖arctanTerm r (n + N)‖ ≤ a * (1 / 4 : ℝ) ^ n := by
    refine (norm_arctanTerm_le r hr _).trans_eq ?_
    have he : 2 * (n + N) + 1 = (2 * N + 1) + 2 * n := by omega
    rw [he, pow_add, pow_mul]
    norm_num [a]
  have hsum : Summable (fun n : ℕ ↦ ‖arctanTerm r (n + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmajor (hgeom.mul_left a)
  calc
    ‖∑' n : ℕ, arctanTerm r (n + N)‖ ≤ ∑' n : ℕ, ‖arctanTerm r (n + N)‖ :=
      norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, a * (1 / 4 : ℝ) ^ n :=
      hsum.tsum_le_tsum hmajor (hgeom.mul_left a)
    _ = (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
      dsimp [a]
      rw [pow_succ, pow_mul]
      norm_num
      ring

/-- The first `N` terms of the reduced arctangent series, multiplied by two. -/
noncomputable def arctanReducedSeries (x : ℝ) (N : ℕ) : ℝ :=
  2 * ∑ n ∈ Finset.range N, arctanTerm (arctanReducedArgument x) n


/-- Horner evaluation with multiplier `-t` of `n` consecutive arctangent
coefficients starting at `k`. -/
noncomputable def arctanHorner (t : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / (↑(2 * k + 1) : ℝ) - t * arctanHorner t (k + 1) n

private theorem arctanHorner_eq_sum (t : ℝ) (k n : ℕ) :
    arctanHorner t k n = ∑ i ∈ Finset.range n, (-t) ^ i / (↑(2 * (k + i) + 1) : ℝ) := by
  induction n generalizing k with
  | zero => norm_num [arctanHorner]
  | succ n ih =>
    rw [arctanHorner, ih, Finset.sum_range_succ']
    rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum, add_comm]
    simp only [add_zero, pow_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', mul_div_assoc]
    congr 3
    omega

/-- The truncated series is the reduced argument times the Horner
polynomial at its square, with an overall factor of two. -/
theorem arctanReducedSeries_eq_horner (x : ℝ) (n : ℕ) :
    arctanReducedSeries x n =
      2 * arctanReducedArgument x *
      arctanHorner (arctanReducedArgument x ^ 2) 0 n := by
  let r := arctanReducedArgument x
  rw [arctanReducedSeries, arctanHorner_eq_sum, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [arctanTerm, zero_add]
  rw [neg_pow, pow_succ, pow_mul, mul_div_assoc]
  ring

/-- Every intermediate value of the exact Horner computation has bounded
magnitude when the reduced argument has magnitude at most one half. -/
theorem norm_arctanHorner_le (t : ℝ) (ht : ‖t‖ ≤ 1 / 4) (k n : ℕ) :
    ‖arctanHorner t k n‖ ≤ 4 / 3 := by
  induction n generalizing k with
  | zero => norm_num [arctanHorner]
  | succ n ih =>
    have hc : ‖1 / (↑(2 * k + 1) : ℝ)‖ ≤ 1 := by
      have hden : 1 ≤ (↑(2 * k + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self zero_le_one hden
    rw [arctanHorner]
    calc
      _ ≤ ‖1 / (↑(2 * k + 1) : ℝ)‖ + ‖t * arctanHorner t (k + 1) n‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (1 / 4 : ℝ) * (4 / 3) := by
        rw [norm_mul]
        gcongr
        exact ih (k + 1)
      _ = _ := by norm_num

/-- On the unit interval the error after `N` terms is at most
`(4 / 3) * (1 / 4)^N`. -/
theorem norm_arctan_sub_arctanReducedSeries_le (x : ℝ) (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖Real.arctan x - arctanReducedSeries x N‖ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
  let r := arctanReducedArgument x
  have hnorm : ‖r‖ ≤ 1 / 2 := norm_arctanReducedArgument_le x hx
  have hh : HasSum (arctanTerm r) (Real.arctan r) :=
    Real.hasSum_arctan (lt_of_le_of_lt hnorm (by norm_num))
  rw [arctan_eq_two_mul_arctanReducedArgument x hx]
  change ‖2 * Real.arctan r - 2 * ∑ n ∈ Finset.range N, arctanTerm r n‖ ≤ _
  rw [← mul_sub, ← hh.tsum_eq, ← hh.summable.sum_add_tsum_nat_add N,
    add_sub_cancel_left, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ 2 * ((2 / 3 : ℝ) * (1 / 4 : ℝ) ^ N) := by
      gcongr
      exact arctan_tail_geometric r hnorm N
    _ = _ := by ring

/-- Use a reciprocal to bring an argument outside the unit interval
into the domain of the reduced series. -/
noncomputable def arctanSeries (x : ℝ) (N : ℕ) : ℝ :=
  if ‖x‖ ≤ 1 then arctanReducedSeries x N
  else (if 0 < x then Real.pi / 2 else -(Real.pi / 2)) - arctanReducedSeries x⁻¹ N

/-- Reciprocal range reduction preserves the same error bound for arbitrary
real arguments. -/
theorem norm_arctan_sub_arctanSeries_le (x : ℝ) (N : ℕ) :
    ‖Real.arctan x - arctanSeries x N‖ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [arctanSeries, ite_eq_left hx]
    exact norm_arctan_sub_arctanReducedSeries_le x hx N
  · have hinv : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one_iff₀]
      exact Or.inr (lt_of_not_ge hx).le
    rw [arctanSeries, ite_eq_right hx]
    have h : Real.arctan x⁻¹ =
        (if 0 < x then Real.pi / 2 else -(Real.pi / 2)) - Real.arctan x := by
      by_cases hpos : 0 < x
      · rw [ite_eq_left hpos, Real.arctan_inv_of_pos hpos]
      · have hne : x ≠ 0 := by rintro rfl; simp at hx
        have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        rw [ite_eq_right hpos, Real.arctan_inv_of_neg hneg]
    have heq : Real.arctan x -
        ((if 0 < x then Real.pi / 2 else -(Real.pi / 2)) - arctanReducedSeries x⁻¹ N) =
        -(Real.arctan x⁻¹ - arctanReducedSeries x⁻¹ N) := by
      rw [h]
      ring
    rw [heq, norm_neg]
    exact norm_arctan_sub_arctanReducedSeries_le x⁻¹ hinv N

end MPUCircuit
