/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second and fourth moments for sampling without replacement

Deleting a fixed number of indices makes the moments recursive. In a
product of sums, single out the index used by the first factor. It cannot
be deleted. This gives the second and fourth centered moments using only
three scalar recursions. Polarization transfers the result to the norm
of a complex sum.

These are project lemmas for the spin-wave estimates.
-/

@[expose] public section

noncomputable section

namespace Nat

variable {n k : ℕ}

/-- Coefficient of the sum of squared deviations in the unnormalized
second moment over all size-`k` samples of an `n`-element population. -/
def subsetVarianceCoeff (n k : ℕ) : ℝ :=
  ((n - 1).choose k : ℝ) - (n - 2).choose k

/-- For a nonempty sample and at least two sites this counts samples
containing one designated site and omitting a second. -/
theorem subsetVarianceCoeff_eq_choose (hn : 2 ≤ n) (hk : 0 < k) :
    subsetVarianceCoeff n k = (n - 2).choose (k - 1) := by
  unfold subsetVarianceCoeff
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain _ | k := k
  · omega
  rw [show 2 + a - 1 = (2 + a - 2).succ by omega, Nat.choose_succ_succ, Nat.cast_add,
    add_sub_cancel_right, Nat.succ_sub_one]

theorem subsetVarianceCoeff_nonneg (n k : ℕ) : 0 ≤ subsetVarianceCoeff n k := by
  rcases k.eq_zero_or_pos with h | h
  · simp [h, subsetVarianceCoeff]
  by_cases hn : 2 ≤ n
  · rw [subsetVarianceCoeff_eq_choose hn h]
    exact cast_nonneg _
  simp [subsetVarianceCoeff, show n - 1 = n - 2 by omega]

end Nat

namespace Finset

variable {V : Type*} {D : Finset V}

section Real

variable [DecidableEq V]

private theorem sum_survivors (D : Finset V) (k : ℕ) (x : V → ℝ) (f : ℝ → ℝ) :
    ∑ S ∈ D.powersetCard k, (∑ i ∈ D \ S, x i) * f (∑ i ∈ D \ S, x i) =
      ∑ i ∈ D, x i * ∑ S ∈ (D.erase i).powersetCard k,
        f (x i + ∑ j ∈ D.erase i \ S, x j) := by
  have he (i : V) : (D.powersetCard k).filter (fun S ↦ i ∉ S) =
      (D.erase i).powersetCard k := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_erase, and_assoc, and_comm]
  conv_lhs =>
    arg 2; ext S
    rw [sum_mul, show D \ S = D.filter fun i ↦ i ∉ S by ext; simp, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_filter, he, mul_sum]
  refine sum_congr rfl fun S hs ↦ ?_
  have hn : i ∉ S := fun h ↦ notMem_erase _ _ ((mem_powersetCard.mp hs).1 h)
  rw [← show insert i (D.erase i \ S) = D.filter (fun j ↦ j ∉ S) by
    ext j
    by_cases h : j = i <;> simp [h, hi, hn]]
  rw [sum_insert (by simp)]

private theorem sum_survivors_linear (D : Finset V) (k : ℕ) (x : V → ℝ) :
    ∑ S ∈ D.powersetCard k, ∑ i ∈ D \ S, x i =
      ((D.card - 1).choose k : ℝ) * ∑ i ∈ D, x i := by
  have h := sum_survivors D k x (fun _ ↦ 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_powersetCard] at h
  rw [h, mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [card_erase_of_mem hi, mul_comm]

private theorem sum_survivors_sq (D : Finset V) (k : ℕ) (x : V → ℝ) :
    let c (j : ℕ) := ((D.card - j).choose k : ℝ)
    ∑ S ∈ D.powersetCard k, (∑ i ∈ D \ S, x i) ^ 2 =
      (c 1 - c 2) * (∑ i ∈ D, x i ^ 2) + c 2 * (∑ i ∈ D, x i) ^ 2 := by
  let c (j : ℕ) := ((D.card - j).choose k : ℝ)
  calc
    _ = ∑ i ∈ D, x i * ∑ S ∈ (D.erase i).powersetCard k,
        (x i + ∑ j ∈ D.erase i \ S, x j) := by
      simpa only [sq, id_eq] using sum_survivors D k x id
    _ = ∑ i ∈ D, ((c 1 - c 2) * x i ^ 2 + c 2 * (∑ j ∈ D, x j) * x i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard, sum_survivors_linear,
        card_erase_of_mem hi, Nat.sub_sub, eq_sub_of_add_eq (sum_erase_add D x hi)]
      unfold c
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      ring


private theorem sum_survivors_cube (D : Finset V) (k : ℕ) (x : V → ℝ) :
    let c (j : ℕ) := ((D.card - j).choose k : ℝ)
    ∑ S ∈ D.powersetCard k, (∑ i ∈ D \ S, x i) ^ 3 =
      (c 1 - 3 * c 2 + 2 * c 3) * (∑ i ∈ D, x i ^ 3) +
      3 * (c 2 - c 3) * (∑ i ∈ D, x i) * (∑ i ∈ D, x i ^ 2) +
      c 3 * (∑ i ∈ D, x i) ^ 3 := by
  let c (j : ℕ) := ((D.card - j).choose k : ℝ)
  calc
    _ = ∑ i ∈ D, x i * ∑ S ∈ (D.erase i).powersetCard k,
        (x i + ∑ j ∈ D.erase i \ S, x j) ^ 2 := by
      simpa only [show ∀ a : ℝ, a ^ 3 = a * a ^ 2 from fun a ↦ by ring] using
        sum_survivors D k x (fun u ↦ u ^ 2)
    _ = ∑ i ∈ D, ((c 1 - 3 * c 2 + 2 * c 3) * x i ^ 3 +
        2 * (c 2 - c 3) * (∑ j ∈ D, x j) * x i ^ 2 +
        ((c 2 - c 3) * (∑ j ∈ D, x j ^ 2) + c 3 * (∑ j ∈ D, x j) ^ 2) * x i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      conv_lhs =>
        rhs; arg 2; ext S
        rw [add_sq]
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard,
        ← mul_sum, sum_survivors_linear, sum_survivors_sq, card_erase_of_mem hi]
      simp only [Nat.sub_sub]
      rw [eq_sub_of_add_eq (sum_erase_add D x hi),
        eq_sub_of_add_eq (sum_erase_add D (fun j ↦ x j ^ 2) hi)]
      unfold c
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      ring

private theorem sum_survivors_fourth (D : Finset V) (k : ℕ) {x : V → ℝ}
    (hx : ∑ i ∈ D, x i = 0) :
    let c (j : ℕ) := ((D.card - j).choose k : ℝ)
    let b := c 2 - 2 * c 3 + c 4
    ∑ S ∈ D.powersetCard k, (∑ i ∈ D \ S, x i) ^ 4 =
      (c 1 - c 2 - 6 * b) * (∑ i ∈ D, x i ^ 4) +
      3 * b * (∑ i ∈ D, x i ^ 2) ^ 2 := by
  let c (j : ℕ) := ((D.card - j).choose k : ℝ)
  let b := c 2 - 2 * c 3 + c 4
  calc
    _ = ∑ i ∈ D, x i * ∑ S ∈ (D.erase i).powersetCard k,
        (x i + ∑ j ∈ D.erase i \ S, x j) ^ 3 := by
      simpa only [show ∀ a : ℝ, a ^ 4 = a * a ^ 3 from fun a ↦ by ring] using
        sum_survivors D k x (fun u ↦ u ^ 3)
    _ = ∑ i ∈ D, ((c 1 - c 2 - 6 * b) * x i ^ 4 +
        3 * b * (∑ j ∈ D, x j ^ 2) * x i ^ 2 +
        (c 2 - 3 * c 3 + 2 * c 4) * (∑ j ∈ D, x j ^ 3) * x i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      conv_lhs =>
        rhs; arg 2; ext S
        rw [show ∀ a b : ℝ, (a + b) ^ 3 =
          a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 from fun a b ↦ by ring]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        card_powersetCard, ← mul_sum, ← mul_sum, sum_survivors_linear, sum_survivors_sq,
        sum_survivors_cube, card_erase_of_mem hi]
      simp only [Nat.sub_sub]
      rw [eq_sub_of_add_eq (sum_erase_add D x hi), hx,
        eq_sub_of_add_eq (sum_erase_add D (fun j ↦ x j ^ 2) hi),
        eq_sub_of_add_eq (sum_erase_add D (fun j ↦ x j ^ 3) hi)]
      unfold b c
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hx]
      ring

end Real

/-- The squared sum of a centered real sample without replacement. -/
theorem sum_powersetCard_sq_of_sum_eq_zero (D : Finset V) (k : ℕ) {x : V → ℝ}
    (hx : ∑ i ∈ D, x i = 0) :
    ∑ S ∈ D.powersetCard k, (∑ i ∈ S, x i) ^ 2 =
      Nat.subsetVarianceCoeff D.card k * ∑ i ∈ D, x i ^ 2 := by
  classical
  unfold Nat.subsetVarianceCoeff
  refine Eq.trans ?_ ((sum_survivors_sq D k x).trans (by simp [hx]))
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_sdiff_eq_sub (mem_powersetCard.mp hS).1, hx, zero_sub, neg_sq]

/-- Exact centered fourth moment for a real sample without replacement. -/
theorem sum_powersetCard_pow_four_of_sum_eq_zero (D : Finset V) (k : ℕ) {x : V → ℝ}
    (hx : ∑ i ∈ D, x i = 0) :
    let c (j : ℕ) := ((D.card - j).choose k : ℝ)
    let b := c 2 - 2 * c 3 + c 4
    ∑ S ∈ D.powersetCard k, (∑ i ∈ S, x i) ^ 4 =
      (c 1 - c 2 - 6 * b) * (∑ i ∈ D, x i ^ 4) +
      3 * b * (∑ i ∈ D, x i ^ 2) ^ 2 := by
  classical
  refine Eq.trans ?_ (sum_survivors_fourth D k hx)
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_sdiff_eq_sub (mem_powersetCard.mp hS).1, hx, zero_sub, Even.neg_pow (by decide : Even 4)]


/-- Second moment of a complex sample, with arbitrary population size. -/
theorem sum_powersetCard_norm_sq_of_sum_eq_zero (D : Finset V) (k : ℕ) {z : V → ℂ}
    (hz : ∑ i ∈ D, z i = 0) :
    ∑ S ∈ D.powersetCard k, ‖∑ i ∈ S, z i‖ ^ 2 =
      Nat.subsetVarianceCoeff D.card k * ∑ i ∈ D, ‖z i‖ ^ 2 := by
  have hr := sum_powersetCard_sq_of_sum_eq_zero D k (x := fun i ↦ (z i).re)
    (by rw [← Complex.re_sum, hz, Complex.zero_re])
  have hi := sum_powersetCard_sq_of_sum_eq_zero D k (x := fun i ↦ (z i).im)
    (by rw [← Complex.im_sum, hz, Complex.zero_im])
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, Complex.re_sum,
    Complex.im_sum, sum_add_distrib, hr, hi, mul_add]

private theorem sum_polarization (s : Finset V) (z : V → ℂ) :
    6 * (∑ i ∈ s, ‖z i‖ ^ 4) =
      4 * (∑ i ∈ s, (z i).re ^ 4) + 4 * (∑ i ∈ s, (z i).im ^ 4) +
      (∑ i ∈ s, ((z i).re + (z i).im) ^ 4) + ∑ i ∈ s, ((z i).re - (z i).im) ^ 4 := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show ‖z i‖ ^ 4 = (‖z i‖ ^ 2) ^ 2 by ring, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- Exact fourth moment of the norm of a complex sample. The determinant
term is nonnegative and vanishes for a profile taking values on a line
through the origin. -/
theorem sum_powersetCard_norm_pow_four_of_sum_eq_zero (D : Finset V) (k : ℕ)
    {z : V → ℂ} (hz : ∑ i ∈ D, z i = 0) :
    let c (j : ℕ) := ((D.card - j).choose k : ℝ)
    let b := c 2 - 2 * c 3 + c 4
    let det := (∑ i ∈ D, (z i).re ^ 2) * (∑ i ∈ D, (z i).im ^ 2) -
      (∑ i ∈ D, (z i).re * (z i).im) ^ 2
    ∑ S ∈ D.powersetCard k, ‖∑ i ∈ S, z i‖ ^ 4 =
      (c 1 - c 2 - 6 * b) * (∑ i ∈ D, ‖z i‖ ^ 4) +
      b * (3 * (∑ i ∈ D, ‖z i‖ ^ 2) ^ 2 - 4 * det) := by
  have hr : ∑ i ∈ D, (z i).re = 0 := by rw [← Complex.re_sum, hz, Complex.zero_re]
  have hi : ∑ i ∈ D, (z i).im = 0 := by rw [← Complex.im_sum, hz, Complex.zero_im]
  have h := sum_polarization (D.powersetCard k) (fun S ↦ ∑ i ∈ S, z i)
  simp only [Complex.re_sum, Complex.im_sum, ← sum_add_distrib, ← sum_sub_distrib] at h
  rw [sum_powersetCard_pow_four_of_sum_eq_zero D k hr,
    sum_powersetCard_pow_four_of_sum_eq_zero D k hi,
    sum_powersetCard_pow_four_of_sum_eq_zero D k
      (x := fun i ↦ (z i).re + (z i).im) (by rw [sum_add_distrib, hr, hi, zero_add]),
    sum_powersetCard_pow_four_of_sum_eq_zero D k
      (x := fun i ↦ (z i).re - (z i).im) (by rw [sum_sub_distrib, hr, hi, sub_zero])] at h
  have ha : (∑ i ∈ D, ((z i).re + (z i).im) ^ 2) = (∑ i ∈ D, ‖z i‖ ^ 2) +
      2 * ∑ i ∈ D, (z i).re * (z i).im := by
    simp only [mul_sum, ← sum_add_distrib, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact sum_congr rfl fun i _ ↦ by ring
  have hs : (∑ i ∈ D, ((z i).re - (z i).im) ^ 2) = (∑ i ∈ D, ‖z i‖ ^ 2) -
      2 * ∑ i ∈ D, (z i).re * (z i).im := by
    simp only [mul_sum, ← sum_sub_distrib, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i ∈ D, ‖z i‖ ^ 2) =
      (∑ i ∈ D, (z i).re ^ 2) + ∑ i ∈ D, (z i).im ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, sum_add_distrib]
  rw [ha, hs, h2] at h
  dsimp only
  rw [h2]
  linear_combination h / 6 -
    ((((D.card - 1).choose k : ℝ) - (D.card - 2).choose k -
      6 * (((D.card - 2).choose k : ℝ) - 2 * (D.card - 3).choose k +
        (D.card - 4).choose k)) / 6) * sum_polarization D z

end Finset
