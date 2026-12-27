/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Trim
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration of a word under a weighted cut inequality

Apply the cut inequality first to the multiplicities of each trimmed
word. Some trimmed word must occur for a set of inputs of mass greater
than a third. Apply the same inequality to distance from that trimmed word.
The whole argument uses only first moments of end-edit distances.
-/

@[expose] public section

open Finset

namespace WordRecord

variable {α X : Type*} [Fintype X] {p : X → ℝ} {q : X → X → ℝ}

section

variable (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
  (hv : ∀ f : X → ℕ, ∑ x, ∑ y, p x * p y * |(f x : ℝ) - f y| ≤
    ∑ x, ∑ y, q x y * |(f x : ℝ) - f y|)

include hp h1 hv

/-- A set of mass `A` on which `f ≤ R` gives a lower bound
`2 A (E f - R)` on the mean absolute difference of two independent copies. -/
private theorem mass_mul_excess_le (f : X → ℕ) (R : ℕ) (m : X → ℝ)
    (hm : ∀ x, m x = 0 ∨ m x = 1 ∧ f x ≤ R) :
    2 * (∑ x, p x * m x) * ((∑ x, p x * f x) - R) ≤
      ∑ x, ∑ y, q x y * |(f x : ℝ) - f y| := by
  let g (x : X) := (f x : ℝ) - R
  have he : (∑ x, p x * f x) - R = ∑ x, p x * g x := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have hxy (x y : X) : m x * g y + m y * g x ≤ |(f x : ℝ) - f y| := by
    rcases hm x with hx | ⟨hx, hx'⟩ <;> rcases hm y with hy | ⟨hy, hy'⟩ <;>
      simp only [hx, hy, zero_mul, one_mul, zero_add, add_zero, g]
    · exact abs_nonneg _
    · exact (sub_le_sub_left (Nat.cast_le.mpr hy') _).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (sub_le_sub_left (Nat.cast_le.mpr hx') _).trans (le_abs_self _)
    · exact (add_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hy'))
        (sub_nonpos.mpr (Nat.cast_le.mpr hx'))).trans (abs_nonneg _)
  apply le_trans _ (hv f)
  rw [he, mul_assoc, two_mul, sum_mul_sum]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hxy x y) (mul_nonneg (hp x) (hp y)))
  ring

private theorem exists_heavy_support {T : Type*} [Fintype T]
    (w : X → List α) (hq : ∀ x y, 0 ≤ q x y) (k : ℕ)
    (hk : 3 * ((∑ x, ∑ y, q x y * (dist (w x) (w y) : ℝ)) / 2) < k)
    (hk0 : 0 < (k : ℝ)) (a : X → T → ℕ) (hm : ∀ x, ∑ t, a x t = k ^ 2)
    (he : ∀ x y, ∑ t, |(a x t : ℝ) - a y t| ≤ 2 * (k : ℝ) * dist (w x) (w y)) :
    ∃ t, 1 / 3 < ∑ x, p x * (if a x t = 0 then 0 else 1) := by
  by_contra! hsmall
  have ht (t : T) : 2 * (2 / 3) * (∑ x, p x * a x t) ≤
      ∑ x, ∑ y, q x y * |(a x t : ℝ) - a y t| := by
    let m (x : X) : ℝ := if a x t = 0 then 0 else 1
    have hmass : 2 / 3 ≤ ∑ x, p x * (1 - m x) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, h1, m]
      linarith only [hsmall t]
    have hle := mass_mul_excess_le hp h1 hv (fun x ↦ a x t) 0 (fun x ↦ 1 - m x) (by
      intro x
      by_cases h : a x t = 0 <;> simp [m, h])
    rw [Nat.cast_zero, sub_zero] at hle
    exact (mul_le_mul_of_nonneg_right (by gcongr)
      (sum_nonneg fun x _ ↦ mul_nonneg (hp x) (Nat.cast_nonneg _))).trans hle
  have hle : 2 * (2 / 3) * (k : ℝ) ^ 2 ≤
      2 * (k : ℝ) * ∑ x, ∑ y, q x y * (dist (w x) (w y) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum (s := univ) (fun t _ ↦ ht t)).trans ?_)
    · rw [← mul_sum, sum_comm]
      simp_rw [← mul_sum, ← Nat.cast_sum, hm, Nat.cast_pow, ← sum_mul, h1, one_mul]
    · rw [sum_comm, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      rw [← mul_sum, mul_left_comm (2 * (k : ℝ))]
      exact mul_le_mul_of_nonneg_left (he x y) (hq x y)
  linarith only [hle, mul_lt_mul_of_pos_left hk hk0]

end

/-- A weighted cut inequality controls the mean end-edit distance to a
single word. No bound on word length, alphabet size or individual jumps
is required. -/
theorem exists_center (w : X → List α) (p : X → ℝ) (q : X → X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hq : ∀ x y, 0 ≤ q x y)
    (hv : ∀ f : X → ℕ, ∑ x, ∑ y, p x * p y * |(f x : ℝ) - f y| ≤
      ∑ x, ∑ y, q x y * |(f x : ℝ) - f y|) :
    ∃ c : List α, ∑ x, p x * (dist c (w x) : ℝ) ≤
      9 * ((∑ x, ∑ y, q x y * (dist (w x) (w y) : ℝ)) / 2) := by
  let L := (∑ x, ∑ y, q x y * (dist (w x) (w y) : ℝ)) / 2
  have hL : 0 ≤ L := by
    exact div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (hq x y) (Nat.cast_nonneg _)) (by norm_num)
  let k := ⌊3 * L⌋₊ + 1
  have hk : 3 * L < k := by simpa [k] using Nat.lt_floor_add_one (3 * L)
  let R := 2 * (k - 1)
  have hR : (R : ℝ) ≤ 6 * L := by
    simp only [R, k, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Nat.floor_le (show 0 ≤ 3 * L by positivity)]
  obtain ⟨T, a, hm, hd, he⟩ := exists_trim w k
  obtain ⟨t, ht⟩ := exists_heavy_support hp h1 hv w hq k hk (by unfold k; positivity) a hm he
  let d (x : X) := dist t.val (w x)
  let m (x : X) : ℝ := if a x t = 0 then 0 else 1
  have hnear (x : X) : m x = 0 ∨ m x = 1 ∧ d x ≤ R := by
    by_cases h : a x t = 0
    · exact .inl (ite_eq_left h)
    · exact .inr ⟨ite_eq_right h, by rw [show d x = _ from dist_comm t.val (w x)]; exact hd x t h⟩
  have hbound : 2 * (∑ x, p x * m x) * ((∑ x, p x * d x) - R) ≤ 2 * L := by
    refine (mass_mul_excess_le hp h1 hv d R m hnear).trans ?_
    unfold L
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hq x y)
    apply abs_sub_le_iff.mpr
    constructor
    · rw [sub_le_iff_le_add, add_comm, dist_comm (w x)]
      exact_mod_cast dist_triangle t.val (w y) (w x)
    · rw [sub_le_iff_le_add, add_comm]
      exact_mod_cast dist_triangle t.val (w x) (w y)
  refine ⟨t.val, ?_⟩
  change (∑ x, p x * d x) ≤ 9 * L
  by_contra! h
  have hbig : 3 * L < (∑ x, p x * d x) - R := by linarith only [h, hR]
  change 1 / 3 < ∑ x, p x * m x at ht
  linarith only [hbound, mul_lt_mul_of_nonneg ht hbig (by positivity) (by positivity)]

end WordRecord
