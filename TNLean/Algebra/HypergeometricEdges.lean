/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.Hypergeometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two solvable hypergeometric bounds

The first test balances the zero and two layers against a single
mark. The second leaves out exactly one site at arbitrary filling.
They apply to the relaxation by bounded scalar rewards.
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

variable {N L m : ℕ} {x : ℕ → ℝ} {e δ : ℝ}

private theorem twice_choose_two (n : ℕ) : 2 * (n.choose 2 : ℝ) = n * (n - 1 : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.choose_succ_right_eq (n + 1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at h
    rw [mul_comm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact_mod_cast h

/-- Balancing the two adjacent layers for a single mark. -/
theorem single_mark_bound (hN : 2 ≤ N) (hL : L ≤ N) (hx : ∀ i, x i ∈ Set.Icc 0 (N : ℝ))
    (h₀ : total N L 0 x ≤ e - δ) (h₁ : total N L 1 x = N * e)
    (h₂ : total N L 2 x ≤ (N.choose 2 : ℝ) * (e - δ)) :
    (2 * N - L - 1 : ℝ) * δ ≤ L * (L - 1 : ℝ) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ (N : ℝ) - L := sub_nonneg.mpr (Nat.cast_le.mpr hL)
  rw [total_zero] at h₀
  rw [total_one, Nat.cast_sub hL] at h₁
  rw [total_two] at h₂
  have h : 2 * (((N - L).choose 2 : ℝ) * x 0 + L * (↑(N - L) : ℝ) * x 1) ≤
      2 * ((N.choose 2 : ℝ) * (e - δ)) :=
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (hx 2).1)).trans h₂) (by norm_num)
  rw [mul_add, ← mul_assoc, twice_choose_two, ← mul_assoc 2 (N.choose 2 : ℝ),
    twice_choose_two, Nat.cast_sub hL] at h
  have hL' : 0 ≤ (L : ℝ) * (L - 1 : ℝ) :=
    (twice_choose_two _).symm.ge.trans' (by positivity)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h, mul_le_mul_of_nonneg_left h₀ (mul_nonneg hd hn.le),
    mul_le_mul_of_nonneg_left (hx 1).2 hL',
    congrArg (fun z ↦ (2 * (N : ℝ) - L - 1) * z) h₁]

/-- With one omitted site, only two local counts are possible. -/
theorem total_pred (hN : 0 < N) (hm : m ≤ N) (x : ℕ → ℝ) :
    (N : ℝ) * total N (N - 1) m x =
      (N.choose m : ℝ) * (m * x (m - 1) + ((N : ℝ) - m) * x m) := by
  have h : N - (N - 1) = 1 := by omega
  have he (i : ℕ) (hi : i ≤ N) :
      (N : ℝ) * (N - 1).choose i = (N.choose i : ℝ) * (N - (i : ℝ)) := by
    have hc := Nat.choose_mul_succ_eq (N - 1) i
    rw [Nat.sub_add_cancel hN, mul_comm] at hc
    rw [← Nat.cast_sub hi]
    exact_mod_cast hc
  cases m with
  | zero => simp [mul_comm]
  | succ m =>
    have hf : (N : ℝ) * (N - 1).choose m = (N.choose (m + 1) : ℝ) * (m + 1 : ℕ) := by
      have hc := Nat.choose_mul (s := 1) (n := N) (k := m + 1) (by omega)
      rw [Nat.choose_one_right, Nat.choose_one_right, Nat.add_sub_cancel] at hc
      exact_mod_cast hc.symm
    rw [total, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [Nat.choose_eq_zero_of_lt (by omega : N - (N - 1) < m + 1 - i),
          Nat.cast_zero, mul_zero, zero_mul]),
      zero_add, h, Nat.add_sub_cancel_left, Nat.sub_self, Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one, mul_one, mul_one, Nat.add_sub_cancel, mul_add,
      ← mul_assoc, hf, ← mul_assoc, he _ hm]
    ring

/-- Margin at a minority count when exactly one site is unseen.
The two adjacent layers give lower bounds on the competing reward. -/
theorem omit_one_bound (hm : 0 < m) (hN : 2 * m ≤ N)
    (hx : ∀ i, x i ∈ Set.Icc 0 (N : ℝ))
    (he : total N (N - 1) m x = (N.choose m : ℝ) * e)
    (hu : ∀ j ≤ N, m ≠ j → total N (N - 1) j x ≤ (N.choose j : ℝ) * (e - δ)) :
    ((N : ℝ) - m + 1) * δ ≤ (N - (m : ℝ)) * ((N : ℝ) - m + 1) -
      (N - 2 * (m : ℝ) + 1) * ((m : ℝ) + 1) := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have h (j) (hj : j ≤ N) (hne : m ≠ j) :
      j * x (j - 1) + ((N : ℝ) - j) * x j ≤ N * (e - δ) := by
    have ha := mul_le_mul_of_nonneg_left (hu j hj hne) hn'.le
    rw [total_pred hn hj, mul_left_comm (N : ℝ)] at ha
    exact le_of_mul_le_mul_left ha (Nat.cast_pos.mpr (Nat.choose_pos hj))
  have h0 : m * x (m - 1) + ((N : ℝ) - m) * x m = N * e := by
    have ha := total_pred hn (m := m) (by omega) x
    rw [he, mul_left_comm (N : ℝ)] at ha
    exact mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : m ≤ N))).ne' ha.symm
  have h1 := (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (hx _).1)).trans (h (m - 1) (by omega) (by omega))
  rw [Nat.cast_sub hm, Nat.cast_one] at h1
  have h2 := (le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : m + 1 ≤ N))) (hx _).1)).trans
      (h (m + 1) (by omega) (by omega))
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h2
  have h3 : 0 ≤ (N : ℝ) - 2 * m + 1 := by
    linarith only [show 2 * (m : ℝ) ≤ N by exact_mod_cast hN]
  have hc : 0 ≤ (N - (m : ℝ)) * ((N : ℝ) - m + 1) -
      (N - 2 * (m : ℝ) + 1) * ((m : ℝ) + 1) := by
    have hh : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hn₀ : 2 * (m : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (m : ℝ) + 1 by linarith),
      mul_nonneg (sub_nonneg.mpr hn₀) (show 0 ≤ (N : ℝ) - m by linarith)]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left (hx m).2 hc,
    congrArg (fun z ↦ ((N : ℝ) - m + 1) * z) h0]

end Hypergeometric
