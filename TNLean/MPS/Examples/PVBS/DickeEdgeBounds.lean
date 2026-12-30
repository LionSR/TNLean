/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HypergeometricEdges
public import TNLean.MPS.Examples.PVBS.DickeHypergeometric
public import TNLean.MPS.Examples.PVBS.DickeMaximum

/-!
# Long-range upper bounds from particle and hole trials

For one particle, comparing the vacuum and the two-particle layer
works at every arity. For arity `N-1` the same argument can be solved
at every filling. These are finite-volume project bounds.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.Dicke

variable {N k L m : ℕ} {δ : ℝ}

/-- Scalar reward on the lower local layer when one site is omitted. -/
def omitOneWeight (N m : ℕ) : ℝ := ((m : ℝ) + 1) / ((N : ℝ) - m + 1)

/-- Difference between the target layer reward and the common reward
of its two neighbors at minority count `m`. -/
def omitOneGap (N m : ℕ) : ℝ :=
  m * omitOneWeight N m + ((N : ℝ) - m) - (m + 1)

theorem omitOneWeight_mem (h : 2 * m ≤ N) : omitOneWeight N m ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 2 * (m : ℝ) ≤ N := by exact_mod_cast h
  have hp : 0 < (N : ℝ) - m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨div_nonneg (by positivity) hp.le, (div_le_one hp).mpr (by linarith)⟩

theorem omitOneWeight_mul (h : m ≤ N) :
    ((N : ℝ) - m + 1) * omitOneWeight N m = m + 1 := by
  have hp : 0 < (N : ℝ) - m + 1 := by linarith [show (m : ℝ) ≤ N by exact_mod_cast h]
  exact mul_div_cancel₀ _ hp.ne'

theorem omitOneGap_mul (h : m ≤ N) :
    ((N : ℝ) - m + 1) * omitOneGap N m =
      (N - (m : ℝ)) * ((N : ℝ) - m + 1) - (N - 2 * (m : ℝ) + 1) * ((m : ℝ) + 1) := by
  unfold omitOneGap
  linear_combination (m : ℝ) * omitOneWeight_mul h

theorem omitOneGap_nonneg (hm : 0 < m) (h : 2 * m ≤ N) : 0 ≤ omitOneGap N m := by
  have hn : 2 * (m : ℝ) ≤ N := by exact_mod_cast h
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  apply nonneg_of_mul_nonneg_right _ (show 0 < (N : ℝ) - m + 1 by linarith)
  rw [omitOneGap_mul (by omega)]
  linarith only [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m : ℝ) + 1 by linarith),
    mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (N : ℝ) - m by linarith)]

theorem omitOneGap_pos (hm : 0 < m) (h : 2 * m ≤ N) (hn : 3 ≤ N) : 0 < omitOneGap N m := by
  have hn' : 2 * (m : ℝ) ≤ N := by exact_mod_cast h
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  apply pos_of_mul_pos_right _ (show 0 ≤ (N : ℝ) - m + 1 by linarith)
  rw [omitOneGap_mul (by omega)]
  rcases h.eq_or_lt with ht | ht
  · have h2 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    linarith only [mul_pos (sub_pos.mpr h2) (show 0 < (m : ℝ) + 1 by linarith),
      mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (N : ℝ) - m by linarith)]
  · have h2 : 2 * (m : ℝ) < N := by exact_mod_cast ht
    linarith only [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m : ℝ) + 1 by linarith),
      mul_pos (sub_pos.mpr h2) (show 0 < (N : ℝ) - m by linarith)]

variable [NeZero N]

/-- Upper bound at arity `N-1`, without any assumption on the
signs, local symmetries or homogeneity of the original terms. -/
theorem maximumGap_pred_le (hk : 0 < k) (hkN : k < N) :
    maximumGap N k (N - 1) ≤ omitOneGap N (min k (N - k)) := by
  let m := min k (N - k)
  have hm : 0 < m := by unfold m; omega
  have hn : 2 * m ≤ N := by unfold m; omega
  refine maximumGap_le hkN.le (by omega) (omitOneGap_nonneg hm hn) fun δ h ↦ ?_
  let b := decide (k ≤ N - k)
  have h₀ : sectorWeight b N m = k := by
    simp only [sectorWeight, b, decide_eq_true_eq, m]
    split <;> omega
  obtain ⟨x, e, hx, he, hu⟩ := h.exists_hypergeometric (by omega) b (by omega) h₀
  have hp : 0 < (N : ℝ) - m + 1 := by
    linarith [show (m : ℝ) ≤ N by exact_mod_cast (show m ≤ N by omega)]
  apply le_of_mul_le_mul_left _ hp
  rw [omitOneGap_mul (by unfold m; omega)]
  exact Hypergeometric.omit_one_bound hm hn hx he hu

/-- Single-mark estimate for any arity. -/
theorem AdmitsGap.single_mark (h : AdmitsGap N 1 L δ) (hN : 2 ≤ N) (hL : L ≤ N) :
    (2 * N - L - 1 : ℝ) * δ ≤ L * (L - 1 : ℝ) := by
  obtain ⟨x, e, hx, he, hu⟩ := h.exists_hypergeometric hL true (m := 1) (by omega) rfl
  rw [Nat.choose_one_right] at he
  exact Hypergeometric.single_mark_bound hN hL hx
    (by simpa using hu 0 (by omega) (by decide)) he (hu 2 hN (by decide))

end MPSTensor.Dicke

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- A rational upper bound, especially effective at long ranges. -/
theorem maximumGap_le_rational (hN : 2 ≤ N) (hL : L ≤ N) :
    maximumGap N 1 L ≤ L * (L - 1 : ℝ) / (2 * N - L - 1 : ℝ) := by
  have hp : 0 < 2 * (N : ℝ) - L - 1 := by
    linarith [show 2 ≤ (N : ℝ) by exact_mod_cast hN, show (L : ℝ) ≤ N by exact_mod_cast hL]
  have hl : 0 ≤ L * (L - 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  exact maximumGap_le (by omega) hL (div_nonneg hl hp.le) fun _ h ↦
    (le_div_iff₀' hp).mpr (h.single_mark hN hL)

end MPSTensor.WState
