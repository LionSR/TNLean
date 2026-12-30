/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeOmissionKernel

/-!
# Coefficients of the two projections for an omitted site

The constant mode sees the classical expected reward times the
volume. The fluctuations see a reversed weighting of the very same
two local scores, divided by the window size.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.Dicke

variable {N k : ℕ}

/-- Reward on the Dicke line for a local score on `N-1` spins. -/
def omissionScore (N k : ℕ) (a : ℕ → ℝ) : ℝ :=
  k * a (k - 1) + ((N : ℝ) - k) * a k

/-- Reward on each of the `N-1` independent centered occupations. -/
def omissionFluctuation (N k : ℕ) (a : ℕ → ℝ) : ℝ :=
  (((N : ℝ) - k) * a (k - 1) + k * a k) / ((N : ℝ) - 1)

private theorem choose_vacant (hk : k ≤ N) (hp : 0 < N) :
    (N : ℝ) * (N - 1).choose k = N.choose k * (N - (k : ℝ)) := by
  have h := Nat.choose_mul_succ_eq (N - 1) k
  rw [Nat.sub_add_cancel hp, mul_comm] at h
  rw [← Nat.cast_sub hk]
  exact_mod_cast h

private theorem choose_marked (N : ℕ) (hk : 0 < k) :
    (N : ℝ) * (N - 1).choose (k - 1) = N.choose k * (k : ℝ) := by
  have h := Nat.choose_mul (s := 1) (n := N) (k := k) hk
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  exact_mod_cast h.symm

private theorem coeff_score {n b d m : ℝ} (hn : 0 < n) (hb : 0 < b) (hd : 0 < d)
    (h : n * d = b * m) (x : ℝ) :
    x / d * (m ^ 2 / n) = x * m * b⁻¹ := by
  field_simp
  linear_combination -x * m * h

/-- The constant part of the kernel equals the reward on the
Dicke line divided by the dimension of the sector. -/
theorem omissionCoeff_score (hk : 0 < k) (hN : k < N) (a : ℕ → ℝ) :
    omissionCoeff N a k * (((N : ℝ) - k) ^ 2 / N) +
      omissionCoeff N a (k - 1) * ((k : ℝ) ^ 2 / N) =
      omissionScore N k a * (N.choose k : ℝ)⁻¹ := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (hk.trans hN)
  have hb : 0 < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN.le)
  have h₀ : 0 < ((N - 1).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ : 0 < ((N - 1).choose (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [omissionCoeff, omissionCoeff, coeff_score hn hb h₀ (choose_vacant hN.le (by omega)),
    coeff_score hn hb h₁ (choose_marked N hk), omissionScore]
  ring

/-- Fluctuation eigenvalue after converting from the unnormalized
occupation kernel to the orthogonal projection. -/
theorem omissionCoeff_fluctuation (hk : 0 < k) (hN : k < N) (a : ℕ → ℝ) :
    (omissionCoeff N a k + omissionCoeff N a (k - 1)) * pairCount N k =
      omissionFluctuation N k a := by
  have h₀ : 0 < ((N - 1).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ : 0 < ((N - 1).choose (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn : 0 < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hc : pairCount N k * ((N : ℝ) - 1) = (N - 1).choose k * (k : ℝ) := by
    rw [mul_comm]
    simpa only [Nat.sub_sub, pairCount, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      using choose_marked (N - 1) hk
  have hd : pairCount N k * ((N : ℝ) - 1) =
      (N - 1).choose (k - 1) * ((N : ℝ) - k) := by
    have h := choose_vacant (show k - 1 ≤ N - 1 by omega) (by omega)
    rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_sub hk,
      Nat.cast_one, sub_sub_sub_cancel_right] at h
    exact (mul_comm _ _).trans h
  rw [omissionFluctuation, eq_div_iff hn.ne', add_mul, add_mul, mul_assoc,
    hc, mul_assoc (omissionCoeff N a (k - 1)), hd, omissionCoeff, omissionCoeff,
    ← mul_assoc, ← mul_assoc (a (k - 1) / _), div_mul_cancel₀ _ h₀.ne', div_mul_cancel₀ _ h₁.ne']
  ring

theorem omissionFluctuation_le (hk : 0 < k) (hN : k < N)
    {a : ℕ → ℝ} (ha : ∀ i, a i ≤ 1) :
    omissionFluctuation N k a ≤ N / ((N : ℝ) - 1) := by
  have hn : (k : ℝ) ≤ N := by exact_mod_cast hN.le
  apply div_le_div_of_nonneg_right _ (by linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk])
  linarith only [mul_le_mul_of_nonneg_left (ha (k - 1)) (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left (ha k) (Nat.cast_nonneg (α := ℝ) k)]

end MPSTensor.Dicke
