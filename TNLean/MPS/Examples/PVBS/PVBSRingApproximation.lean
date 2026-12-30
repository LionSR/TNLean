/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingScaling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Critical gaps and rational approximation of the phase

In units of a full turn, the energy scale of a critical ring is the
square of the best approximation error at denominator `N`, excluding
the fraction equal to the phase itself. The exclusion incorporates the
change in the ground-space dimension at a resonance.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor

/-- A critical hopping parameter with phase given in turns. -/
def pvbsCriticalPhase (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

theorem norm_pvbsCriticalPhase (x : ℝ) : ‖pvbsCriticalPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Removing any integral winding preserves the total phase. -/
theorem pvbsCriticalPhase_pow_sub (x : ℝ) (N : ℕ) (k : ℤ) :
    pvbsCriticalPhase x ^ N = pvbsCriticalPhase (N * x - k) := by
  rw [pvbsCriticalPhase, pvbsCriticalPhase, ← Complex.exp_natCast_mul]
  have he := Complex.exp_int_mul_two_pi_mul_I k
  rw [← div_one (Complex.exp _), ← he, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- The residual phase is the approximation error for some integer
numerator, expressed as an angle accumulated over the ring. -/
theorem exists_arg_pvbsCriticalPhase_pow (x : ℝ) (N : ℕ) :
    ∃ k : ℤ, (pvbsCriticalPhase x ^ N).arg = 2 * π * (N * x - k) := by
  rw [pvbsCriticalPhase_pow_sub x N 0, Int.cast_zero, sub_zero,
    pvbsCriticalPhase, Complex.arg_exp_mul_I, toIocMod, zsmul_eq_mul]
  exact ⟨_, by ring⟩

private theorem arg_critical_le (x : ℝ) :
    |(pvbsCriticalPhase x).arg| ≤ 2 * π * |x| := by
  rw [← abs_of_pos two_pi_pos, ← abs_mul]
  rcases lt_or_ge |2 * π * x| π with h | h
  · rw [pvbsCriticalPhase, ← Circle.coe_exp,
      Circle.arg_exp (neg_lt_of_abs_lt h) (le_of_lt <| lt_of_abs_lt h)]
  exact (Complex.abs_arg_le_pi _).trans h

variable {N : ℕ}

/-- A resonance is precisely an exact representation of the phase with
denominator `N`, allowing unreduced fractions. -/
theorem pvbsCriticalPhase_pow_eq_one_iff (x : ℝ) (hN : 0 < N) :
    pvbsCriticalPhase x ^ N = 1 ↔ ∃ k : ℤ, x = k / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_arg_pvbsCriticalPhase_pow x N
    rw [h, Complex.arg_one] at hk
    have he := (mul_eq_zero.mp hk.symm).resolve_left two_pi_pos.ne'
    exact ⟨k, (eq_div_iff hn.ne').mpr (by linarith only [he])⟩
  · rintro ⟨k, rfl⟩
    rw [pvbsCriticalPhase_pow_sub _ _ k, mul_div_cancel₀ _ hn.ne', sub_self]
    simp [pvbsCriticalPhase]

private theorem principal_arg_bound (q : ℂ) (hN : 0 < N) : |(q ^ N).arg / N| ≤ π := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ N)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hN)).trans (Complex.abs_arg_le_pi _)

private theorem criticalGap_eq (x : ℝ) (h : pvbsCriticalPhase x ^ N ≠ 1) :
    pvbsRingGap (pvbsCriticalPhase x) N =
      1 - cos ((pvbsCriticalPhase x ^ N).arg / N) := by
  rw [pvbsRingGap, ite_eq_right h, norm_pvbsCriticalPhase]
  norm_num

/-- At any length and any critical phase, every nearby but distinct
rational phase gives an upper bound on the true gap. -/
theorem pvbsRingGap_le_sq_approximation (x : ℝ) (hN : 2 ≤ N) (m : ℤ)
    (hm : x ≠ m / (N : ℝ)) :
    pvbsRingGap (pvbsCriticalPhase x) N ≤ 2 * π ^ 2 * |x - m / (N : ℝ)| ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases h : pvbsCriticalPhase x ^ N = 1
  · obtain ⟨k, hk⟩ := (pvbsCriticalPhase_pow_eq_one_iff x (by omega : 0 < N)).mp h
    have hkm : k ≠ m := by rintro rfl; exact hm hk
    have h1 : 1 ≤ |(k : ℝ) - m| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkm)
    have hle : 1 / (N : ℝ) ≤ |x - m / (N : ℝ)| := by
      rw [hk, ← sub_div, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right h1 hn.le
    rw [pvbsRingGap, ite_eq_left h]
    calc
      _ ≤ (π / (N : ℝ)) ^ 2 := by linarith only [one_sub_sq_div_two_le_cos (x := π / N)]
      _ = π ^ 2 * (1 / (N : ℝ)) ^ 2 := by ring
      _ ≤ 2 * π ^ 2 * |x - m / (N : ℝ)| ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) one_le_two
  rw [criticalGap_eq x h]
  have hle : |(pvbsCriticalPhase x ^ N).arg / N| ≤ 2 * π * |x - m / (N : ℝ)| := by
    rw [abs_div, abs_of_pos hn, pvbsCriticalPhase_pow_sub x N m]
    refine (div_le_div_of_nonneg_right (arg_critical_le _) hn.le).trans_eq ?_
    rw [mul_div_assoc, ← abs_of_pos hn, ← abs_div]
    congr 3
    rw [abs_of_pos hn, sub_div, mul_div_cancel_left₀ _ hn.ne']
  calc
    _ ≤ |(pvbsCriticalPhase x ^ N).arg / N| ^ 2 / 2 := by
      rw [sq_abs]
      linarith only [one_sub_sq_div_two_le_cos (x := (pvbsCriticalPhase x ^ N).arg / N)]
    _ ≤ (2 * π * |x - m / (N : ℝ)|) ^ 2 / 2 := by gcongr
    _ = _ := by ring

/-- Conversely, one numerator distinct from the exact phase gives a
matching lower bound with an absolute factor. This includes every
resonance, where the zero mode must be skipped. -/
theorem exists_sq_approximation_le_pvbsRingGap (x : ℝ) (hN : 2 ≤ N) :
    ∃ m : ℤ, x ≠ m / (N : ℝ) ∧
      4 * |x - m / (N : ℝ)| ^ 2 ≤ pvbsRingGap (pvbsCriticalPhase x) N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases h : pvbsCriticalPhase x ^ N = 1
  · obtain ⟨m, hm⟩ := (pvbsCriticalPhase_pow_eq_one_iff x (by omega : 0 < N)).mp h
    refine ⟨m + 1, ?_, ?_⟩
    · rw [hm, Ne, div_left_inj₀ hn.ne', Int.cast_inj]
      omega
    · rw [pvbsRingGap, ite_eq_left h, hm, sq_abs]
      have hpi : |π / (N : ℝ)| ≤ π := by
        rw [abs_of_pos (by positivity : 0 < π / (N : ℝ))]
        exact div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
      calc
        _ = 2 * (2 / π ^ 2 * (π / (N : ℝ)) ^ 2) := by push_cast; field_simp; ring
        _ ≤ _ := by linarith only [cos_le_one_sub_mul_cos_sq hpi]
  obtain ⟨m, hm⟩ := exists_arg_pvbsCriticalPhase_pow x N
  refine ⟨m, fun he ↦ h ((pvbsCriticalPhase_pow_eq_one_iff x (by omega : 0 < N)).mpr
    ⟨m, he⟩), ?_⟩
  have hpi := principal_arg_bound (pvbsCriticalPhase x) (by omega : 0 < N)
  rw [criticalGap_eq x h]
  calc
    _ ≤ 8 * |x - m / (N : ℝ)| ^ 2 := by gcongr; norm_num
    _ = 2 / π ^ 2 * ((pvbsCriticalPhase x ^ N).arg / N) ^ 2 := by
      rw [hm, sq_abs]
      field_simp
      ring
    _ ≤ _ := by linarith only [cos_le_one_sub_mul_cos_sq hpi]

end MPSTensor
