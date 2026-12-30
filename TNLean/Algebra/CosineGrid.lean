/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nearest points of a shifted Fourier grid

Two distinct grid points have cosine sum at most twice the cosine of
half the grid spacing. Reducing the total phase modulo a full turn gives
an explicit maximizing point and its two half-step neighbours.
-/

@[expose] public section

open scoped Real

namespace Real

variable {N : ℕ}

private theorem abs_cos_half_step_le (hN : 2 ≤ N) {i j : Fin N} (hij : j < i) :
    |cos (π * ((i.val : ℝ) - j.val) / N)| ≤ cos (π / N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : 1 ≤ (i.val : ℝ) - j.val := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1 + j.val ≤ i.val)
  have h2 : (i.val : ℝ) - j.val ≤ N - 1 := by
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact_mod_cast (by omega : i.val + 1 ≤ N + j.val)
  have ha : π / (N : ℝ) ≤ π * ((i.val : ℝ) - j.val) / N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right pi_pos.le h1) hn.le
  have hb : π * ((i.val : ℝ) - j.val) / N ≤ π - π / N := by
    rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [mul_le_mul_of_nonneg_left h2 pi_pos.le]
  have hp : 0 ≤ π / (N : ℝ) := by positivity
  refine abs_le.mpr ⟨?_, cos_le_cos_of_nonneg_of_le_pi hp (by linarith) ha⟩
  rw [← cos_pi_sub]
  exact cos_le_cos_of_nonneg_of_le_pi (hp.trans ha) (sub_le_self _ hp) hb

/-- Sharp bound on the sum of two different Fourier-grid cosines,
uniform in the shift. -/
theorem cos_grid_pair_le (θ : ℝ) (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    cos (2 * π * i.val / N + θ) + cos (2 * π * j.val / N + θ) ≤ 2 * cos (π / N) := by
  rw [cos_add_cos, show (2 * π * i.val / N + θ - (2 * π * j.val / N + θ)) / 2 =
      π * ((i.val : ℝ) - j.val) / N by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) zero_le_two
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
  rcases hij.lt_or_gt with h | h
  · rw [show π * ((i.val : ℝ) - j.val) / N = -(π * ((j.val : ℝ) - i.val) / N) by ring,
      cos_neg]
    exact abs_cos_half_step_le hN h
  · exact abs_cos_half_step_le hN h

/-- A grid label and any congruent integer give the same cosine. -/
theorem cos_grid_eq_of_cast_eq (hN : 0 < N) {m : Fin N} {k : ℤ}
    (hm : (m.val : ZMod N) = k) (θ : ℝ) :
    cos (2 * π * m.val / N + θ) = cos (2 * π * k / N + θ) := by
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.val : ℤ) - k) N).mp (by
    rw [Int.cast_sub, Int.cast_natCast, hm, sub_self])
  have hk : (m.val : ℝ) - (k : ℝ) = (N : ℝ) * (r : ℝ) := by exact_mod_cast hr
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show 2 * π * m.val / N + θ =
      2 * π * k / N + θ + r * (2 * π) by field_simp; linear_combination 2 * π * hk,
    cos_add_int_mul_two_pi]

/-- Moving an integer step along the grid always gives another label,
with the correct argument modulo a full turn for every common shift. -/
theorem exists_cos_grid_shift (hN : 0 < N) (k : ℤ) :
    ∃ m : Fin N, ∀ θ : ℝ, cos (2 * π * m.val / N + θ) = cos (2 * π * k / N + θ) := by
  let : NeZero N := ⟨hN.ne'⟩
  let m : Fin N := ⟨(k : ZMod N).val, ZMod.val_lt _⟩
  exact ⟨m, cos_grid_eq_of_cast_eq hN (by simp [m])⟩

/-- The closest point to zero on a shifted grid has angle equal to the
principal value of the total phase divided by the length. One grid label
realizes the formula under any further common shift. -/
theorem exists_cos_grid_arg_pow (q : ℂ) (hN : 0 < N) :
    ∃ m : Fin N, ∀ t : ℝ, cos (2 * π * m.val / N + (q.arg + t)) =
      cos ((q ^ N).arg / N + t) := by
  have h : (((q ^ N).arg - (N : ℝ) * q.arg : ℝ) : Angle) = 0 := by
    rw [Angle.coe_sub, Complex.arg_pow_coe_angle, ← nsmul_eq_mul, Angle.coe_nsmul, sub_self]
  obtain ⟨k, hk⟩ := Angle.coe_eq_zero_iff.mp h
  rw [zsmul_eq_mul] at hk
  obtain ⟨m, hm⟩ := exists_cos_grid_shift hN k
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨m, fun t ↦ ?_⟩
  rw [hm]
  congr 1
  field_simp
  linarith only [hk]

/-- Two distinct neighbouring points attain the two extremal cosines
at half a step to either side of an unshifted grid point. -/
theorem exists_cos_grid_half_pair (hN : 2 ≤ N) (i : Fin N) :
    ∃ j : Fin N, i ≠ j ∧ ∀ θ : ℝ,
      cos (2 * π * j.val / N + (θ + π / N)) =
        cos (2 * π * i.val / N + θ - π / N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases h : i.val = 0
  · refine ⟨⟨N - 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, fun θ ↦ ?_⟩
    rw [h, Nat.cast_sub (by omega : 1 ≤ N)]
    conv_rhs => rw [← cos_add_two_pi]
    congr 1
    push_cast
    field_simp
    ring
  · refine ⟨⟨i.val - 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, fun θ ↦ ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
    congr 1
    push_cast
    ring

end Real
