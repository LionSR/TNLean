/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A uniform row estimate for the tilted interval profile

At frequency `t`, the drift term `b sin(t(j-i))` vanishes upon
summation over ordered pairs. Its effect on individual row sums is
controlled by the curvature of the extremizer. Each row retains
at least half the mean zero-frequency weight.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace IntervalDispersion

variable {L : ℕ} {t b : ℝ}

/-- Row sum after dividing a sinusoidal test vector by its value at the row. -/
def tilted (t b : ℝ) (i : Fin L) : ℝ :=
  profile i * ∑ j : Fin L, profile j *
    (cos (t * (coord j - coord i)) + b * sin (t * (coord j - coord i)))

/-- The drift makes no contribution to a complete family of rows. -/
theorem sum_tilted (hL : 2 ≤ L) (t b : ℝ) :
    ∑ i : Fin L, tilted t b i = mass L ^ 2 - loss L t := by
  rw [mass_sq_sub_loss hL]
  simp only [tilted, mul_sum, ← mul_assoc, mul_add, sum_add_distrib,
    mul_comm (profile _ * profile _) b]
  simp only [mul_assoc b, ← mul_sum, sum_sin_eq_zero, mul_zero, add_zero]

private theorem tilted_eq (t b : ℝ) (i : Fin L) :
    tilted t b i = profile i * ((∑ j : Fin L, profile j * cos (t * coord j)) *
      (cos (t * coord i) - b * sin (t * coord i))) := by
  have hs : (∑ j : Fin L, profile j * sin (t * coord j)) = 0 := by
    have h := Equiv.sum_comp (Fin.revPerm (n := L)) fun j ↦ profile j * sin (t * coord j)
    simp only [Fin.revPerm_apply, profile_rev, coord_rev, mul_neg, sin_neg, sum_neg_distrib] at h
    linarith
  simp only [tilted, mul_sub, cos_sub, sin_sub, mul_add, ← mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← sum_mul, mul_right_comm (profile _) b, hs]
  ring

private theorem cos_mean_lower (hL : 2 ≤ L) (ht : 0 ≤ t) (hs : t * L ≤ 2 / 3) :
    35 / 36 * mass L ≤ ∑ i : Fin L, profile i * cos (t * coord i) := by
  have hb : t ^ 2 * rms L ≤ 1 / 18 := by
    calc
      _ ≤ t ^ 2 * ((L : ℝ) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (rms_le_sq_div_eight L hL) (sq_nonneg _)
      _ = (t * L) ^ 2 / 8 := by ring
      _ ≤ _ := by linarith [pow_le_pow_left₀ (by positivity) hs 2]
  calc
    _ ≤ mass L - mass L * rms L * (t ^ 2 / 2) := by
      linarith [mul_le_mul_of_nonneg_left hb (mass_pos hL).le]
    _ = ∑ i : Fin L, (profile i - profile i * coord i ^ 2 * (t ^ 2 / 2)) := by
      rw [sum_sub_distrib, ← sum_mul, sum_profile hL, sum_profile_mul_sq hL]
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left
        (one_sub_sq_div_two_le_cos (x := t * coord i)) (profile_pos hL i).le]

private theorem row_algebra {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1 / 2) :
    1 / 2 ≤ 1 - 2 / 9 * u ^ 2 - 4 / 5 * u ∧
    11 / 12 ≤ (1 + 8 * u ^ 2) * (35 / 36 * (1 - 2 / 9 * u ^ 2 - 4 / 5 * u)) := by
  have hl : 1 / 2 ≤ 1 - 2 / 9 * u ^ 2 - 4 / 5 * u := by nlinarith
  refine ⟨hl, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg u), sq_nonneg (85 * u - 9)]

/-- The position dependence of the profile offsets the linear drift
near the ends, where that drift is largest. -/
theorem tilted_lower (hL : 2 ≤ L) (ht : 0 ≤ t) (hs : t * L ≤ 2 / 3)
    (hb : |b| * (t * L) ≤ 4 / 5) (i : Fin L) :
    mass L ^ 2 ≤ 2 * L * tilted t b i := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let u := |coord i| / L
  have hu : 0 ≤ u := by unfold u; positivity
  have huv : u ≤ 1 / 2 := by
    have hd := abs_coord_sub_le i i.rev
    rw [coord_rev, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos] at hd
    exact (div_le_iff₀ hl).mpr (by linarith)
  have hx : |t * coord i| = t * L * u := by
    rw [abs_mul, abs_of_nonneg ht]
    unfold u
    field_simp
  have hc : 1 - 2 / 9 * u ^ 2 ≤ cos (t * coord i) := by
    apply le_trans _ one_sub_sq_div_two_le_cos
    have hd := pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans_le (mul_le_mul_of_nonneg_right hs hu)) 2
    rw [sq_abs] at hd
    linarith
  have hd : b * sin (t * coord i) ≤ 4 / 5 * u := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg b)).trans
      (by rw [hx, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hu)
  have hr := sub_le_sub hc hd
  have hm : 1 + 8 * u ^ 2 ≤ (coord i ^ 2 + rms L) / rms L := by
    rw [le_div_iff₀ (rms_pos hL)]
    have hu' : u ^ 2 * (L : ℝ) ^ 2 = coord i ^ 2 := by
      unfold u
      rw [div_pow, sq_abs, div_mul_cancel₀ _ (pow_pos hl _).ne']
    linarith only [hu', mul_le_mul_of_nonneg_left (rms_le_sq_div_eight L hL) (sq_nonneg u)]
  obtain ⟨hp, hq⟩ := row_algebra hu huv
  have hm' : mass L ^ 2 ≤ L * ((coord i ^ 2 + rms L) / rms L *
      (35 / 36 * (1 - 2 / 9 * u ^ 2 - 4 / 5 * u))) := by
    rcases hL.eq_or_lt with h | h
    · subst L
      have hc' : coord i ^ 2 = 1 / 4 := by
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h | h <;> norm_num [coord, h]
      have he : rms 2 = 1 / 4 := by
        apply (sq_eq_sq₀ (rms_pos le_rfl).le (by norm_num)).mp
        rw [rms_sq]
        norm_num
      have hu' : u ^ 2 = 1 / 16 := by
        unfold u
        rw [div_pow, sq_abs, hc']
        norm_num
      have hh := mass_sq_le (L := 2) le_rfl
      rw [hc', he]
      push_cast at hh ⊢
      linarith
    refine (mass_sq_le_eleven_twelfths h).trans (mul_le_mul_of_nonneg_left (hq.trans ?_) hl.le)
    exact mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) (by linarith))
  apply hm'.trans
  rw [tilted_eq]
  calc
    _ = 2 * L * (profile i * (35 / 36 * mass L *
        (1 - 2 / 9 * u ^ 2 - 4 / 5 * u))) := by
      have := rms_pos hL
      have := mass_pos hL
      rw [profile]
      field_simp
    _ ≤ _ := by
      have := profile_pos hL i
      have := mass_pos hL
      have : 0 ≤ 1 - 2 / 9 * u ^ 2 - 4 / 5 * u := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (cos_mean_lower hL ht hs) hr this
          ((by positivity : 0 ≤ 35 / 36 * mass L).trans (cos_mean_lower hL ht hs)))
        (profile_pos hL i).le) (by positivity)

end IntervalDispersion
