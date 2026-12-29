/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CappedPositive
public import TNLean.Algebra.QuadraticPositive
public import TNLean.MPS.Examples.PVBS.WState.ProfileComparison
public import TNLean.MPS.Examples.PVBS.WState.ShortUpper

/-!
# Sharp universal upper coefficient for the W gap

The bound interpolates between full range and the sharp stiffness
at each fixed length. Use the sine test on short intervals, a
weighted parabola for intermediate intervals and a capped parabola
for long intervals. The strict cubic estimate follows by dropping
the positive corrections. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

open IntervalTrial

/-- A common quantitative bound for both parabolic profiles. -/
theorem gap_lt_rational_profile {δ : ℝ} (h : AdmitsGap N 1 L δ)
    (hL : 2 ≤ L) (hN : L < N) (hu : N ≤ 5 * L) :
    δ < L * ((L : ℝ) ^ 2 - 36 / 25) /
      ((N : ℝ) ^ 2 - 36 / 25 + ((N : ℝ) - L) ^ 2 / 25) := by
  have hp : 0 < L := by omega
  rcases le_total L (2 * (N - L)) with hd | hd
  · have hs := parabola_symmetric (L + (N - L))
    rw [Nat.add_sub_of_le hN.le] at hs
    have ht := parabola_passes hL hd (by omega)
    have hf : IntervalTrial.Symmetric N (parabola (L + (N - L))) := by
      rwa [Nat.add_sub_of_le hN.le]
    simpa only [Nat.cast_sub hN.le, add_sub_cancel] using
      gap_lt_cubic_of_profile h hp hN hf ht
  have ht := capped_passes (by omega : 0 < N - L) hd
  have he := capped_symmetric L (N - L)
  rw [Nat.add_sub_of_le hN.le] at he
  simpa only [Nat.cast_sub hN.le, add_sub_cancel] using gap_lt_cubic_of_profile h hp hN he ht

/-- The interpolating upper estimate is strict on every proper interval. -/
theorem gap_mul_denominator_lt {δ : ℝ} (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L < N) :
    δ * gapDenominator L ((N : ℝ) - L) < L * windowStiffness L := by
  rcases le_total (5 * L) N with hu | hu
  · exact gap_mul_denominator_short h hL hu
  exact gap_mul_denominator_of_test h hL hN.le (gap_lt_rational_profile h hL hN hu)

/-- **Interpolation between exact finite stiffness and full range.**
Equality holds precisely at full range. -/
theorem maximumGap_interpolation (hL : 2 ≤ L) (hN : L ≤ N) :
    let D := gapDenominator L ((N : ℝ) - L)
    maximumGap N 1 L * D ≤ L * windowStiffness L ∧
      (maximumGap N 1 L * D = L * windowStiffness L ↔ L = N) := by
  rcases hN.eq_or_lt with rfl | h
  · simp [maximumGap_full (NeZero.pos L), gapDenominator]
  have ht := gap_mul_denominator_lt (maximumGap_admits hL h.le) hL h
  exact ⟨ht.le, iff_of_false ht.ne h.ne⟩

/-- The strict cubic upper bound holds for arbitrary admissible
families, even at finite aspect ratio. -/
theorem gap_lt_cubic {δ : ℝ} (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L < N) :
    δ < (L : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (L : ℝ) < N := by exact_mod_cast hN
  have hc := windowStiffness_lt hL
  have hu := hc.trans_le (mul_le_of_le_one_left (sq_nonneg _)
    (show continuumStiffness ≤ 1 by linarith only [continuumStiffness_bounds.2]))
  have hd : (N : ℝ) ^ 2 * windowStiffness L ≤
      (L : ℝ) ^ 2 * gapDenominator L ((N : ℝ) - L) := by
    unfold gapDenominator
    linarith only [mul_le_mul_of_nonneg_right hc.le (mul_nonneg hp.le (sub_nonneg.mpr hn.le)),
      mul_le_mul_of_nonneg_right hu.le (sq_nonneg ((N : ℝ) - L))]
  rw [lt_div_iff₀ (pow_pos (hp.trans hn) 2)]
  apply lt_of_mul_lt_mul_right _ (windowStiffness_pos hL).le
  linarith only [mul_le_mul_of_nonneg_left hd h.1.le,
    mul_lt_mul_of_pos_left (gap_mul_denominator_lt h hL hN) (pow_pos hp 2)]

/-- Optimal upper coefficient, with equality only at full range. -/
theorem maximumGap_cubic_upper (hL : 2 ≤ L) (hN : L ≤ N) :
    maximumGap N 1 L ≤ (L : ℝ) ^ 3 / (N : ℝ) ^ 2 ∧
      (maximumGap N 1 L = (L : ℝ) ^ 3 / (N : ℝ) ^ 2 ↔ L = N) := by
  rcases hN.eq_or_lt with h | h
  · subst L
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [maximumGap_full (NeZero.pos N), show (N : ℝ) ^ 3 / (N : ℝ) ^ 2 = N by field_simp]
    simp
  have ht := gap_lt_cubic (maximumGap_admits hL h.le) hL h
  exact ⟨ht.le, iff_of_false ht.ne h.ne⟩

end MPSTensor.WState
