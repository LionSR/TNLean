/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.CubicLoss
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp upper constants for the relative W gap loss

Two or more omitted sites permit a uniform improvement to the
one-omission estimate. Thus both extremal constants for the smallest
ring sizes come from omitting just one site. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


local notation "d" => ((N : ℝ) - L)
local notation "y" => (d / N)

private theorem loss_small (hl : 2 ≤ L) (hu : 7 * L ≤ 4 * N) :
    cubicLoss N L < 7 / 4 * y ^ 2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 7 * (L : ℝ) ≤ 4 * N := by exact_mod_cast hu
  rcases le_or_gt (2 * L) N with h | h
  · have ht : 2 * (L : ℝ) ≤ N := by exact_mod_cast h
    have hv : 1 / 2 ≤ y := (le_div_iff₀ hn).mpr (by linarith)
    linarith only [cubicLoss_le hl (by omega : L ≤ N), cubicMinimum_bounds.1,
      pow_le_pow_left₀ (by norm_num) hv 2]
  have hl' : 4 ≤ (L : ℝ) := by exact_mod_cast (show 4 ≤ L by omega)
  have hc : 3 / 7 ≤ y := (le_div_iff₀ hn).mpr (by linarith)
  have h₁ : 15 / 16 ≤ 1 - 1 / (L : ℝ) ^ 2 := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have h₂ : 89 / 100 ≤ 1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60 := by
    have ht : π / N * L ≤ 3.15 * (4 / 7) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      linarith only [hs, mul_le_mul_of_nonneg_right pi_lt_d2.le hp.le]
    linarith only [pow_le_pow_left₀ (by positivity) ht 2, sq_nonneg (π / (N : ℝ))]
  have ht : 17 / 25 ≤ π ^ 2 / 12 * (1 - 1 / (L : ℝ) ^ 2) *
      (1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60) := by
    refine le_trans (b := 3.14 ^ 2 / 12 * (15 / 16) * (89 / 100)) (by norm_num) ?_
    have hpos : 0 ≤ 1 - 1 / (L : ℝ) ^ 2 := le_trans (by norm_num) h₁
    have hpos' : 0 ≤ 1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60 := le_trans (by norm_num) h₂
    gcongr
    exact pi_gt_d2.le
  have hv := (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ (L : ℝ) ^ 3 / (N : ℝ) ^ 2)).trans (maximumGap_uniform_lower hl (by omega))
  have hz : cubicLoss N L ≤ 1 - 17 / 25 := by
    unfold cubicLoss
    field_simp at hv ⊢
    linarith only [hv]
  linarith only [hz, pow_le_pow_left₀ (by norm_num) hc 2]

private theorem loss_large (hu : 4 * N ≤ 7 * L) (hd : 2 ≤ N - L) :
    cubicLoss N L < 7 / 4 * y ^ 2 := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have ht : 4 * (N : ℝ) ≤ 7 * L := by exact_mod_cast hu
  have hx : 2 ≤ d := by rw [← Nat.cast_sub (show L ≤ N by omega)]; exact_mod_cast hd
  have hy : 0 < d := by linarith
  rcases hd.eq_or_lt with h | h
  · have hs : 3 * (N : ℝ) ≤ 5 * L := by exact_mod_cast (show 3 * N ≤ 5 * L by omega)
    refine lt_of_le_of_lt (cubicLoss_omission (r := 1 / 2) (by omega) (by omega)
      (by unfold ManyBody.meanDeficit; nlinarith)) ?_
    field_simp
    linarith only [pow_le_pow_left₀ (by positivity) hs 2, pow_pos hp 2]
  have hg : 3 ≤ d := by rw [← Nat.cast_sub (show L ≤ N by omega)]; exact_mod_cast h
  refine lt_of_le_of_lt (cubicLoss_omission (r := 16 / 27) (by omega) (by omega)
    (by unfold ManyBody.meanDeficit; nlinarith)) ?_
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) ht 2, pow_pos hp 2]

/-- Away from the last two ranges, there is slack in both sharp bounds. -/
theorem cubicLoss_upper_of_two_le (hl : 2 ≤ L) (hd : 2 ≤ N - L) :
    cubicLoss N L < 7 / 4 * y ^ 2 :=
  (le_total (7 * L) (4 * N)).elim (loss_small hl) (fun h ↦ loss_large h hd)

/-- Exact loss with one omission. -/
theorem cubicLoss_omit_one (hl : 2 ≤ L) (hd : L + 1 = N) :
    cubicLoss N L = 1 / (L : ℝ) ^ 2 := by
  have hu : L ≤ N := by omega
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (N : ℝ) = L + 1 := by exact_mod_cast hd.symm
  have ht := (maximumGap_long_error (hl.trans hu) hu).2
  have hh : (N : ℝ) - L - 1 = 0 := by linarith
  simp only [hh, mul_zero, zero_div, sub_nonpos] at ht
  rw [cubicLoss, le_antisymm ht (maximumGap_long_lower hu), longGap, he]
  field_simp
  ring

private theorem cubicLoss_sharp {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 4)
    (hN : m ≤ N) (hl : 2 ≤ L) (hu : L ≤ N) :
    cubicLoss N L ≤ ((m : ℝ) / (m - 1) * y) ^ 2 ∧
    (cubicLoss N L = ((m : ℝ) / (m - 1) * y) ^ 2 ↔ L = N ∨ (N = m ∧ L + 1 = m)) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hu.eq_or_lt with he | he
  · subst L
    simp [cubicLoss, maximumGap_full (NeZero.pos N), show (N : ℝ) ^ 2 * N / (N : ℝ) ^ 3 = 1
      by field_simp]
  by_cases hd : L + 1 = N
  · have hc : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have h₁ : (N : ℝ) = L + 1 := by exact_mod_cast hd.symm
    have h₂ : (N : ℝ) - L = 1 := by linarith
    rw [cubicLoss_omit_one hl hd, h₂]
    rcases hN.eq_or_lt with rfl | ht
    · have h₃ : (m : ℝ) - 1 = L := by linarith
      rw [h₃, mul_one_div, div_right_comm, div_self (by linarith : (m : ℝ) ≠ 0)]
      simp [hd]
    have hs : (1 / (L : ℝ)) ^ 2 < ((m : ℝ) / (m - 1) * (1 / N)) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by decide)
      have := sub_pos.mpr hc
      field_simp
      linarith [congrArg ((m : ℝ) * ·) h₁, Nat.cast_lt (α := ℝ) |>.mpr ht]
    rw [div_pow, one_pow] at hs
    exact ⟨hs.le, iff_of_false hs.ne (by omega)⟩
  have hv := cubicLoss_upper_of_two_le hl (by omega : 2 ≤ N - L)
  have hc : 7 / 4 ≤ ((m : ℝ) / (m - 1)) ^ 2 := by interval_cases m <;> norm_num
  have hs := hv.trans_le (mul_le_mul_of_nonneg_right hc (sq_nonneg y))
  rw [← mul_pow] at hs
  exact ⟨hs.le, iff_of_false hs.ne (by omega)⟩

/-- **Best universal upper coefficient**, attained away from full range
only by the three-site nearest-neighbour problem. -/
theorem cubicLoss_upper (hl : 2 ≤ L) (hu : L ≤ N) :
    cubicLoss N L ≤ 9 / 4 * y ^ 2 ∧
      (cubicLoss N L = 9 / 4 * y ^ 2 ↔ L = N ∨ (N = 3 ∧ L = 2)) := by
  by_cases h : 3 ≤ N
  · have ht := cubicLoss_sharp le_rfl (by decide) h hl hu
    rw [mul_pow] at ht
    norm_num at ht
    exact ht
  have he : L = N := by omega
  subst L
  simp [cubicLoss, maximumGap_full (NeZero.pos N), show (N : ℝ) ^ 2 * N / (N : ℝ) ^ 3 = 1
    by have := NeZero.pos N; field_simp]

/-- For four or more sites, the best coefficient drops to `16/9`. -/
theorem cubicLoss_upper_four (hN : 4 ≤ N) (hl : 2 ≤ L) (hu : L ≤ N) :
    cubicLoss N L ≤ 16 / 9 * y ^ 2 ∧
      (cubicLoss N L = 16 / 9 * y ^ 2 ↔ L = N ∨ (N = 4 ∧ L = 3)) := by
  have ht := cubicLoss_sharp (by decide) le_rfl hN hl hu
  rw [mul_pow] at ht
  norm_num at ht
  exact ht

end MPSTensor.WState
