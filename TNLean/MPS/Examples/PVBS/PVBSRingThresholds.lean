/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingNumber
public import TNLean.Algebra.MinimumInterval

/-!
# Particle-addition thresholds of a PVBS ring

The successive differences of the exact fixed-number minima have
a simple cosine formula. They are nondecreasing, and strictly increasing
when the effective hopping is nonzero. A field selecting the `k`-particle
sector has a window whose centre and half-width are explicit.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace MPSTensor

variable {N k : ℕ}

/-- Hopping amplitude reduced by the residual twist of the ring. -/
def pvbsEffectiveHopping (q : ℂ) (N : ℕ) : ℝ :=
  2 * ‖q‖ / (1 + ‖q‖ ^ 2) * cos ((q ^ N).arg / N)

/-- Field at which adding the next particle costs zero. -/
def pvbsRingThreshold (q : ℂ) (N k : ℕ) : ℝ :=
  1 - pvbsEffectiveHopping q N * cos ((k + 1 / 2 : ℝ) * (π / N)) / cos (π / N / 2)

/-- Field midway between two consecutive thresholds. -/
def pvbsRingCentre (q : ℂ) (N k : ℕ) : ℝ :=
  1 - pvbsEffectiveHopping q N * cos (k * (π / N))

/-- Half-width of an interior interval of fields with constant particle count. -/
def pvbsRingHalfWidth (q : ℂ) (N k : ℕ) : ℝ :=
  pvbsEffectiveHopping q N * sin (k * (π / N)) * tan (π / N / 2)

private theorem step_lt_pi (hN : 2 ≤ N) : π / N < π :=
  div_lt_self pi_pos (by exact_mod_cast (show 1 < N from hN))

private theorem cos_half_pos (hN : 2 ≤ N) : 0 < cos (π / N / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, show (0 : ℝ) < π / N by positivity],
    by linarith [step_lt_pi hN]⟩

theorem pvbsEffectiveHopping_nonneg (q : ℂ) (hN : 2 ≤ N) : 0 ≤ pvbsEffectiveHopping q N := by
  apply mul_nonneg (by positivity)
  have h : |(q ^ N).arg / N| ≤ π / 2 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ N)]
    exact (div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)).trans
      (div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast hN))
  exact cos_nonneg_of_mem_Icc (abs_le.mp h)

theorem pvbsEffectiveHopping_pos {q : ℂ} (hq : q ≠ 0) (hN : 3 ≤ N) :
    0 < pvbsEffectiveHopping q N := by
  apply mul_pos (by positivity)
  have h : |(q ^ N).arg / N| < π / 2 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ N)]
    exact (div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)).trans_lt
      (div_lt_div_of_pos_left pi_pos (by positivity) (by exact_mod_cast (show 2 < N from hN)))
  exact cos_pos_of_mem_Ioo (abs_lt.mp h)

/-- The cost of adding a particle is the difference of the two
fully minimized sector energies, including the change of parity grid. -/
theorem pvbsRingThreshold_eq_sub (q : ℂ) (hN : 2 ≤ N) (k : ℕ) :
    pvbsRingThreshold q N k =
      pvbsRingSectorEnergy q N (k + 1) - pvbsRingSectorEnergy q N k := by
  let x := π / N
  have hx : 0 < x := by unfold x; positivity
  have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by unfold x; linarith [step_lt_pi hN, pi_pos])
  have hc : 0 < cos (x / 2) := cos_half_pos hN
  have hd : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have he : sin (((k : ℝ) + 1) * x) =
      sin (k * x) + 2 * sin (x / 2) * cos (((k : ℝ) + 1 / 2) * x) := by
    rw [← sub_eq_iff_eq_add', sin_sub_sin]
    ring_nf
  unfold pvbsRingThreshold pvbsEffectiveHopping pvbsRingSectorEnergy
  rw [Nat.cast_add, Nat.cast_one, he, hd]
  change 1 - _ * cos (((k : ℝ) + 1 / 2) * x) / cos (x / 2) =
    _ - (_ - _ * (sin (k * x) * _ / _))
  generalize cos (x / 2) = c at hc ⊢
  generalize sin (x / 2) = b at hs ⊢
  field_simp
  ring

theorem pvbsRingThreshold_zero (q : ℂ) (hN : 2 ≤ N) :
    pvbsRingThreshold q N 0 = 1 - pvbsEffectiveHopping q N := by
  rw [pvbsRingThreshold, Nat.cast_zero, zero_add, one_div, inv_mul_eq_div,
    mul_div_cancel_right₀ _ (cos_half_pos hN).ne']

theorem pvbsRingThreshold_last (q : ℂ) (hN : 2 ≤ N) :
    pvbsRingThreshold q N (N - 1) = 1 + pvbsEffectiveHopping q N := by
  rw [pvbsRingThreshold, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    show ((N : ℝ) - 1 + 1 / 2) * (π / N) = π - π / N / 2 by field_simp; ring,
    cos_pi_sub, mul_neg, neg_div, mul_div_cancel_right₀ _ (cos_half_pos hN).ne', sub_neg_eq_add]

/-- The two adjacent thresholds are the centre plus or minus the
half-width, also when the window collapses. -/
theorem pvbsRingThreshold_pair (q : ℂ) (hN : 2 ≤ N) (hk : 0 < k) :
    pvbsRingThreshold q N (k - 1) = pvbsRingCentre q N k - pvbsRingHalfWidth q N k ∧
      pvbsRingThreshold q N k = pvbsRingCentre q N k + pvbsRingHalfWidth q N k := by
  have hc := cos_half_pos hN
  unfold pvbsRingThreshold pvbsRingCentre pvbsRingHalfWidth
  rw [Nat.cast_sub hk, Nat.cast_one, tan_eq_sin_div_cos,
    show ((k : ℝ) - 1 + 1 / 2) * (π / N) = k * (π / N) - π / N / 2 by ring,
    show ((k : ℝ) + 1 / 2) * (π / N) = k * (π / N) + π / N / 2 by ring, cos_sub, cos_add]
  generalize cos (π / N / 2) = c at hc ⊢
  constructor <;> field_simp <;> ring

theorem pvbsRingHalfWidth_pos {q : ℂ} (h : 0 < pvbsEffectiveHopping q N)
    (hk : 0 < k) (hkN : k < N) : 0 < pvbsRingHalfWidth q N k := by
  have hN : 0 < N := by omega
  have hx : 0 < π / N := by positivity
  have hs : 0 < sin (k * (π / N)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hkN) pi_pos
  exact mul_pos (mul_pos h hs)
    (tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [step_lt_pi (N := N) (by omega)]))

/-- Strict convexity of the fixed-number ground energies. -/
theorem strictMonoOn_pvbsRingThreshold {q : ℂ} (hN : 2 ≤ N)
    (h : 0 < pvbsEffectiveHopping q N) : StrictMonoOn (pvbsRingThreshold q N) (Set.Iio N) := by
  refine strictMonoOn_of_lt_add_one Set.ordConnected_Iio fun j _ _ hj ↦ ?_
  obtain ⟨hl, hr⟩ := pvbsRingThreshold_pair q hN (Nat.succ_pos j)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hl
  rw [Nat.succ_eq_add_one] at hr
  rw [hl, hr]
  linarith [pvbsRingHalfWidth_pos h (Nat.succ_pos j) hj]

theorem monotoneOn_pvbsRingThreshold (q : ℂ) (hN : 2 ≤ N) :
    MonotoneOn (pvbsRingThreshold q N) (Set.Iio N) := by
  rcases (pvbsEffectiveHopping_nonneg q hN).eq_or_lt with he | hp
  · intro i _ j _ _
    simp [pvbsRingThreshold, ← he]
  exact (strictMonoOn_pvbsRingThreshold hN hp).monotoneOn

end MPSTensor
