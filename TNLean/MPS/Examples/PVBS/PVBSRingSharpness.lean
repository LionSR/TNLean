/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingExponents
public import Mathlib.NumberTheory.Real.GoldenRatio
import TNLean.Algebra.CycleDirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Optimal fourth-power constant at criticality

The golden-ratio phase attains the largest possible lower limit of the
gap times the fourth power of the ring size among irrational phases.
We combine the integer norm of a quadratic irrational with the cosine
remainder. This is a project sharpness result for finite PVBS rings.
-/

@[expose] public section

open Real Filter
open scoped goldenRatio Topology

namespace MPSTensor

private theorem hurwitz_frequently {x : ℝ} (hx : Irrational x) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 * pvbsRingGap (pvbsCriticalPhase x) n ≤ 2 * π ^ 2 / 5 := by
  refine ((eventually_gt_atTop 0).and_frequently
    ((irrational_iff_pvbsRingGap_hurwitz x).mp hx)).mono ?_
  rintro n ⟨hn, h⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity)).mp h).le

/-- Every irrational phase gives a lower limit bounded by the Hurwitz
constant of the ring gap. -/
theorem liminf_pow_four_mul_pvbsRingGap_le {x : ℝ} (hx : Irrational x) :
    liminf (fun n : ℕ ↦ (n : ℝ) ^ 4 * pvbsRingGap (pvbsCriticalPhase x) n) atTop ≤
      2 * π ^ 2 / 5 := by
  refine liminf_le_of_frequently_le (hurwitz_frequently hx) (isBoundedUnder_of_eventually_ge
    (a := 0) ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact mul_nonneg (by positivity) (pvbsRingGap_pos _ hn).le

private theorem golden_approximation {n : ℕ} (hn : 0 < n) (k : ℤ) :
    1 ≤ (n : ℝ) ^ 2 * |φ - k / (n : ℝ)| * (√5 + |φ - k / (n : ℝ)|) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := k / (n : ℝ)
  have ha : φ ≠ a := by simpa [a] using goldenRatio_irrational.ne_rational k n
  have hb : ψ ≠ a := by simpa [a] using goldenConj_irrational.ne_rational k n
  let r : ℤ := k ^ 2 - k * n - (n : ℤ) ^ 2
  have hr : (r : ℝ) = (n : ℝ) ^ 2 * (φ - a) * (ψ - a) := by
    rw [mul_assoc, show (φ - a) * (ψ - a) = a ^ 2 - (φ + ψ) * a + φ * ψ by ring,
      goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj]
    unfold r a
    push_cast
    field_simp
    ring
  have hr0 : r ≠ 0 := by
    apply (Int.cast_ne_zero (α := ℝ)).mp
    rw [hr]
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
  have h1 : 1 ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
  rw [hr, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)] at h1
  have hdist := abs_sub_le ψ φ a
  rw [abs_sub_comm ψ φ, goldenRatio_sub_goldenConj, abs_of_nonneg (sqrt_nonneg _)] at hdist
  exact h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))

private theorem golden_scaled_arg {n : ℕ} (hn : 0 < n) :
    2 * π / (√5 + 1 / (2 * (n : ℝ))) ≤
      (n : ℝ) * |(pvbsCriticalPhase φ ^ n).arg| := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk⟩ := exists_arg_pvbsCriticalPhase_pow φ n
  have he : |(pvbsCriticalPhase φ ^ n).arg| =
      2 * π * n * |φ - k / (n : ℝ)| := by
    rw [hk, abs_mul, abs_of_pos two_pi_pos,
      show (n : ℝ) * φ - k = (n : ℝ) * (φ - k / (n : ℝ)) by field_simp,
      abs_mul, abs_of_pos hn']
    ring
  have hδ : |φ - k / (n : ℝ)| ≤ 1 / (2 * n : ℝ) := by
    have h := Complex.abs_arg_le_pi (pvbsCriticalPhase φ ^ n)
    rw [he] at h
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ pi_pos
    linarith only [h]
  rw [he, div_le_iff₀ (by positivity)]
  have ha := golden_approximation hn k
  have hb := mul_le_mul_of_nonneg_left (add_le_add_right hδ (√5))
    (show 0 ≤ (n : ℝ) ^ 2 * |φ - k / (n : ℝ)| by positivity)
  linarith only [mul_le_mul_of_nonneg_left (ha.trans hb) two_pi_pos.le]

private theorem scaled_cos_lower (x : ℝ) (hx : |x| ≤ π) {n : ℝ} (hn : 0 < n) :
    (1 / 2 - (π / n) ^ 2 / 24) * (n * |x|) ^ 2 ≤ n ^ 4 * (1 - cos (x / n)) := by
  have he := (Real.one_sub_cos_scaled_error x hn).2
  have h1 : x ^ 2 ≤ π ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
  rw [mul_pow, sq_abs]
  field_simp at he ⊢
  linarith only [he, h2]

/-- Explicit finite-volume approach to the optimal fourth-power lower
limit at the golden ratio. -/
theorem goldenRatio_pvbsRingGap_lower {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 - (π / n) ^ 2 / 24) * (2 * π / (√5 + 1 / (2 * (n : ℝ)))) ^ 2 ≤
      (n : ℝ) ^ 4 * pvbsRingGap (pvbsCriticalPhase φ) n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hq : pvbsCriticalPhase φ ^ n ≠ 1 := by
    rw [Ne, pvbsCriticalPhase_pow_eq_one_iff φ hp]
    rintro ⟨m, hm⟩
    exact goldenRatio_irrational.ne_rational m n (by simpa using hm)
  have hθ : π / (n : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_le_four])
  have hc : 0 ≤ 1 / 2 - (π / (n : ℝ)) ^ 2 / 24 := by
    nlinarith only [hθ, (by positivity : 0 ≤ π / (n : ℝ))]
  rw [pvbsRingGap, ite_eq_right hq, norm_pvbsCriticalPhase]
  rw [show 2 * (1 : ℝ) / (1 + 1 ^ 2) = 1 by norm_num, one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (golden_scaled_arg hp) 2) hc) ?_
  exact scaled_cos_lower _ (Complex.abs_arg_le_pi _) (Nat.cast_pos.mpr hp)

/-- The universal constant `2π²/5` cannot be reduced. The golden-ratio
phase attains it as a lower limit. -/
theorem liminf_pow_four_mul_pvbsRingGap_goldenRatio :
    liminf (fun n : ℕ ↦ (n : ℝ) ^ 4 * pvbsRingGap (pvbsCriticalPhase φ) n) atTop =
      2 * π ^ 2 / 5 := by
  refine le_antisymm (liminf_pow_four_mul_pvbsRingGap_le goldenRatio_irrational) ?_
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 - (π / n) ^ 2 / 24) *
      (2 * π / (√5 + 1 / (2 * (n : ℝ)))) ^ 2) atTop (𝓝 (2 * π ^ 2 / 5)) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    have h₁ := ((h.const_div_atTop π).pow 2).div_const 24
    have h₂ := ((h.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop 1).const_add (√5)
    have hd := (tendsto_const_nhds (x := 2 * π)).div h₂ (by positivity)
    convert (h₁.const_sub (1 / 2)).mul (hd.pow 2) using 2
    norm_num
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  rw [← ht.liminf_eq]
  exact liminf_le_liminf ((eventually_ge_atTop 2).mono fun _ ↦ goldenRatio_pvbsRingGap_lower)
    ht.isBoundedUnder_ge (IsCoboundedUnder.of_frequently_le
      (hurwitz_frequently goldenRatio_irrational))


/-- An explicit uniform inverse-square lower bound at any rational
phase, including the multiples of its denominator. -/
theorem pvbsRingGap_rational_lower (a : ℤ) {b n : ℕ} (hb : 0 < b) (hn : 2 ≤ n) :
    4 / (b : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase (a / (b : ℝ))) n := by
  have hn' : (0 : ℝ) < n := by positivity
  have hb' : (0 : ℝ) < b := by positivity
  obtain ⟨m, hm, h⟩ := exists_sq_approximation_le_pvbsRingGap (a / (b : ℝ)) hn
  have hne : a * (n : ℤ) - m * b ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast mt (div_eq_div_iff hb'.ne' hn'.ne').mpr hm
  have hi : 1 ≤ |(a : ℝ) * n - m * b| := by exact_mod_cast Int.one_le_abs hne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hsq := pow_le_pow_left₀ (by norm_num) hi 2
  rw [sq_abs, one_pow] at hsq
  rw [sq_abs]
  field_simp
  linarith only [hsq]

/-- The scaled gaps are uniformly bounded away from zero exactly at
rational phases. The upper bound is always `π²`. -/
theorem rational_iff_pvbsRingGap_inverse_square (x : ℝ) :
    (∃ r : ℚ, (r : ℝ) = x) ↔ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c ≤ (n : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) n := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [Rat.cast_def]
    exact ⟨4 / (r.den : ℝ) ^ 2, by positivity, fun _ ↦ pvbsRingGap_rational_lower r.num r.den_pos⟩
  rintro ⟨c, hc, h⟩
  by_contra hx
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_pow₀
    (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hc
  obtain ⟨n, ⟨hn, hlt⟩, hu⟩ := (((eventually_ge_atTop 2).and
    (ht.eventually (eventually_gt_atTop (2 * π ^ 2 / 5)))).and_frequently
    (hurwitz_frequently (show Irrational x from hx))).exists
  exact (not_lt.mpr hu) (by
    linarith only [hlt, mul_le_mul_of_nonneg_right (h n hn) (sq_nonneg (n : ℝ))])

end MPSTensor
