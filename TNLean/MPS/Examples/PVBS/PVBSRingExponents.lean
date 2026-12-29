/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingApproximation
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.NumberTheory.Transcendental.Liouville.Residual
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.Topology.Instances.Irrational

/-!
# Arithmetic of the critical PVBS gap

The rational-approximation exponent of the hopping phase in turns
determines the subsequential gap exponent, with a factor of two. The
Hurwitz estimate gives a universal subsequence at the inverse fourth
power for every irrational phase. Almost every phase has no larger
exponent. A residual set of phases admits arbitrarily high exponents.

All statements concern the true finite-volume gap above the entire
zero-energy space. The arithmetic inputs are Mathlib's Hurwitz theorem
and measure and category theorems for Liouville numbers.
-/

@[expose] public section

open Real Filter MeasureTheory
open scoped Topology

namespace MPSTensor

private theorem denom_sq {n : ℕ} (p : ℝ) :
    (n : ℝ) ^ (2 * p) = ((n : ℝ) ^ p) ^ 2 := by
  rw [mul_comm]
  simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (Nat.cast_nonneg n : (0 : ℝ) ≤ n) p 2

/-- The approximation exponent is exactly half the subsequential gap
exponent. Constants in the estimates are allowed and lengths are
arbitrarily large. This statement includes rational phases. -/
theorem liouvilleWith_iff_pvbsRingGap (x p : ℝ) :
    LiouvilleWith p x ↔ ∃ C : ℝ, 0 < C ∧
      ∃ᶠ n : ℕ in atTop, pvbsRingGap (pvbsCriticalPhase x) n < C / (n : ℝ) ^ (2 * p) := by
  constructor
  · intro h
    obtain ⟨C, hC, h⟩ := h.exists_pos
    refine ⟨2 * π ^ 2 * C ^ 2, by positivity, ((eventually_ge_atTop 2).and_frequently h).mono ?_⟩
    rintro n ⟨hn, _, m, hm, hlt⟩
    rw [denom_sq, mul_div_assoc, ← div_pow]
    exact (pvbsRingGap_le_sq_approximation x hn m hm).trans_lt
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 2 ≠ 0))
        (by positivity))
  rintro ⟨C, hC, h⟩
  refine ⟨√C, ((eventually_ge_atTop 2).and_frequently h).mono ?_⟩
  rintro n ⟨hn, hlt⟩
  obtain ⟨m, hm, hle⟩ := exists_sq_approximation_le_pvbsRingGap x hn
  refine ⟨m, hm, (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp ?_⟩
  rw [div_pow, sq_sqrt hC.le, ← denom_sq]
  exact lt_of_le_of_lt (by linarith only [hle, sq_nonneg |x - m / (n : ℝ)|]) hlt

/-- The phases admitting subsequences below every inverse power are
exactly the Liouville numbers in turns. -/
theorem liouville_iff_pvbsRingGap (x : ℝ) :
    Liouville x ↔ ∀ p : ℝ, ∃ᶠ n : ℕ in atTop,
      pvbsRingGap (pvbsCriticalPhase x) n < 1 / (n : ℝ) ^ p := by
  rw [← forall_liouvilleWith_iff]
  constructor
  · intro h p
    obtain ⟨C, _, hC⟩ := (liouvilleWith_iff_pvbsRingGap x ((p + 1) / 2)).mp (h _)
    have hn : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)
    refine (((eventually_gt_atTop 0).and hn).and_frequently hC).mono ?_
    rintro n ⟨⟨hn, hc⟩, he⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply he.trans
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), rpow_add hn', rpow_one]
    field_simp
    exact hc
  exact fun h p ↦ (liouvilleWith_iff_pvbsRingGap x p).mpr ⟨1, one_pos, h (2 * p)⟩

private theorem exists_hurwitz_den {x : ℝ} (hx : Irrational x) (M : ℕ) :
    ∃ t : ℚ, M < t.den ∧ |x - (t : ℝ)| < 1 / (√5 * (t.den : ℝ) ^ 2) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hfar⟩ := (hpos.and
    ((hx.eventually_forall_le_dist_cast_rat_of_den_le M).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨q, hq, hlt⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
  obtain ⟨t, ht, hcloser⟩ :=
    Hurwitz.exists_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_and_lt_of_irrational hx q
  refine ⟨t, lt_of_not_ge fun h ↦ ?_, ht⟩
  have hle := hfar t h
  rw [Real.dist_eq] at hle
  rw [abs_of_neg (sub_neg.mpr hq)] at hcloser
  linarith only [hle, hcloser, hlt]

/-- **Hurwitz subsequence.** Every irrational phase has arbitrarily
large rings with gap strictly below `2π²/(5N⁴)`. Conversely, observing
this scaling infinitely often rules out rational phases. -/
theorem irrational_iff_pvbsRingGap_hurwitz (x : ℝ) :
    Irrational x ↔ ∃ᶠ n : ℕ in atTop,
      pvbsRingGap (pvbsCriticalPhase x) n < (2 * π ^ 2 / 5) / (n : ℝ) ^ 4 := by
  constructor
  · intro hx
    rw [frequently_atTop]
    intro M
    obtain ⟨t, ht, h⟩ := exists_hurwitz_den hx (max 1 M)
    have hn : 2 ≤ t.den := by omega
    have hp : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
    refine ⟨t.den, by omega, ?_⟩
    have hle := pvbsRingGap_le_sq_approximation x hn t.num
      (by rw [← Rat.cast_def]; exact hx.ne_rat t)
    rw [← Rat.cast_def] at hle
    refine hle.trans_lt ?_
    calc
      _ < 2 * π ^ 2 * (1 / (√5 * (t.den : ℝ) ^ 2)) ^ 2 := by gcongr
      _ = _ := by
        rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        field_simp
  intro h
  apply LiouvilleWith.irrational (p := 2) _ (by norm_num)
  apply (liouvilleWith_iff_pvbsRingGap x 2).mpr
  refine ⟨2 * π ^ 2 / 5, by positivity, ?_⟩
  simpa only [denom_sq, Real.rpow_two, ← pow_mul, Nat.reduceMul] using h

/-- For Lebesgue almost every phase, the critical ring reaches the
fourth power infinitely often, while every higher power is eventually
too small. -/
theorem ae_pvbsRingGap_exponent :
    ∀ᵐ x : ℝ,
      (∃ᶠ n : ℕ in atTop, pvbsRingGap (pvbsCriticalPhase x) n <
        (2 * π ^ 2 / 5) / (n : ℝ) ^ 4) ∧
      ∀ p : ℝ, 4 < p → ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
        C / (n : ℝ) ^ p ≤ pvbsRingGap (pvbsCriticalPhase x) n := by
  have hxi : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff]
    simpa only [Irrational, not_not, Set.ofPred_mem_eq] using
      (Set.countable_range (Rat.cast : ℚ → ℝ)).measure_zero volume
  filter_upwards [hxi, ae_not_liouvilleWith] with x hx h
  refine ⟨(irrational_iff_pvbsRingGap_hurwitz x).mp hx, fun p hp C hC ↦ ?_⟩
  simp only [← not_lt, ← not_frequently]
  intro he
  apply h (p / 2) (by linarith)
  apply (liouvilleWith_iff_pvbsRingGap x (p / 2)).mpr
  exact ⟨C, hC, by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact he⟩

/-- In the sense of Baire category, arbitrarily high powers occur. -/
theorem residual_pvbsRingGap :
    ∀ᶠ x : ℝ in residual ℝ, ∀ p : ℝ, ∃ᶠ n : ℕ in atTop,
      pvbsRingGap (pvbsCriticalPhase x) n < 1 / (n : ℝ) ^ p :=
  eventually_residual_liouville.mono fun x hx ↦ (liouville_iff_pvbsRingGap x).mp hx

end MPSTensor
