/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.ExplicitThresholds
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The scale of the amplified collar

The fixed amplification parameters give a radius exponent strictly smaller
than the geometric separation exponent. Consequently the collar width and
twice any admissible radius are negligible compared with that separation
scale. The large-scale threshold depends only on the radius constant and the
desired fraction of the separation scale, not on the domain or cut, and is given
explicitly by `collarRadiusThreshold`.

## References

OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Proposition 10.2, `eq:amplification-exponents` and
`eq:amplification-radius`; the final paragraph of its proof.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Filter
open scoped Topology

namespace TNLean.PEPS.AreaLaw.Exponents

/-- The exponent of the amplification radius. Source: Proposition 10.2,
`eq:amplification-radius`. -/
def radiusExponent : ℚ := (1 - amplificationEpsilon) / alpha

/-- The fixed parameters leave a strict gap between both collar exponents and
the geometric separation exponent. Source: the last paragraph of the proof
of Proposition 10.2, `eq:amplification-radius`. -/
theorem radius_exponent_gaps :
    0 < radiusExponent ∧ 1 - amplificationEpsilon < radiusExponent ∧ radiusExponent < beta := by
  norm_num [radiusExponent, amplificationEpsilon, alpha, amplificationPower, beta, boxError]

private theorem tendsto_powerRatio_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  simpa only [Function.comp_apply, neg_sub] using Real.rpow_sub hn' a b

/-- The sum of the collar scale and twice the radius scale is negligible
relative to the geometric separation scale. Source: Proposition 10.2,
`eq:amplification-radius`, and the last paragraph of its proof. -/
theorem collar_radius_scale_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (1 - (amplificationEpsilon : ℝ)) +
        2 * C * (n : ℝ) ^ (radiusExponent : ℝ)) / (n : ℝ) ^ (beta : ℝ))
      atTop (𝓝 0) := by
  have ha : 1 - (amplificationEpsilon : ℝ) < (beta : ℝ) := by
    exact_mod_cast radius_exponent_gaps.2.1.trans radius_exponent_gaps.2.2
  have hg : (radiusExponent : ℝ) < (beta : ℝ) := by
    exact_mod_cast radius_exponent_gaps.2.2
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
    (tendsto_powerRatio_zero ha).add ((tendsto_powerRatio_zero hg).const_mul (2 * C))

/-- The explicit collar radius threshold: the larger of `2` and the ceiling of the two
power-ratio thresholds at `η / 4` for `n^(1-ε) ≤ (η / 4) n^β` and
`2 max(C, 0) n^((1-ε)/α) ≤ (η / 4) n^β`. The exponent gaps are `β - (1 - ε) = 8 · 10⁻⁶` and
`β - (1 - ε)/α = 7.00001 · 10⁻⁶`. Source: Proposition 10.2, `eq:amplification-radius`,
`09-amplification.tex`, lines 274–278 and 566–569. -/
noncomputable def collarRadiusThreshold (C η : ℝ) : ℕ :=
  max 2 ⌈max (Real.powerRatioThreshold 1 (η / 4) ((beta : ℝ) - (1 - (amplificationEpsilon : ℝ))))
    (Real.powerRatioThreshold (2 * max C 0) (η / 4) ((beta : ℝ) - (radiusExponent : ℝ)))⌉₊

/-- From the explicit threshold `collarRadiusThreshold C η` on, the rounded collar width plus
twice every radius `r ≤ C n^((1-ε)/α)` is less than `η n^β`. Source: Proposition 10.2,
`eq:amplification-radius`, `09-amplification.tex`, lines 274–278 and 566–569. -/
theorem collar_radius_lt_of_collarRadiusThreshold_le {C η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : collarRadiusThreshold C η ≤ n) (r : ℕ)
    (hr : (r : ℝ) ≤ C * (n : ℝ) ^ (radiusExponent : ℝ)) :
    (⌊(n : ℝ) ^ (1 - (amplificationEpsilon : ℝ))⌋₊ : ℝ) + 2 * r <
      η * (n : ℝ) ^ (beta : ℝ) := by
  have ha : 1 - (amplificationEpsilon : ℝ) < (beta : ℝ) := by
    exact_mod_cast radius_exponent_gaps.2.1.trans radius_exponent_gaps.2.2
  have hg : (radiusExponent : ℝ) < (beta : ℝ) := by
    exact_mod_cast radius_exponent_gaps.2.2
  have hn' : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) ((le_max_left _ _).trans hn)
  have hsum := Real.add_mul_rpow_le_mul_rpow_of_le (x := (n : ℝ)) zero_le_one
    (by positivity : (0 : ℝ) ≤ 2 * max C 0) (half_pos hη) ha hg
    (by rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num]
        exact Nat.ceil_le.mp ((le_max_right _ _).trans hn))
  have hfloor := Nat.floor_le
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - (amplificationEpsilon : ℝ)))
  have hrC : (r : ℝ) ≤ max C 0 * (n : ℝ) ^ (radiusExponent : ℝ) := hr.trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hn'.le _))
  have hβ := Real.rpow_pos_of_pos hn' (beta : ℝ)
  nlinarith only [hsum, hfloor, hrC, hβ, hη]

/-- One threshold controls the rounded collar width and every radius with the
given power bound. The threshold depends only on `C` and `η`. Source:
Proposition 10.2, `eq:amplification-radius`, final paragraph of its proof. -/
theorem exists_collar_radius_threshold (C η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ r : ℕ,
      (r : ℝ) ≤ C * (n : ℝ) ^ (radiusExponent : ℝ) →
      (⌊(n : ℝ) ^ (1 - (amplificationEpsilon : ℝ))⌋₊ : ℝ) + 2 * r <
        η * (n : ℝ) ^ (beta : ℝ) :=
  ⟨_, le_max_left _ _, fun _ hn => collar_radius_lt_of_collarRadiusThreshold_le hη hn⟩

/-- The rounded collar plus twice any eventually admissible radius is of smaller
order than the separation scale. Source: Proposition 10.2,
`eq:amplification-radius`, final paragraph of its proof. -/
theorem collar_add_radius_isLittleO (C : ℝ) (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, (r n : ℝ) ≤ C * (n : ℝ) ^ (radiusExponent : ℝ)) :
    (fun n : ℕ ↦ (⌊(n : ℝ) ^ (1 - (amplificationEpsilon : ℝ))⌋₊ : ℝ) + 2 * r n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (beta : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun η hη ↦ ?_
  obtain ⟨N, _, hN⟩ := exists_collar_radius_threshold C η hη
  filter_upwards [eventually_ge_atTop N, hr] with n hn hrn
  have hnonneg : 0 ≤
      (⌊(n : ℝ) ^ (1 - (amplificationEpsilon : ℝ))⌋₊ : ℝ) + 2 * r n := by
    positivity
  simpa only [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (beta : ℝ))] using
    (hN n hn (r n) hrn).le

end TNLean.PEPS.AreaLaw.Exponents
