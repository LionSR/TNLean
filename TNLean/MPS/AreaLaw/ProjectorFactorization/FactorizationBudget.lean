/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainScale
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform error bound for Hastings' three-factor approximation

In gap units set `ρ = max(1,R)`, `Q = chainScale R x`, `ξ = 4ρQ` and
`s = l/ξ`. Use variance `s`, the same time cutoff `s` in both localization
steps and threshold `Q exp(-s/4)`. The spatial exponent is at most `-2Qs/7`
in both steps. Absorbing the remaining powers of `s` or `Qs` gives a
numerical bound `12 Q exp(-s/6)` without increasing the decay length.

These parameter choices and uniform estimates are project results for
Hastings, arXiv:0705.2024v4, Lemma 1, appendix, lines 766–907.
-/

@[expose] public section

open Real
open ManyBody (rangeStep boundaryCommutatorConst)

namespace TNLean.MPS.AreaLaw.Hastings

private theorem sqrt_decay {s : ℝ} (hs : 0 ≤ s) :
    √s * exp (-s / 4) ≤ 2 * exp (-s / 6) := by
  have he : (1 : ℝ) / 2 ≤ √(2 * exp 1 * (1 / 12)) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith [exp_one_gt_d9]
  have h₂ : 1 / √(2 * exp 1 * (1 / 12)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := (sqrt_mul_exp_neg_le (δ := 1 / 12) (by norm_num) hs).trans h₂
  convert mul_le_mul_of_nonneg_right h (exp_pos (-s / 6)).le using 1
  rw [mul_assoc, ← exp_add]
  ring_nf

private theorem linear_decay {s : ℝ} (hs : 0 ≤ s) :
    s * exp (-(9 * s / 28)) ≤ 5 / 2 * exp (-s / 6) := by
  have h := pow_mul_exp_neg_add_le (r := 1 / 6) (δ := 13 / 84) (by norm_num) hs 1
  rw [show -((1 / 6 + 13 / 84 : ℝ) * s) = -(9 * s / 28) by ring,
    show -((1 / 6 : ℝ) * s) = -s / 6 by ring, pow_one, pow_one, Nat.cast_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rw [div_le_iff₀ (by positivity)]
  linarith [exp_one_gt_d9]

/-- The two spectral cutoffs and the interaction-picture time shift. -/
theorem errorBudget_cutoffs_le {s Q c r y : ℝ} (hs : 0 ≤ s) (hQ : 1 ≤ Q)
    (hc' : c ≤ Q ^ 2 / 7) (hr : 0 ≤ r) (hr' : r ≤ √s) (hy : y ≤ -4 * s / 7) :
    2 * (exp (-s / 2) * c + (s * (3 * c * exp y) + 2 * c * (r * exp (-s / 2)))) /
        (Q * exp (-(s / 4))) + √s * (2 * (Q * exp (-(s / 4)))) ≤
      8 * Q * exp (-s / 6) := by
  have hQ0 : 0 < Q := by linarith
  calc
    _ ≤ 2 * (exp (-s / 2) * (Q ^ 2 / 7) +
            (s * (3 * (Q ^ 2 / 7) * exp (-4 * s / 7)) +
              2 * (Q ^ 2 / 7) * (√s * exp (-s / 2)))) /
          (Q * exp (-(s / 4))) + √s * (2 * (Q * exp (-(s / 4)))) := by gcongr
    _ = Q * ((2 / 7 * exp (-s / 4) + 6 / 7 * (s * exp (-(9 * s / 28)))) +
          18 / 7 * (√s * exp (-s / 4))) := by
      rw [show -s / 2 = -s / 4 + -(s / 4) by ring, exp_add,
        show exp (-4 * s / 7) = exp (-(9 * s / 28)) * exp (-(s / 4)) by
          rw [← exp_add]; ring_nf,
        show -s / 4 = -(s / 4) by ring]
      field_simp
      ring
    _ ≤ Q * ((2 / 7 * exp (-s / 6) + 6 / 7 * (5 / 2 * exp (-s / 6))) +
          18 / 7 * (2 * exp (-s / 6))) := by
      have h₁ := linear_decay hs
      have h₂ := sqrt_decay hs
      have h₃ : exp (-s / 4) ≤ exp (-s / 6) := exp_le_exp.mpr (by linarith)
      gcongr
    _ ≤ _ := by linarith [mul_pos hQ0 (exp_pos (-s / 6))]

private theorem quadratic_decay {u : ℝ} (hu : 36 ≤ u) : u ^ 2 ≤ exp (u / 5) := by
  have hh : (36 : ℝ) ^ 2 ≤ exp (36 / 5) := by
    rw [show (36 / 5 : ℝ) = 7 * 1 + 1 / 5 by ring, exp_add,
      show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, exp_natCast_mul]
    have he : (2.718 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 7)
      (add_one_le_exp (1 / 5)) (by norm_num) (by positivity))
  have ht : u ≤ 36 * exp ((u - 36) / 36) := by linarith only [add_one_le_exp ((u - 36) / 36)]
  refine (pow_le_pow_left₀ (by linarith) ht 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [sq (exp _), ← exp_add, ← exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- The boundary localization absorbs an extra power of the interaction
strength using the spatial exponential in `Q s`. -/
theorem errorBudget_boundary_le {s Q ν z : ℝ} (hs : 18 ≤ s) (hQ : 2 ≤ Q)
    (hν' : ν ≤ 3 * s * Q ^ 2 + 2 * (√s * (Q ^ 2 / 7)))
    (hz : z ≤ -2 * (Q * s) / 7) :
    √s * (3 * ν * exp z) ≤ 2 * Q * exp (-s / 6) := by
  have hs₀ : 0 ≤ s := by linarith
  have hQ₀ : 0 < Q := by linarith
  let u := Q * s
  have hsu : 2 * s ≤ u := mul_le_mul_of_nonneg_right hQ hs₀
  have hu : 36 ≤ u := by linarith
  have hr : √s ≤ s / 4 := by
    rw [sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hν : 3 * ν ≤ 10 * s * Q ^ 2 := by
    linarith only [hν', mul_le_mul_of_nonneg_right hr (sq_nonneg Q), mul_nonneg hs₀ (sq_nonneg Q)]
  have he : u ^ 2 * exp z ≤ exp (-s / 6) := by
    refine (mul_le_mul_of_nonneg_right (quadratic_decay hu) (exp_pos z).le).trans ?_
    rw [← exp_add]
    change z ≤ -2 * u / 7 at hz
    exact exp_le_exp.mpr (by linarith)
  calc
    _ ≤ u / 8 * (10 * s * Q ^ 2 * exp z) := by
      have hr' : √s ≤ u / 8 := by linarith
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν (exp_pos z).le)
        (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right hr' (by positivity))
    _ = 5 / 4 * Q * (u ^ 2 * exp z) := by unfold u; ring
    _ ≤ 5 / 4 * Q * exp (-s / 6) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by gcongr; norm_num

/-- The full error budget in units of the gap, with all five contributions.
Use one third of the available distance for each localization radius. -/
theorem lemmaOne_errorBudget (R : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (l k m p : ℕ) (hl : 18 ≤ l / lemmaOneLength R x 1)
    (hk : l ≤ 3 * k + 3 * R + 2) (hp : l ≤ 3 * p + 3 * R + 2) (hm : 2 * m + R ≤ l) :
    let ξ := lemmaOneLength R x 1
    let Q := chainScale R x
    let s := (l : ℝ) / ξ
    let θ := Q * exp (-(s / 4))
    let c := (boundaryCommutatorConst R : ℝ) * x ^ 2
    let r := √(2 * s / π)
    let δ := s * (3 * c * exp (chainTimeRate R x * s - k / rangeStep R)) +
      2 * c * (r * exp (-s ^ 2 / (2 * s)))
    let ν := 2 * (((2 * m + R) * 2 ^ R : ℕ) * x) + 2 * (r * c)
    exp (-s / 2) + 2 * (exp (-s / 2) * c + δ) / θ + √s * (2 * θ) +
      (√s * (3 * ν * exp (chainTimeRate R x * s - p / rangeStep R)) +
        4 * exp (-s ^ 2 / (2 * s))) ≤
      12 * Q * exp (-(l / (6 * ξ))) := by
  intro ξ Q s θ c r δ ν
  have hρ := rangeStep_pos R
  have hξ : ξ = 4 * rangeStep R * Q := by simp [ξ, lemmaOneLength, Q]
  have hξ₀ : 0 < ξ := lemmaOneLength_pos R x 1
  have hQ : 2 ≤ Q := two_le_chainScale R x
  have hQ₀ : 0 < Q := zero_lt_two.trans_le hQ
  change 18 ≤ s at hl
  have hs : 0 < s := by linarith
  have hsξ : (l : ℝ) = s * (4 * rangeStep R * Q) := by
    rw [← hξ]
    exact (div_mul_cancel₀ _ hξ₀.ne').symm
  have hr : r ≤ √s := sqrt_le_sqrt (by
    rw [div_le_iff₀ pi_pos]
    nlinarith only [pi_gt_three, hs])
  have hc : c ≤ Q ^ 2 / 7 := commutator_weight_le R hx
  have hu : 2 * s ≤ Q * s := mul_le_mul_of_nonneg_right hQ hs.le
  have hsp (j : ℕ) (hj : l ≤ 3 * j + 3 * R + 2) :
      chainTimeRate R x * s - j / rangeStep R ≤ -2 * (Q * s) / 7 := by
    have ht : chainTimeRate R x * s ≤ Q * s :=
      mul_le_mul_of_nonneg_right (chainTimeRate_le R x) hs.le
    have hd : 9 / 7 * (Q * s) ≤ j / (rangeStep R : ℝ) := by
      rw [le_div_iff₀ hρ]
      have hj' : (l : ℝ) ≤ 3 * j + 3 * R + 2 := by exact_mod_cast hj
      have h₁ : (R : ℝ) ≤ rangeStep R := by exact_mod_cast ManyBody.le_rangeStep R
      have h₂ : 36 ≤ Q * s := by linarith only [hu, hl]
      linarith only [hsξ, hj', h₁, one_le_rangeStep_cast R, mul_le_mul_of_nonneg_left h₂ hρ.le]
    linarith only [ht, hd]
  have hν : ν ≤ 3 * s * Q ^ 2 + 2 * (√s * (Q ^ 2 / 7)) := by
    unfold ν
    refine add_le_add ?_ ?_
    · push_cast
      have hm' : 2 * (m : ℝ) + R ≤ l := by exact_mod_cast hm
      calc
        _ ≤ 2 * ((l : ℝ) * 2 ^ R * x) := by gcongr
        _ = 8 * s * Q * ((rangeStep R : ℝ) * 2 ^ R * x) := by rw [hsξ]; ring
        _ ≤ 8 * s * Q * (3 / 8 * Q) :=
          mul_le_mul_of_nonneg_left (strip_weight_le R hx) (by positivity)
        _ = _ := by ring
    · have hr₀ : 0 ≤ r := sqrt_nonneg _
      gcongr
  have hg : -s ^ 2 / (2 * s) = -s / 2 := by field_simp
  have he : -(l / (6 * ξ)) = -s / 6 := by unfold s; ring
  unfold δ θ
  rw [hg, he]
  have h₁ := errorBudget_cutoffs_le hs.le (one_le_two.trans hQ) hc (sqrt_nonneg _) hr
    ((hsp k hk).trans (by linarith only [hu]))
  have h₂ := errorBudget_boundary_le hl hQ hν (hsp p hp)
  have h₃ : 5 * exp (-s / 2) ≤ Q * exp (-s / 6) := by
    rw [show -s / 6 = s / 3 + -s / 2 by ring, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hQ, add_one_le_exp (s / 3), hl]) (exp_pos _).le
  linarith only [h₁, h₂, h₃, exp_pos (-s / 2)]

end TNLean.MPS.AreaLaw.Hastings
