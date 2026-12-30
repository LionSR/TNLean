/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ConeScale
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform error bound for Hastings' three-factor approximation

For a localization estimate with prefactor `a`, rate `v` and spatial length `ρ`
in gap units put `Q = max 2 v`, `ξ = 4ρQ` and `W = coneAmplitude R x a v`.
Deduct `coneOffset R ρ` from the available length before forming `s` by
division by `ξ`. Use variance `s`, the same time cutoff `s` in both steps
and threshold `W exp(-s/4)`. The spatial exponent is at most `-4s/7`.
When `12 W exp(-s/6) < 1` the linear and quadratic terms all fit this budget.
For larger errors the zero contraction suffices.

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
theorem errorBudget_cutoffs_le {s Q c r y a : ℝ} (hs : 0 ≤ s) (hQ : 1 ≤ Q)
    (hc' : c ≤ Q ^ 2 / 7) (ha : a * c ≤ 3 * (Q ^ 2 / 7))
    (hr : 0 ≤ r) (hr' : r ≤ √s) (hy : y ≤ -4 * s / 7) :
    2 * (exp (-s / 2) * c + (s * (a * c * exp y) + 2 * c * (r * exp (-s / 2)))) /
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

private theorem quadratic_decay {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * exp (-4 * s / 7) ≤ 48 / 5 * exp (-s / 3) := by
  have h := pow_mul_exp_neg_add_le (r := 1 / 3) (δ := 5 / 21) (by norm_num) hs 2
  rw [show -((1 / 3 + 5 / 21 : ℝ) * s) = -4 * s / 7 by ring,
    show -((1 / 3 : ℝ) * s) = -s / 3 by ring, Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have he : 2.718 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  refine le_trans (b := ((2 : ℝ) / (2.718 * (5 / 21))) ^ 2) ?_ (by norm_num)
  gcongr

/-- The boundary error is quadratic in the energy scale. In the regime
where the target error is below one, the second power is absorbed by the
spatial exponential without charging the energy scale to the length. -/
theorem errorBudget_boundary_le {s W ν z : ℝ} (hs : 18 ≤ s) (hw : 2 ≤ W)
    (htriv : 12 * W * exp (-s / 6) ≤ 1)
    (hν : ν ≤ 10 * s * W ^ 2) (hz : z ≤ -4 * s / 7) :
    √s * (ν * exp z) ≤ 2 * W * exp (-s / 6) := by
  have hs₀ : 0 ≤ s := by linarith
  have hw₀ : 0 < W := by linarith
  have hr : √s ≤ s / 4 := by
    rw [sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  calc
    _ ≤ s / 4 * (10 * s * W ^ 2 * exp (-4 * s / 7)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν
        (exp_pos _).le) (sqrt_nonneg _)).trans ?_
      gcongr
    _ = 5 / 2 * W ^ 2 * (s ^ 2 * exp (-4 * s / 7)) := by ring
    _ ≤ 5 / 2 * W ^ 2 * (48 / 5 * exp (-s / 3)) :=
      mul_le_mul_of_nonneg_left (quadratic_decay hs₀) (by positivity)
    _ = 2 * W * exp (-s / 6) * (12 * W * exp (-s / 6)) := by
      rw [show -s / 3 = -s / 6 + -s / 6 by ring, exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) htriv

private theorem spatial_decay {l j R : ℕ} {ρ v s : ℝ} (hρ : 1 ≤ ρ) (hs : 18 ≤ s)
    (hl : (l : ℝ) = s * (4 * ρ * max 2 v) + coneOffset R ρ)
    (hj : l ≤ 3 * j + 3 * R + 2) :
    v * s - j / ρ ≤ -4 * s / 7 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hs₀ : 0 < s := by linarith
  have hu : 2 * s ≤ max 2 v * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀.le
  have ht := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) v) hs₀.le
  have hd : 9 / 7 * (max 2 v * s) ≤ j / ρ := by
    rw [le_div_iff₀ hρ₀]
    have hj' : (l : ℝ) ≤ 3 * j + 3 * R + 2 := by exact_mod_cast hj
    have h₁ : (R : ℝ) ≤ rangeStep R := by exact_mod_cast ManyBody.le_rangeStep R
    have h₂ : 36 ≤ max 2 v * s := by linarith only [hu, hs]
    unfold coneOffset at hl
    linarith only [hl, hj', h₁, hρ, mul_le_mul_of_nonneg_left h₂ hρ₀.le]
  linarith only [ht, hd, hu]

private theorem buffer_energy {l m R : ℕ} {x ρ v s : ℝ} (hx : 0 ≤ x)
    (hr : ρ ≤ rangeStep R) (hs : 18 ≤ s)
    (hl : (l : ℝ) = s * (4 * ρ * max 2 v) + coneOffset R ρ) (hm : 2 * m + R ≤ l) :
    2 * (((2 * m + R) * 2 ^ R : ℕ) * x) ≤ 3 * s * max (chainScale R x) (max 2 v) ^ 2 := by
  let T := max (chainScale R x) (max 2 v)
  have hs₀ : 0 ≤ s := by linarith
  have hq : 2 ≤ max 2 v := le_max_left _ _
  have ht : max 2 v ≤ T := le_max_right _ _
  have ht₀ := zero_lt_two.trans_le (hq.trans ht)
  have hl' : (l : ℝ) ≤ s * (4 * rangeStep R * max 2 v) := by
    unfold coneOffset at hl
    have hu : 3 ≤ 4 * max 2 v * s := by nlinarith only [hs, hq]
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]
  have hm' : 2 * (m : ℝ) + R ≤ l := by exact_mod_cast hm
  push_cast
  calc
    _ ≤ 2 * (s * (4 * rangeStep R * T) * 2 ^ R * x) := by
      gcongr
      exact hm'.trans (hl'.trans (by gcongr))
    _ = 8 * s * T * ((rangeStep R : ℝ) * 2 ^ R * x) := by ring
    _ ≤ 8 * s * T * (3 / 8 * T) := mul_le_mul_of_nonneg_left
      ((strip_weight_le R hx).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (by positivity)
    _ = _ := by unfold T; ring

/-- The full five-term error budget in gap units for an arbitrary time
cone. The large-energy regime is handled by the threshold `W exp(-s/4)`. -/
theorem lemmaOne_errorBudget (R : ℕ) {x a v ρ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hρ : 1 ≤ ρ) (hr : ρ ≤ rangeStep R)
    (l k m p : ℕ) (hk : l ≤ 3 * k + 3 * R + 2) (hp : l ≤ 3 * p + 3 * R + 2)
    (hm : 2 * m + R ≤ l) :
    let W := coneAmplitude R x a v
    let s := ((l : ℝ) - coneOffset R ρ) / coneLength ρ v
    let θ := W * exp (-(s / 4))
    let c := (boundaryCommutatorConst R : ℝ) * x ^ 2
    let r := √(2 * s / π)
    let δ := s * (a * c * exp (v * s - k / ρ)) + 2 * c * (r * exp (-s ^ 2 / (2 * s)))
    let ν := 2 * (((2 * m + R) * 2 ^ R : ℕ) * x) + 2 * (r * c)
    12 * W * exp (-s / 6) < 1 →
      exp (-s / 2) + 2 * (exp (-s / 2) * c + δ) / θ + √s * (2 * θ) +
        (√s * (a * ν * exp (v * s - p / ρ)) + 4 * exp (-s ^ 2 / (2 * s))) ≤
        12 * W * exp (-s / 6) := by
  intro W s θ c r δ ν hsmall
  have hW : 2 ≤ W := two_le_coneAmplitude R x a v
  have hl : 18 ≤ s := le_of_not_ge (fun hs ↦
    hsmall.not_ge (one_le_error_of_le_eighteen hW hs))
  have hs : 0 < s := by linarith
  have hsξ : (l : ℝ) = s * (4 * ρ * max 2 v) + coneOffset R ρ := by
    rw [← coneLength, ← sub_eq_iff_eq_add]
    exact (div_mul_cancel₀ _ (coneLength_pos hρ v).ne').symm
  have hr' : r ≤ √s := sqrt_le_sqrt (by
    rw [div_le_iff₀ pi_pos]
    nlinarith only [pi_gt_three, hs])
  have hr₀ : 0 ≤ r := sqrt_nonneg _
  let T := max (chainScale R x) (max 2 v)
  have hT : 0 < T := (chainScale_pos R x).trans_le (le_max_left _ _)
  have hc : c ≤ T ^ 2 / 7 := by
    refine (commutator_weight_le R hx).trans ?_
    have := chainScale_pos R x
    unfold T
    gcongr
    exact le_max_left _ _
  have hc' : c ≤ W ^ 2 / 7 := by
    have ht : T ≤ W := max_le_coneAmplitude R x a v
    exact hc.trans (by gcongr)
  have haw : a * T ^ 2 ≤ 3 * W ^ 2 := coneAmplitude_sq R x a v
  have hac : a * c ≤ 3 * (W ^ 2 / 7) := by
    refine (mul_le_mul_of_nonneg_left hc ha).trans ?_
    linarith only [haw]
  have hν : a * ν ≤ 10 * s * W ^ 2 := by
    have hr₂ : √s ≤ s / 4 := by
      rw [sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hν' : ν ≤ 3 * s * T ^ 2 + 2 * (√s * (T ^ 2 / 7)) :=
      add_le_add (buffer_energy hx hr hl hsξ hm) (by gcongr)
    refine (mul_le_mul_of_nonneg_left hν' ha).trans ?_
    linarith only [mul_le_mul_of_nonneg_left haw hs.le, mul_le_mul_of_nonneg_left
      hr₂ (mul_nonneg ha (sq_nonneg T)), mul_nonneg hs.le (sq_nonneg W)]
  have hg : -s ^ 2 / (2 * s) = -s / 2 := by field_simp
  have h₁ := errorBudget_cutoffs_le hs.le (one_le_two.trans hW) hc' hac hr₀ hr'
    (spatial_decay hρ hl hsξ hk)
  have h₂ := errorBudget_boundary_le hl hW hsmall.le hν (spatial_decay hρ hl hsξ hp)
  have h₃ : 5 * exp (-s / 2) ≤ W * exp (-s / 6) := by
    rw [show -s / 6 = s / 3 + -s / 2 by ring, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hW, add_one_le_exp (s / 3), hl]) (exp_pos _).le
  unfold δ θ
  rw [hg]
  linarith only [h₁, h₂, h₃, exp_pos (-s / 2)]

end TNLean.MPS.AreaLaw.Hastings
