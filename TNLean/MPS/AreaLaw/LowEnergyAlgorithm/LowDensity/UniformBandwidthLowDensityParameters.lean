/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QICLean.Analysis.Real.LogPowerAbsorption
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentTruncationParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters

/-!
# Bandwidth-uniform scalar parameters for low-density filters and approximation

A single universal constant, quantified before the low-density bandwidth `etaLD > 0`, controls
both the additive-bandwidth filter ceiling `ell = ⌈A * v^2 / g + etaLD⌉₊` and the independent
sharp approximation scales `(t, ell)` with `t = C * a + etaLD`. Placing `etaLD` additively in
the window and clipping threshold avoids multiplying `v^3 / g` by `etaLD` and introduces no
singularity as `etaLD → 0`.

These scalar estimates support the bandwidth-uniform low-density improving families, minimum
dimension, regional entropy, and sharp matrix product state approximations for ALVV,
arXiv:1602.08828v2, Theorems `t:aisgapless` (lines 1027–1041) and `thm:al-ld` (lines
1096–1105), and Proposition `prop:albootstrap-ld` (lines 1107–1128).

## Main results

* `Real.exists_uniform_bandwidth_low_density_filter_parameters`: universal filter parameters
  with additive bandwidth shift.
* `Real.uniform_bandwidth_dyadic_residual_le`: dyadic decay of the truncation residual at the
  additive-bandwidth ceiling.
* `Real.log_uniform_bandwidth_filter_count_half_step`: half-step count-logarithm comparison
  for the dyadic minimum-dimension bootstrap.
* `Real.uniform_bandwidth_capped_width_to_deficit`: uniform conversion from capped width to
  explicit energy deficit without a bandwidth multiplier on `1 / v`.
* `Real.exists_uniform_bandwidth_sharp_approximation_parameters`: universal independent scales
  `(t, ell)` for sharp low-density approximation.
* `Real.sharp_uniform_bandwidth_log_count`: logarithmic polynomial-family count bound at the
  bandwidth-uniform sharp window scale.
-/

@[expose] public section

namespace Real

section AdditiveBandwidthFilterParameters

/-- Upper bound on `log (m * ell^2)` at the additive-bandwidth ceiling `ell = ⌈A * v^2 / g + eta⌉₊`.
Auxiliary to `exists_uniform_bandwidth_low_density_filter_parameters`. -/
private lemma log_uniform_filter_base_le {A eta g v : ℝ} {m ell : ℕ}
    (hA : 1 ≤ A) (heta : 0 < eta) (hm : 2 ≤ m) (hg : 0 < g) (hg1 : g ≤ 1)
    (hv : v = 1 + log (m : ℝ) + log (1 / g) + log (1 + eta))
    (hell : ell = ⌈A * v ^ 2 / g + eta⌉₊) :
    A * v ^ 2 / g + eta ≤ (ell : ℝ) ∧
      (ell : ℝ) ≤ (A + 1) * v ^ 2 / g + eta ∧
      A + eta ≤ (ell : ℝ) ∧
      0 < (ell : ℝ) ∧
      log ((m : ℝ) * (ell : ℝ) ^ 2) ≤ (6 + 2 * log (A + 2)) * v := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith only [hmR]
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith only [hmR])
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ log (1 + eta) := log_nonneg (by linarith only [heta])
  have hv1 : 1 ≤ v := by rw [hv]; linarith only [hlogm, hlogg, hlogeta]
  have hvpos : 0 < v := zero_lt_one.trans_le hv1
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hv2g : 1 ≤ v ^ 2 / g := (le_div_iff₀ hg).mpr (by linarith only [hv2, hg1])
  have hnonneg : 0 ≤ A * v ^ 2 / g + eta := by positivity
  have hlow : A * v ^ 2 / g + eta ≤ (ell : ℝ) := by rw [hell]; exact Nat.le_ceil _
  have hup : (ell : ℝ) ≤ (A + 1) * v ^ 2 / g + eta := by
    have hceil : (ell : ℝ) ≤ A * v ^ 2 / g + eta + 1 := by
      rw [hell]; exact (Nat.ceil_lt_add_one hnonneg).le
    have hrew : A * v ^ 2 / g + eta + v ^ 2 / g = (A + 1) * v ^ 2 / g + eta := by ring
    linarith only [hceil, hv2g, hrew]
  have hAeta : A + eta ≤ (ell : ℝ) := by
    have h1 : A ≤ A * (v ^ 2 / g) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv2g (zero_le_one.trans hA)
    have h2 : A * (v ^ 2 / g) = A * v ^ 2 / g := by ring
    linarith only [h1, h2, hlow]
  have hellpos : 0 < (ell : ℝ) := by linarith only [hA, heta, hAeta]
  have hellprod : (ell : ℝ) ≤ (A + 2) * v ^ 2 * (1 + eta) / g := by
    have hetag : eta ≤ eta / g := le_div_self heta.le hg hg1
    have hnum : (A + 1) * v ^ 2 + eta ≤ (A + 2) * v ^ 2 * (1 + eta) := by
      have hp1 : 0 ≤ (A + 1) * v ^ 2 * eta := by positivity
      have hp2 : 0 ≤ (v ^ 2 - 1) * eta := mul_nonneg (by linarith only [hv2]) heta.le
      linarith only [hp1, hp2, sq_nonneg v]
    calc
      (ell : ℝ) ≤ (A + 1) * v ^ 2 / g + eta := hup
      _ ≤ (A + 1) * v ^ 2 / g + eta / g := by linarith only [hetag]
      _ = ((A + 1) * v ^ 2 + eta) / g := by ring
      _ ≤ (A + 2) * v ^ 2 * (1 + eta) / g := div_le_div_of_nonneg_right hnum hg.le
  have hA2pos : 0 < A + 2 := by linarith only [hA]
  have hlogA2 : 0 ≤ log (A + 2) := log_nonneg (by linarith only [hA])
  have hlogell : log (ell : ℝ) ≤ log (A + 2) + 2 * log v + log (1 + eta) + log (1 / g) := by
    calc
      log (ell : ℝ) ≤ log ((A + 2) * v ^ 2 * (1 + eta) / g) := log_le_log hellpos hellprod
      _ = log (A + 2) + 2 * log v + log (1 + eta) + log (1 / g) := by
        rw [log_div (mul_ne_zero (mul_ne_zero hA2pos.ne' (pow_ne_zero 2 hvpos.ne'))
          (by linarith only [heta])) hg.ne',
          log_mul (mul_ne_zero hA2pos.ne' (pow_ne_zero 2 hvpos.ne')) (by linarith only [heta]),
          log_mul hA2pos.ne' (pow_ne_zero 2 hvpos.ne'), log_pow, one_div, log_inv]
        ring
  have hlogv : log v ≤ v := log_le_self hvpos.le
  have hlogA2v : log (A + 2) ≤ log (A + 2) * v := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 hlogA2
  refine ⟨hlow, hup, hAeta, hellpos, ?_⟩
  rw [log_mul hmpos.ne' (pow_ne_zero 2 hellpos.ne'), log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [hv] at *
  linarith only [hlogell, hlogv, hlogm, hlogg, hlogeta, hlogA2v]

/-- One universal constant, quantified before the low-density bandwidth `etaLD > 0`, controls
the additive-bandwidth window scale `ell = ⌈A * v^2 / g + etaLD⌉₊`, the polynomial count
`D = (m * ell^2)^(22 * ell)`, the spectral-window residual, and the Chebyshev suppression
tradeoff. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041. -/
lemma exists_uniform_bandwidth_low_density_filter_parameters :
    ∃ A : ℝ, 100 ≤ A ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (m : ℕ) (w : ℝ), 2 ≤ m → 0 < w →
      let g := min w 1
      let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + etaLD)
      let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
      let D := (m * ell ^ 2) ^ (22 * ell)
      21 ≤ ell ∧ 19 + etaLD ≤ (ell : ℝ) ∧
      log (D : ℝ) ≤ 22 * (6 + 2 * log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
      (∀ eta : ℝ, 0 ≤ eta → eta ≤ etaLD →
        let xi := (288 * exp (11 / 8)) * exp (-((ell : ℝ) - eta) / 8)
        xi ≤ 1 ∧ 2 * (6 + eta) * xi ≤ (1 / 200) * w ^ 2) ∧
      ∀ R : ℝ, 0 < R → R ≤ 7 * (ell : ℝ) →
        (D : ℝ) ^ 12 *
          (4 * exp (-(4 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)))) ≤
            1 / 100000 := by
  let Ktail : ℝ := 691200 * exp (11 / 8)
  have hKtail : 1 ≤ Ktail := by
    have he : 1 ≤ exp (11 / 8 : ℝ) := one_le_exp (by norm_num)
    dsimp only [Ktail]; linarith only [he]
  have hKtailpos : 0 < Ktail := zero_lt_one.trans_le hKtail
  have hlogKtail : 0 ≤ log Ktail := log_nonneg hKtail
  let M : ℝ := max 100 (max (log 400000) (8 * (log Ktail + 2)))
  let c : ℝ := 4 * sqrt (4 / 35)
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨A, hA1, hAM, habsorb⟩ :=
    exists_log_rpow_absorption (264 * (6 + 2 * log 2) + 1) 528 c M (1 / 2)
      (by norm_num) hc (by norm_num)
  have hA100 : 100 ≤ A := (le_max_left _ _).trans hAM
  have hAlog400 : log 400000 ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hAM
  have hAtail : 8 * (log Ktail + 2) ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hAM
  have hAabsorb : 264 * (6 + 2 * log (A + 2)) + 1 ≤ 4 * sqrt (4 * A / 35) := by
    have hlog2 : log (A + 2) ≤ log 2 + log (A + 1) := by
      calc
        log (A + 2) ≤ log (2 * (A + 1)) :=
          log_le_log (by linarith only [hA1]) (by linarith only [hA1])
        _ = log 2 + log (A + 1) := log_mul (by norm_num) (by linarith only [hA1])
    have hsqrt : c * A ^ (1 / 2 : ℝ) = 4 * sqrt (4 * A / 35) := by
      rw [← sqrt_eq_rpow]
      dsimp only [c]
      rw [show 4 * A / 35 = (4 / 35) * A by ring, sqrt_mul (by norm_num)]
      ring
    linarith only [habsorb, hlog2, hsqrt]
  refine ⟨A, hA100, ?_⟩
  intro etaLD hLD m w hm hw g v ell D
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ w := min_le_left _ _
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith only [hmR])
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ log (1 + etaLD) := log_nonneg (by linarith only [hLD])
  have hv1 : 1 ≤ v := by dsimp only [v]; linarith only [hlogm, hlogg, hlogeta]
  have hv0 : 0 ≤ v := zero_le_one.trans hv1
  obtain ⟨hlow, hup, hAeta, hellpos, hlogbase⟩ :
      A * v ^ 2 / g + etaLD ≤ (ell : ℝ) ∧ (ell : ℝ) ≤ (A + 1) * v ^ 2 / g + etaLD ∧
        A + etaLD ≤ (ell : ℝ) ∧ 0 < (ell : ℝ) ∧
        log ((m : ℝ) * (ell : ℝ) ^ 2) ≤ (6 + 2 * log (A + 2)) * v :=
    log_uniform_filter_base_le hA1 hLD hm hg hg1 rfl rfl
  have hell21R : (21 : ℝ) ≤ (ell : ℝ) := by linarith only [hA100, hLD, hAeta]
  have hell21 : 21 ≤ ell := by exact_mod_cast hell21R
  have hcut : 19 + etaLD ≤ (ell : ℝ) := by linarith only [hA100, hAeta]
  have hDcast : (D : ℝ) = ((m : ℝ) * (ell : ℝ) ^ 2) ^ (22 * ell) := by
    simp only [D, Nat.cast_pow, Nat.cast_mul]
  have hDpos : 0 < (D : ℝ) := by rw [hDcast]; positivity
  let cA : ℝ := 6 + 2 * log (A + 2)
  have hcA : 0 ≤ cA := by
    have hl : 0 ≤ log (A + 2) := log_nonneg (by linarith only [hA1])
    dsimp only [cA]; linarith only [hl]
  have hlogDlin : log (D : ℝ) ≤ 22 * (ell : ℝ) * cA * v := by
    rw [hDcast, log_pow]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hlogbase (by positivity : 0 ≤ 22 * (ell : ℝ))
    linarith only [hmul]
  have hlogD : log (D : ℝ) ≤ 22 * cA * ((A + 1) * v ^ 3 / g + etaLD * v) := by
    have hmul := mul_le_mul_of_nonneg_right hup (by positivity : 0 ≤ 22 * cA * v)
    calc
      log (D : ℝ) ≤ 22 * (ell : ℝ) * cA * v := hlogDlin
      _ = (ell : ℝ) * (22 * cA * v) := by ring
      _ ≤ ((A + 1) * v ^ 2 / g + etaLD) * (22 * cA * v) := hmul
      _ = 22 * cA * ((A + 1) * v ^ 3 / g + etaLD * v) := by ring
  refine ⟨hell21, hcut, hlogD, ?_, ?_⟩
  · intro eta heta0 hetaLD xi
    clear_value D ell
    have hAv : A * v ≤ (ell : ℝ) - etaLD := by
      have hvle : v ≤ v ^ 2 := by nlinarith only [hv1]
      have h1 : A * v ≤ A * v ^ 2 := mul_le_mul_of_nonneg_left hvle (by linarith only [hA1])
      have h2 : A * v ^ 2 ≤ A * v ^ 2 / g := le_div_self (by positivity) hg hg1
      linarith only [h1, h2, hlow]
    have harg : log Ktail + log (1 + etaLD) + 2 * log (1 / g) ≤ ((ell : ℝ) - eta) / 8 := by
      have h1 : log Ktail + log (1 + etaLD) + 2 * log (1 / g) ≤ (log Ktail + 2) * v := by
        have hkm := mul_le_mul_of_nonneg_left hv1 hlogKtail
        have hv2 : log (1 + etaLD) + 2 * log (1 / g) ≤ 2 * v := by
          dsimp only [v]; linarith only [hlogm, hlogeta]
        linarith only [hkm, hv2]
      have h2 : (log Ktail + 2) * v ≤ (A / 8) * v :=
        mul_le_mul_of_nonneg_right (by linarith only [hAtail]) hv0
      linarith only [h1, h2, hAv, hetaLD]
    have h6 : 2 * (6 + eta) ≤ 12 * (1 + etaLD) := by linarith only [hetaLD, hLD]
    have hsmall : 2 * (6 + eta) * xi ≤ (1 / 200) * g ^ 2 := by
      calc
        2 * (6 + eta) * xi ≤ (12 * (1 + etaLD)) *
            ((288 * exp (11 / 8)) * exp (-(log Ktail + log (1 + etaLD) + 2 * log (1 / g)))) := by
          apply mul_le_mul h6
          · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [harg]))
              (by positivity)
          · dsimp only [xi]; positivity
          · positivity
        _ = (12 * (1 + etaLD)) * ((288 * exp (11 / 8)) *
              (exp (-log Ktail) * exp (-log (1 + etaLD)) * exp (-(2 * log (1 / g))))) := by
          rw [show -(log Ktail + log (1 + etaLD) + 2 * log (1 / g)) =
            (-log Ktail + -log (1 + etaLD)) + -(2 * log (1 / g)) by ring, exp_add, exp_add]
        _ = (1 / 200) * g ^ 2 := by
          rw [exp_neg, exp_log hKtailpos, exp_neg, exp_log (by linarith only [hLD]),
            show -(2 * log (1 / g)) = (2 : ℕ) * log g by rw [one_div, log_inv]; push_cast; ring,
            exp_natCast_mul, exp_log hg]
          dsimp only [Ktail]
          have he : exp (11 / 8 : ℝ) ≠ 0 := (exp_pos _).ne'
          have h1e : 1 + etaLD ≠ 0 := by linarith only [hLD]
          field_simp [he, h1e]
          ring
    have hxi1 : xi ≤ 1 := by
      have hg2 : g ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hg.le hg1 2
      have hxi0 : 0 ≤ xi := by dsimp only [xi]; positivity
      nlinarith only [hsmall, hg2, heta0, hxi0]
    refine ⟨hxi1, hsmall.trans ?_⟩
    with_reducible_and_instances
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hgw 2) (by norm_num)
  · intro R hR hRup
    clear_value D ell v g
    let E : ℝ := 4 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)
    have hscale : A * v ^ 2 ≤ g * (ell : ℝ) := by
      have h1 : A * v ^ 2 / g ≤ (ell : ℝ) := by linarith only [hlow, hLD]
      have h2 := (div_le_iff₀ hg).mp h1
      linarith only [h2]
    have hE : 4 * (ell : ℝ) * v * sqrt (4 * A / 35) ≤ E := by
      have hcross : A * v ^ 2 * R ≤ 7 * g * (ell : ℝ) ^ 2 := by
        calc
          A * v ^ 2 * R ≤ A * v ^ 2 * (7 * (ell : ℝ)) :=
            mul_le_mul_of_nonneg_left hRup (by positivity)
          _ ≤ (g * (ell : ℝ)) * (7 * (ell : ℝ)) :=
            mul_le_mul_of_nonneg_right hscale (by positivity)
          _ = 7 * g * (ell : ℝ) ^ 2 := by ring
      have hsq : (v * sqrt (4 * A / 35)) ^ 2 ≤ ((ell : ℝ) * sqrt ((4 * g / 5) / R)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
        calc
          v ^ 2 * (4 * A / 35) = (4 * A * v ^ 2) / 35 := by ring
          _ ≤ (4 * g * (ell : ℝ) ^ 2) / (5 * R) := by
            apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 35) (by positivity)).2
            linarith only [hcross]
          _ = (ell : ℝ) ^ 2 * ((4 * g / 5) / R) := by ring
      have hroot : v * sqrt (4 * A / 35) ≤ (ell : ℝ) * sqrt ((4 * g / 5) / R) :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have hmul := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 4 * (ell : ℝ) by positivity)
      dsimp only [E]; linarith only [hmul]
    have hmargin : 264 * (ell : ℝ) * cA * v + (ell : ℝ) * v ≤ E := by
      calc
        264 * (ell : ℝ) * cA * v + (ell : ℝ) * v = ((ell : ℝ) * v) * (264 * cA + 1) := by ring
        _ ≤ ((ell : ℝ) * v) * (4 * sqrt (4 * A / 35)) :=
          mul_le_mul_of_nonneg_left hAabsorb (mul_nonneg hellpos.le hv0)
        _ ≤ E := by linarith only [hE]
    have hellv : A ≤ (ell : ℝ) * v := by
      have h1 : A ≤ (ell : ℝ) := by linarith only [hAeta, hLD]
      exact h1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 hellpos.le)
    have hdecay : 12 * log (D : ℝ) - E ≤ -A := by linarith only [hlogDlin, hmargin, hellv]
    have hDexp : (D : ℝ) ^ 12 = exp (12 * log (D : ℝ)) := by
      calc
        (D : ℝ) ^ 12 = (exp (log (D : ℝ))) ^ 12 := by rw [exp_log hDpos]
        _ = exp (12 * log (D : ℝ)) := by
          simpa only [Nat.cast_ofNat] using (exp_natCast_mul 12 (log (D : ℝ))).symm
    calc
      (D : ℝ) ^ 12 * (4 * exp (-E)) = 4 * exp (12 * log (D : ℝ) - E) := by
        rw [hDexp, sub_eq_add_neg, exp_add]; ring
      _ ≤ 4 * exp (-A) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hdecay) (by norm_num)
      _ ≤ 4 * exp (-log 400000) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hAlog400])) (by norm_num)
      _ = 1 / 100000 := by
        rw [exp_neg, exp_log (show (0 : ℝ) < 400000 by norm_num)]; norm_num

/-- Dyadic enlargement of the numerical count base increases the additive-bandwidth ceiling
by at least `64 * i`, shrinking the exponential truncation residual by `2 ^ (4 * i)`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1128. -/
lemma uniform_bandwidth_dyadic_residual_le {A v g eta : ℝ}
    (hA : 100 ≤ A) (hv : 1 ≤ v) (hg : 0 < g) (hg1 : g ≤ 1) (heta : 0 < eta) (i : ℕ) :
    exp (-((⌈A * (v + i * log 2) ^ 2 / g + eta⌉₊ : ℝ) - eta) / 8) ≤
      exp (-((⌈A * v ^ 2 / g + eta⌉₊ : ℝ) - eta) / 8) / (2 : ℝ) ^ (4 * i) := by
  have hloglow : (1 / 2 : ℝ) ≤ log 2 := by
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh; linarith
  have hlogup : log (2 : ℝ) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hshift : v + (i : ℝ) / 2 ≤ v + i * log 2 := by
    linarith [mul_le_mul_of_nonneg_left hloglow (Nat.cast_nonneg i)]
  have hinc : (i : ℝ) ≤ (v + i * log 2) ^ 2 - v ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ v + (i : ℝ) / 2) hshift 2
    nlinarith only [mul_nonneg (by linarith only [hv] : 0 ≤ v - 1) (Nat.cast_nonneg i), hv, hs]
  have hcoef : 100 ≤ A / g := (le_div_iff₀ hg).mpr (by linarith only [hA, hg1])
  have hmul : 64 * (i : ℝ) ≤ (A / g) * ((v + i * log 2) ^ 2 - v ^ 2) :=
    mul_le_mul (by linarith only [hcoef]) hinc (Nat.cast_nonneg i) (by linarith only [hcoef])
  have hbase : A * v ^ 2 / g + eta + ((64 * i : ℕ) : ℝ) ≤
      A * (v + i * log 2) ^ 2 / g + eta := by
    push_cast
    calc
      A * v ^ 2 / g + eta + 64 * (i : ℝ) ≤
          A * v ^ 2 / g + eta + (A / g) * ((v + i * log 2) ^ 2 - v ^ 2) := by
        linarith only [hmul]
      _ = _ := by ring
  have hceil := Nat.ceil_le_ceil hbase
  rw [Nat.ceil_add_natCast (by positivity : 0 ≤ A * v ^ 2 / g + eta)] at hceil
  have hscale : (⌈A * v ^ 2 / g + eta⌉₊ : ℝ) + 64 * i ≤
      (⌈A * (v + i * log 2) ^ 2 / g + eta⌉₊ : ℝ) := by exact_mod_cast hceil
  have hpow : (2 : ℝ) ^ (4 * i) = exp (((4 * i : ℕ) : ℝ) * log 2) := by
    rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _), hpow, ← exp_add, exp_le_exp]
  push_cast
  linarith only [hscale, mul_le_mul_of_nonneg_left hlogup (Nat.cast_nonneg i)]

/-- Halving the effective width increases the additive-bandwidth count logarithm by at most
`13 / 6`. Supporting ALVV, arXiv:1602.08828v2, Proposition `prop:albootstrap-ld`,
lines 1112–1128. -/
lemma log_uniform_bandwidth_filter_count_half_step {A eta g h : ℝ} {m : ℕ}
    (hA : 100 ≤ A) (heta : 0 < eta) (hm : 100 ≤ log (m : ℝ))
    (hg : 0 < g) (hg1 : g ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (hhalf : g ≤ 2 * h) :
    let u := 1 + log (m : ℝ) + log (1 / g) + log (1 + eta)
    let v := 1 + log (m : ℝ) + log (1 / h) + log (1 + eta)
    let ell : ℕ := ⌈A * u ^ 2 / g + eta⌉₊
    let ell' : ℕ := ⌈A * v ^ 2 / h + eta⌉₊
    let D := (m * ell ^ 2) ^ (22 * ell)
    let D' := (m * ell' ^ 2) ^ (22 * ell')
    100 ≤ log (D : ℝ) ∧ log (D' : ℝ) ≤ (13 / 6) * log (D : ℝ) := by
  intro u v ell ell' D D'
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogh : 0 ≤ log (1 / h) := log_nonneg ((one_le_div hh).mpr hh1)
  have hlogeta : 0 ≤ log (1 + eta) := log_nonneg (by linarith only [heta])
  have hu : 100 ≤ u := by dsimp only [u]; linarith only [hm, hlogg, hlogeta]
  have hv : 1 ≤ v := by dsimp only [v]; linarith only [hm, hlogh, hlogeta]
  have hinv : 1 / h ≤ 2 / g :=
    (div_le_div_iff₀ hh hg).mpr (by simpa only [one_mul] using hhalf)
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hvu : v ≤ u + 1 := by
    have hb := log_le_log (by positivity : 0 < 1 / h) hinv
    rw [show (2 : ℝ) / g = 2 * (1 / g) by ring,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hb
    dsimp only [u, v]; linarith only [hb, hlog2]
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv
  have hv2h : 1 ≤ v ^ 2 / h := (le_div_iff₀ hh).mpr (by linarith only [hv2, hh1])
  have hlow : A * u ^ 2 / g + eta ≤ (ell : ℝ) := Nat.le_ceil _
  have hup : (ell' : ℝ) ≤ (A + 1) * v ^ 2 / h + eta := by
    have hceil : (ell' : ℝ) ≤ A * v ^ 2 / h + eta + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hrew : A * v ^ 2 / h + eta + v ^ 2 / h = (A + 1) * v ^ 2 / h + eta := by ring
    linarith only [hceil, hv2h, hrew]
  have hlow' : A * v ^ 2 / h + eta ≤ (ell' : ℝ) := Nat.le_ceil _
  clear_value ell ell' u v
  have hAup : A + 1 ≤ (101 / 100 : ℝ) * A := by linarith only [hA]
  have hvup : v ≤ (101 / 100 : ℝ) * u := by linarith only [hvu, hu]
  have hquad : (A + 1) * v ^ 2 / h ≤ (21 / 10) * (A * u ^ 2 / g) := by
    calc
      (A + 1) * v ^ 2 / h = ((A + 1) * v ^ 2) * (1 / h) := by ring
      _ ≤ (((101 / 100) * A) * (((101 / 100) * u) ^ 2)) * (2 / g) :=
        mul_le_mul (mul_le_mul hAup (pow_le_pow_left₀ (by linarith only [hv]) hvup 2)
          (sq_nonneg v) (by positivity)) hinv (by positivity) (by positivity)
      _ = (2 * (101 / 100) ^ 3) * (A * u ^ 2 / g) := by ring
      _ ≤ (21 / 10) * (A * u ^ 2 / g) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hscale : (ell' : ℝ) ≤ (21 / 10) * (ell : ℝ) := by
    calc
      (ell' : ℝ) ≤ (A + 1) * v ^ 2 / h + eta := hup
      _ ≤ (21 / 10) * (A * u ^ 2 / g) + (21 / 10) * eta := by linarith only [hquad, heta]
      _ = (21 / 10) * (A * u ^ 2 / g + eta) := by ring
      _ ≤ (21 / 10) * (ell : ℝ) := mul_le_mul_of_nonneg_left hlow (by norm_num)
  have hu2g : 1 ≤ u ^ 2 / g := (le_div_iff₀ hg).mpr (by nlinarith only [hu, hg1])
  have hell : 100 ≤ (ell : ℝ) := by
    have h1 : A ≤ A * (u ^ 2 / g) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu2g (by linarith only [hA])
    have h2 : A * (u ^ 2 / g) = A * u ^ 2 / g := by ring
    linarith only [hA, h1, h2, hlow, heta]
  have hell' : 100 ≤ (ell' : ℝ) := by
    have h1 : A ≤ A * (v ^ 2 / h) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv2h (by linarith only [hA])
    have h2 : A * (v ^ 2 / h) = A * v ^ 2 / h := by ring
    linarith only [hA, h1, h2, hlow', heta]
  have hell0 : 0 < (ell : ℝ) := by linarith only [hell]
  have hell'0 : 0 < (ell' : ℝ) := by linarith only [hell']
  have hm_nat : m ≠ 0 := by rintro rfl; norm_num at hm
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_nat
  let B := log (m : ℝ) + 2 * log (ell : ℝ)
  let B' := log (m : ℝ) + 2 * log (ell' : ℝ)
  have hB : 100 ≤ B := by
    have hb := log_nonneg (show 1 ≤ (ell : ℝ) by linarith only [hell])
    dsimp only [B]; linarith only [hm, hb]
  have hlogscale : log (ell' : ℝ) ≤ log (ell : ℝ) + 11 / 10 := by
    have hb := log_le_log hell'0 hscale
    rw [log_mul (by norm_num : (21 / 10 : ℝ) ≠ 0) hell0.ne'] at hb
    have hr : log (21 / 10 : ℝ) ≤ 11 / 10 := by
      simpa only [show (21 / 10 : ℝ) - 1 = 11 / 10 by norm_num] using
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 10)
    linarith only [hb, hr]
  have hBscale : B' ≤ (511 / 500) * B := by dsimp only [B, B'] at *; linarith only [hB, hlogscale]
  have hcountLog (n : ℕ) (hn : 0 < (n : ℝ)) :
      log ((((m * n ^ 2) ^ (22 * n)) : ℕ) : ℝ) =
        22 * (n : ℝ) * (log (m : ℝ) + 2 * log (n : ℝ)) := by
    simp only [Nat.cast_pow, Nat.cast_mul, log_pow,
      log_mul hm0.ne' (pow_ne_zero 2 hn.ne')]
    push_cast; ring
  rw [hcountLog ell hell0, hcountLog ell' hell'0]
  refine ⟨by nlinarith only [hB, hell], ?_⟩
  calc
    22 * (ell' : ℝ) * B' ≤ 22 * ((21 / 10) * (ell : ℝ)) * ((511 / 500) * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale (by norm_num)) hBscale
        (by dsimp only [B']; positivity) (by positivity)
    _ ≤ (13 / 6) * (22 * (ell : ℝ) * B) := by
      linarith only [mul_nonneg hell0.le (show 0 ≤ B by linarith only [hB])]

/-- Uniform conversion from capped width `g = min (min v (etaLD / 2) / 6) 1` to the explicit
deficit `v` whenever `0 < v ≤ etaLD`, avoiding any bandwidth multiplier on `1 / v`.
Supporting ALVV, arXiv:1602.08828v2, Proposition `prop:albootstrap-ld` and Theorem `thm:al-ld`. -/
lemma uniform_bandwidth_capped_width_to_deficit {etaLD v : ℝ} {q : ℕ}
    (hLD : 0 < etaLD) (hv : 0 < v) (hveta : v ≤ etaLD) (hq : 2 ≤ q) :
    let b := min v (etaLD / 2)
    let g := min (b / 6) 1
    let u := 1 + log (q : ℝ) + log (1 / g) + log (1 + etaLD)
    let V := 1 + log (q : ℝ) + log (1 + 1 / v) + log (1 + etaLD)
    0 < g ∧ g ≤ 1 ∧ 1 / g ≤ 12 * (1 + 1 / v) ∧
      u ≤ 5 * V ∧ u ^ 3 / g + etaLD * u ≤ 1500 * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  intro b g u V
  have hb : 0 < b := lt_min hv (by positivity)
  have hblow : v / 2 ≤ b := le_min (by linarith only [hv]) (by linarith only [hveta])
  have hg : 0 < g := lt_min (by positivity) zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hinvg : 1 / g ≤ 12 * (1 + 1 / v) := by
    by_cases hh : b / 6 ≤ 1
    · rw [show g = b / 6 from min_eq_left hh]
      have h1 : 1 / (b / 6) ≤ 12 / v :=
        (div_le_div_iff₀ (by positivity) hv).mpr (by linarith only [hblow])
      have h2 : 12 / v ≤ 12 * (1 + 1 / v) := by rw [mul_add, mul_one, mul_one_div]; linarith only
      exact h1.trans h2
    · rw [show g = 1 from min_eq_right (le_of_not_ge hh)]
      have hpos : 0 < 1 / v := one_div_pos.mpr hv
      linarith only [hpos]
  have hlog2 : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3 : log 3 ≤ 2 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog12 : log 12 ≤ 4 := by
    rw [show (12 : ℝ) = 2 * (2 * 3) by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    linarith only [hlog2, hlog3]
  have hlogg : log (1 / g) ≤ 4 + log (1 + 1 / v) := by
    calc
      log (1 / g) ≤ log (12 * (1 + 1 / v)) := log_le_log (by positivity) hinvg
      _ = log 12 + log (1 + 1 / v) := log_mul (by norm_num) (by positivity)
      _ ≤ 4 + log (1 + 1 / v) := by linarith only [hlog12]
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogv : 0 ≤ log (1 + 1 / v) := log_nonneg (by linarith only [one_div_pos.mpr hv])
  have hlogeta : 0 ≤ log (1 + etaLD) := log_nonneg (by linarith only [hLD])
  have huV : u ≤ 5 * V := by dsimp only [u, V]; linarith only [hlogg, hlogq, hlogv, hlogeta]
  have hunn : 0 ≤ u := by
    have hlg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
    dsimp only [u]; linarith only [hlogq, hlg, hlogeta]
  have hVnn : 0 ≤ V := by dsimp only [V]; linarith only [hlogq, hlogv, hlogeta]
  refine ⟨hg, hg1, hinvg, huV, ?_⟩
  clear_value V u g b
  have hcube : u ^ 3 ≤ (5 * V) ^ 3 := pow_le_pow_left₀ hunn huV 3
  have h1 : u ^ 3 / g ≤ 1500 * ((1 + 1 / v) * V ^ 3) := by
    calc
      u ^ 3 / g = u ^ 3 * (1 / g) := by ring
      _ ≤ (5 * V) ^ 3 * (12 * (1 + 1 / v)) :=
        mul_le_mul hcube hinvg (by positivity) (by positivity)
      _ = 1500 * ((1 + 1 / v) * V ^ 3) := by ring
  have h2 : etaLD * u ≤ 1500 * (etaLD * V) := by
    have := mul_le_mul_of_nonneg_left huV hLD.le
    nlinarith only [this, mul_nonneg hLD.le hVnn]
  linarith only [h1, h2]

end AdditiveBandwidthFilterParameters

section UniformSharpParameters

/-- Subadditivity of the fourth root on nonnegative reals. -/
private lemma rpow_quarter_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) + y ^ (1 / 4 : ℝ) := by
  have hx4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    simpa only [Nat.cast_ofNat, one_div] using rpow_inv_natCast_pow hx (by decide : 4 ≠ 0)
  have hy4 : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
    simpa only [Nat.cast_ofNat, one_div] using rpow_inv_natCast_pow hy (by decide : 4 ≠ 0)
  have hxy4 : ((x + y) ^ (1 / 4 : ℝ)) ^ 4 = x + y := by
    simpa only [Nat.cast_ofNat, one_div] using
      rpow_inv_natCast_pow (add_nonneg hx hy) (by decide : 4 ≠ 0)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [hxy4]
  have hp : 0 ≤ x ^ (1 / 4 : ℝ) := rpow_nonneg hx _
  have hq : 0 ≤ y ^ (1 / 4 : ℝ) := rpow_nonneg hy _
  have hexp : (x ^ (1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) ^ 4 =
      (x ^ (1 / 4 : ℝ)) ^ 4 + (y ^ (1 / 4 : ℝ)) ^ 4 +
        (4 * (x ^ (1 / 4 : ℝ)) ^ 3 * y ^ (1 / 4 : ℝ) +
          6 * (x ^ (1 / 4 : ℝ)) ^ 2 * (y ^ (1 / 4 : ℝ)) ^ 2 +
          4 * x ^ (1 / 4 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 3) := by ring
  rw [hexp, hx4, hy4]
  have hrest : 0 ≤ 4 * (x ^ (1 / 4 : ℝ)) ^ 3 * y ^ (1 / 4 : ℝ) +
      6 * (x ^ (1 / 4 : ℝ)) ^ 2 * (y ^ (1 / 4 : ℝ)) ^ 2 +
      4 * x ^ (1 / 4 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 3 := by positivity
  linarith only [hrest]

/-- Absorption of the mixed fourth-root term `etaLD^(1/4) * g^(-1/4) * a^(1/2)` into the three
principal terms `etaLD + g^(-1/4) * a^(3/4) + 1 / g`. -/
private lemma rpow_quarter_bandwidth_absorb {eta g a : ℝ}
    (heta : 0 < eta) (hg : 0 < g) (ha : 0 ≤ a) :
    eta ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (1 / 2 : ℝ) ≤
      eta + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 1 / g := by
  let X : ℝ := eta
  let Y : ℝ := (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)
  let Z : ℝ := 1 / g
  let M : ℝ := max X (max Y Z)
  have hX : 0 ≤ X := heta.le
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hM : 0 < M := lt_of_lt_of_le heta (le_max_left _ _)
  have hXM : X ≤ M := le_max_left _ _
  have hYM : Y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hZM : Z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hprod : eta ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (1 / 2 : ℝ) =
      X ^ (1 / 4 : ℝ) * Y ^ (2 / 3 : ℝ) * Z ^ (1 / 12 : ℝ) := by
    dsimp only [X, Y, Z]
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      ← rpow_mul ha]
    norm_num only
    have hsplit : (1 / g) ^ (1 / 6 : ℝ) * (1 / g) ^ (1 / 12 : ℝ) = (1 / g) ^ (1 / 4 : ℝ) := by
      rw [← rpow_add (by positivity)]
      norm_num
    rw [← hsplit]
    ring
  have hbound : X ^ (1 / 4 : ℝ) * Y ^ (2 / 3 : ℝ) * Z ^ (1 / 12 : ℝ) ≤ M := by
    have h1 : X ^ (1 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) := rpow_le_rpow hX hXM (by norm_num)
    have h2 : Y ^ (2 / 3 : ℝ) ≤ M ^ (2 / 3 : ℝ) := rpow_le_rpow hY hYM (by norm_num)
    have h3 : Z ^ (1 / 12 : ℝ) ≤ M ^ (1 / 12 : ℝ) := rpow_le_rpow hZ hZM (by norm_num)
    calc
      X ^ (1 / 4 : ℝ) * Y ^ (2 / 3 : ℝ) * Z ^ (1 / 12 : ℝ) ≤
          M ^ (1 / 4 : ℝ) * M ^ (2 / 3 : ℝ) * M ^ (1 / 12 : ℝ) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
      _ = M ^ ((1 / 4 : ℝ) + 2 / 3 + 1 / 12) := by rw [← rpow_add hM, ← rpow_add hM]
      _ = M := by norm_num
  have hMsum : M ≤ X + Y + Z := by
    dsimp only [M]
    exact max_le (by linarith only [hY, hZ]) (max_le (by linarith only [hX, hZ])
      (by linarith only [hX, hY]))
  rw [hprod]
  exact hbound.trans hMsum

/-- One universal constant, quantified before `etaLD > 0`, supplies independent sharp
approximation scales `(t, ell)` with `t = C * a + etaLD` and
`ell ≤ 10 / g + ((7 * C)^(1/4) + 2) * g^(-1/4) * a^(3/4) + 2 * etaLD`, satisfying both the
squared-buffer spectral residual budget and the squared Chebyshev accuracy `delta / 8`.
Bandwidth-uniform version of ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
lemma exists_uniform_bandwidth_sharp_approximation_parameters :
    ∃ C : ℝ, 21 ≤ C ∧
      ∀ etaLD g delta : ℝ, 0 < etaLD → 0 < g → g ≤ 1 → 0 < delta → delta ≤ 1 →
      let a := 16 + log (1 / g) + log (1 / delta) + log (1 + etaLD)
      let t := C * a + etaLD
      ∃ ell : ℕ, 1 ≤ ell ∧
      (ell : ℝ) ≤ 10 / g +
        ((7 * C) ^ (1 / 4 : ℝ) + 2) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD ∧
      19 + etaLD ≤ t ∧
      (288 * exp (11 / 8)) * exp (-(t - etaLD) / 8) ≤ 1 ∧
      2 * (6 + etaLD) * ((288 * exp (11 / 8)) * exp (-(t - etaLD) / 8)) ≤
        (delta / 100) * g ^ 2 ∧
      ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * exp (-2 * (ell : ℝ) ^ 2 * sqrt (g / R))) ^ 2 ≤ delta / 8 := by
  obtain ⟨C0, hC0, hthreshold⟩ := exists_independent_truncation_threshold_constant
  let C : ℝ := 2 * C0
  have hC : 21 ≤ C := by dsimp only [C]; linarith only [hC0]
  refine ⟨C, hC, ?_⟩
  intro etaLD g delta hLD hg hg1 hdelta hdelta1 a t
  let B : ℝ := 6 + etaLD
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hLD]
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let tau : ℝ := delta / B
  have htau : 0 < tau := div_pos hdelta hBpos
  have htau1 : tau ≤ 1 :=
    (div_le_iff₀ hBpos).mpr (by simpa only [one_mul] using hdelta1.trans hB)
  have hgsq : 0 < g ^ 2 := sq_pos_of_pos hg
  have hgsq1 : g ^ 2 ≤ 1 := by linarith only [hg, hg1, mul_nonneg hg.le (sub_nonneg.2 hg1)]
  obtain ⟨ht0, htail0⟩ := hthreshold (g ^ 2) tau hgsq hgsq1 htau htau1
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogdelta : 0 ≤ log (1 / delta) := log_nonneg ((one_le_div hdelta).mpr hdelta1)
  have hlogeta : 0 ≤ log (1 + etaLD) := log_nonneg (by linarith only [hLD])
  have ha16 : 16 ≤ a := by dsimp only [a]; linarith only [hlogg, hlogdelta, hlogeta]
  have ha0 : 0 ≤ a := by linarith only [ha16]
  have hlogB : log B ≤ 5 + log (1 + etaLD) := by
    have h6 : log (6 : ℝ) ≤ 5 := by
      simpa only [show (6 : ℝ) - 1 = 5 by norm_num] using
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    calc
      log B ≤ log (6 * (1 + etaLD)) :=
        log_le_log hBpos (by dsimp only [B]; linarith only [hLD])
      _ = log 6 + log (1 + etaLD) := log_mul (by norm_num) (by linarith only [hLD])
      _ ≤ 5 + log (1 + etaLD) := by linarith only [h6]
  let u' := 1 + log (1 / g ^ 2) + log (1 / tau)
  have hu'eq : u' = 1 + 2 * log (1 / g) + log B + log (1 / delta) := by
    simp only [u', tau, one_div, log_inv, log_pow, log_div hdelta.ne' hBpos.ne']
    norm_num only [Nat.cast_ofNat]; ring
  have hu'le : u' ≤ 2 * a := by
    rw [hu'eq]; dsimp only [a]; linarith only [hlogB, hlogdelta, hlogeta]
  have hCa : C0 * u' ≤ C * a := by
    have hmul := mul_le_mul_of_nonneg_left hu'le (by linarith only [hC0] : 0 ≤ C0)
    dsimp only [C]; linarith only [hmul]
  let xi := (288 * exp (11 / 8)) * exp (-(t - etaLD) / 8)
  have htail : xi ≤ tau * g ^ 2 / 1000000 := by
    refine le_trans ?_ htail0
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have hteq : t - etaLD = C * a := by dsimp only [t]; ring
    rw [hteq]
    linarith only [hCa, hgsq]
  have hxi1 : xi ≤ 1 := by
    have hp : tau * g ^ 2 ≤ 1 :=
      (mul_le_mul htau1 hgsq1 (sq_nonneg g) (by norm_num)).trans (by norm_num)
    have := htail.trans (div_le_div_of_nonneg_right hp (by norm_num))
    linarith only [this]
  have hsmall : 2 * (6 + etaLD) * xi ≤ (delta / 100) * g ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * B)
    have hc : 2 * B * (tau * g ^ 2 / 1000000) = delta * g ^ 2 / 500000 := by
      dsimp only [tau]; field_simp; ring
    rw [hc] at hm
    change 2 * B * xi ≤ (delta / 100) * g ^ 2
    have hp := mul_nonneg hdelta.le (sq_nonneg g)
    linarith only [hm, hp]
  have hat : a ≤ t := by dsimp only [t]; nlinarith only [hC, ha16, hLD]
  obtain ⟨ell, hell, hbound, hfilter⟩ :=
    exists_independent_truncation_filter_scale t g a hg hg1 ha0 hat
  have h7le2 : (7 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num)
    have h7 : ((7 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 7 := by
      simpa only [Nat.cast_ofNat, one_div] using
        rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 7) (by decide : 4 ≠ 0)
    rw [h7]; norm_num
  have hroot : (7 * t * a ^ 2 / g) ^ (1 / 4 : ℝ) ≤
      2 / g + ((7 * C) ^ (1 / 4 : ℝ) + 2) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) +
        2 * etaLD := by
    have hsplit : 7 * t * a ^ 2 / g = (7 * (C * a) * a ^ 2 / g) + (7 * etaLD * a ^ 2 / g) := by
      dsimp only [t]; ring
    have hterm1 : (7 * (C * a) * a ^ 2 / g) ^ (1 / 4 : ℝ) =
        (7 * C) ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := by
      have hb : 7 * (C * a) * a ^ 2 / g = ((7 * C) * (1 / g)) * a ^ 3 := by ring
      have hp : (a ^ 3) ^ (1 / 4 : ℝ) = a ^ (3 / 4 : ℝ) := by
        rw [← rpow_natCast a 3, ← rpow_mul ha0]; norm_num
      rw [hb, mul_rpow (by positivity) (pow_nonneg ha0 3),
        mul_rpow (by positivity) (by positivity), hp]
    have hterm2 : (7 * etaLD * a ^ 2 / g) ^ (1 / 4 : ℝ) =
        (7 : ℝ) ^ (1 / 4 : ℝ) *
          (etaLD ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (1 / 2 : ℝ)) := by
      have hb : 7 * etaLD * a ^ 2 / g = 7 * ((etaLD * (1 / g)) * a ^ 2) := by ring
      have hp : (a ^ 2) ^ (1 / 4 : ℝ) = a ^ (1 / 2 : ℝ) := by
        rw [← rpow_natCast a 2, ← rpow_mul ha0]; norm_num
      rw [hb, mul_rpow (by norm_num) (by positivity),
        mul_rpow (by positivity) (pow_nonneg ha0 2),
        mul_rpow hLD.le (by positivity), hp]
    have habs := rpow_quarter_bandwidth_absorb hLD hg ha0
    have h2bound : (7 * etaLD * a ^ 2 / g) ^ (1 / 4 : ℝ) ≤
        2 * (etaLD + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 1 / g) := by
      rw [hterm2]
      exact mul_le_mul h7le2 habs (by positivity) (by norm_num)
    calc
      (7 * t * a ^ 2 / g) ^ (1 / 4 : ℝ) ≤
          (7 * (C * a) * a ^ 2 / g) ^ (1 / 4 : ℝ) + (7 * etaLD * a ^ 2 / g) ^ (1 / 4 : ℝ) := by
        rw [hsplit]; exact rpow_quarter_add_le (by positivity) (by positivity)
      _ ≤ (7 * C) ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) +
          2 * (etaLD + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 1 / g) := by
        rw [hterm1]; linarith only [h2bound]
      _ = _ := by ring
  have hbound' : (ell : ℝ) ≤ 10 / g +
      ((7 * C) ^ (1 / 4 : ℝ) + 2) * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD := by
    have h10 : 8 / g + 2 / g = 10 / g := by ring
    linarith only [hbound, hroot, h10]
  refine ⟨ell, hell, hbound', ?_, hxi1, hsmall, ?_⟩
  · dsimp only [t]; linarith only [hCa, ht0]
  · intro R hR hRbudget
    exact squared_chebyshev_error_le_accuracy (ell : ℝ) g R a delta hdelta ha16
      (by dsimp only [a]; linarith only [hlogg, hlogeta]) (hfilter R hR hRbudget)

/-- Logarithmic polynomial-family count bound at the bandwidth-uniform sharp window scale
`ell ≤ 10 / g + b * g^(-1/4) * a^(3/4) + 2 * etaLD`. Supporting ALVV, arXiv:1602.08828v2,
Theorem `thm:al-ld`, lines 1096–1105. -/
lemma sharp_uniform_bandwidth_log_count
    (q ell : ℕ) (etaLD g a b : ℝ) (hq : 1 ≤ q) (hell : 1 ≤ ell)
    (hLD : 0 < etaLD) (hg : 0 < g) (hg1 : g ≤ 1) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hwindow : (ell : ℝ) ≤
      10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD) :
    let u := 1 + log (q : ℝ) + log (1 / g) + log (1 + etaLD)
    log (((q * ell ^ 2) ^ (22 * ell) : ℕ) : ℝ) ≤
      44 * (1 + log (12 + b)) * (12 + b) *
        (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
        (1 + log a) := by
  intro u
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hellpos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast (by omega : 0 < ell)
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hinv : 1 ≤ 1 / g := (one_le_div hg).mpr hg1
  have hinvpos : 0 < 1 / g := one_div_pos.mpr hg
  have h1eta : 1 ≤ 1 + etaLD := by linarith only [hLD]
  have h1etapos : 0 < 1 + etaLD := zero_lt_one.trans_le h1eta
  have hrootg : (1 / g) ^ (1 / 4 : ℝ) ≤ 1 / g := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hinv (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hroota : a ^ (3 / 4 : ℝ) ≤ a := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ha (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hprod : (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤ (1 / g) * a :=
    mul_le_mul hrootg hroota (rpow_nonneg hapos.le _) hinvpos.le
  have hinv_a : 1 ≤ (1 / g) * a := one_le_mul_of_one_le_of_one_le hinv ha
  have hcoarse : (ell : ℝ) ≤ (12 + b) * (1 / g) * a * (1 + etaLD) := by
    have h1 : 10 / g ≤ 10 * ((1 / g) * a * (1 + etaLD)) := by
      have hae : 1 ≤ a * (1 + etaLD) := one_le_mul_of_one_le_of_one_le ha h1eta
      have hm := mul_le_mul_of_nonneg_left hae (show 0 ≤ 10 * (1 / g) by positivity)
      linarith only [hm, show 10 * (1 / g) * 1 = 10 / g by ring,
        show 10 * (1 / g) * (a * (1 + etaLD)) = 10 * ((1 / g) * a * (1 + etaLD)) by ring]
    have h2 : b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤
        b * ((1 / g) * a * (1 + etaLD)) := by
      have h1' : (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤ (1 / g) * a * (1 + etaLD) :=
        hprod.trans (le_mul_of_one_le_right (by positivity) h1eta)
      have hm := mul_le_mul_of_nonneg_left h1' hb
      linarith only [hm, show b * ((1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) =
        b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) by ring]
    have h3 : 2 * etaLD ≤ 2 * ((1 / g) * a * (1 + etaLD)) := by
      have h1' : etaLD ≤ (1 / g) * a * (1 + etaLD) :=
        (by linarith only [hLD] : etaLD ≤ 1 + etaLD).trans
          (le_mul_of_one_le_left h1etapos.le hinv_a)
      linarith only [h1']
    linarith only [hwindow, h1, h2, h3]
  have hKpos : 0 < 12 + b := by linarith only [hb]
  have hlogK : 0 ≤ log (12 + b) := log_nonneg (by linarith only [hb])
  have hlogell : log (ell : ℝ) ≤ log (12 + b) + log (1 / g) + log a + log (1 + etaLD) := by
    calc
      log (ell : ℝ) ≤ log ((12 + b) * (1 / g) * a * (1 + etaLD)) := log_le_log hellpos hcoarse
      _ = log (12 + b) + log (1 / g) + log a + log (1 + etaLD) := by
        rw [log_mul (mul_pos (mul_pos hKpos hinvpos) hapos).ne' h1etapos.ne',
          log_mul (mul_pos hKpos hinvpos).ne' hapos.ne',
          log_mul hKpos.ne' hinvpos.ne']
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have hlogg : 0 ≤ log (1 / g) := log_nonneg hinv
  have hlogeta : 0 ≤ log (1 + etaLD) := log_nonneg h1eta
  have hloga : 0 ≤ log a := log_nonneg ha
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg, hlogeta]
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hlogbase : log (q : ℝ) + 2 * log (ell : ℝ) ≤
      2 * (1 + log (12 + b)) * u * (1 + log a) := by
    have hfirst : log (q : ℝ) + 2 * log (ell : ℝ) ≤ 2 * (1 + log (12 + b)) * (u + log a) := by
      have huEq : u = 1 + log (q : ℝ) + log (1 / g) + log (1 + etaLD) := rfl
      linarith only [hlogell, huEq, hlogq,
        mul_nonneg hlogK (sub_nonneg.mpr hu1), mul_nonneg hlogK hloga]
    have hlast : u + log a ≤ u * (1 + log a) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu1) hloga, hloga, hu1]
    calc
      _ ≤ 2 * (1 + log (12 + b)) * (u + log a) := hfirst
      _ ≤ 2 * (1 + log (12 + b)) * (u * (1 + log a)) :=
        mul_le_mul_of_nonneg_left hlast (by positivity)
      _ = _ := by ring
  have hidentity : log (((q * ell ^ 2) ^ (22 * ell) : ℕ) : ℝ) =
      22 * (ell : ℝ) * (log (q : ℝ) + 2 * log (ell : ℝ)) := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, log_pow]
    rw [log_mul hqpos.ne' (pow_pos hellpos 2).ne', log_pow]
    norm_num only [Nat.cast_ofNat]
  have hucube : u ≤ u ^ 3 := by
    have hsq : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    linarith only [mul_le_mul_of_nonneg_left hsq hu0, hu0, hsq]
  have hux : u / g ≤ u ^ 3 / g := div_le_div_of_nonneg_right hucube hg.le
  have hpoly : (10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD) * u ≤
      (12 + b) * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) := by
    have hX : 0 ≤ u ^ 3 / g := by positivity
    have hE : 0 ≤ etaLD * u := by positivity
    have hY : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u := by positivity
    have hrew : (10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD) * u =
        10 * (u / g) + 2 * (etaLD * u) + b * ((1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) := by
      ring
    rw [hrew]
    linarith only [hux, hX, hE, hY, mul_nonneg hb hX, mul_nonneg hb hE]
  rw [hidentity]
  calc
    _ ≤ 22 * (ell : ℝ) * (2 * (1 + log (12 + b)) * u * (1 + log a)) :=
      mul_le_mul_of_nonneg_left hlogbase (by positivity)
    _ = 44 * (1 + log (12 + b)) * ((ell : ℝ) * u) * (1 + log a) := by ring
    _ ≤ 44 * (1 + log (12 + b)) *
        ((10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) + 2 * etaLD) * u) *
        (1 + log a) := by
      have hm1 := mul_le_mul_of_nonneg_right hwindow hu0
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 44 * (1 + log (12 + b)))
      exact mul_le_mul_of_nonneg_right hm2 (by positivity)
    _ ≤ 44 * (1 + log (12 + b)) *
        ((12 + b) * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u)) *
        (1 + log a) := by
      have hm := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 44 * (1 + log (12 + b)))
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end UniformSharpParameters

end Real
