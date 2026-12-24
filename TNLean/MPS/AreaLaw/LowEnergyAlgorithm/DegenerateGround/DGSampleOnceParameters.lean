/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Subspace.Sampling.SampleOnceMergePrime
import QICLean.Analysis.Parameter.InterleavedOutputPolynomialBound
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.InterleavedFilterParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentTruncationParameters
import QICLean.Analysis.Parameter.InterleavedPolynomialCoefficient
import QICLean.Analysis.Parameter.InterleavedPolynomialCosts
import QICLean.Analysis.Parameter.InterleavedTrimmingIteration
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters

/-!
# Single-base scalar parameters for sample-once interleaved trimming

Calibration of the independent truncation threshold, window length, single-base
family count `D = D_inner ^ 2 = (m * ell ^ 2) ^ (44 * ell)`, uniform sample size
`s = Entropy.uniformMergeSampleSize D r beta`, round count `k = Nat.clog D s`,
and node budget `M = D ^ k * s ≤ D * s ^ 2` for an arbitrary per-merge failure
target `beta ∈ (0, 1]`.

These scalar estimates support ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`,
lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817, closing the odd-round
and `c = 1` factor-`D` overhead in the sample-once interleaved setting.

**Local fix (single-base count and arbitrary sampling target):** Using the
single-base count `D = D_inner ^ 2` makes `N ≤ D_inner ^ 2 = D`, `D ^ 6 * Delta =
D_inner ^ 12 * Delta = 1 / 200000 ≤ 1 / 100000`, and `M = D ^ k * s ≤ D * s ^ 2`
for every `k = Nat.clog D s ≥ 1` and every `beta ∈ (0, 1]`. See
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

namespace Real

/-- Uniform sample size, single-base round count `k = Nat.clog D s`, node bound
`M = D ^ k * s ≤ D * s ^ 2`, overlap scale `a = 3 / (32 * D ^ 2 * s ^ 3)`, and
quadratic accuracy `tau = a ^ 2 / 1048576` for an arbitrary per-merge failure
target `beta ∈ (0, 1]`. Supporting ALVV, arXiv:1602.08828v2, Figure
`fig:merge-prime`, lines 1664–1673, and lines 1777–1817. -/
theorem interleaved_single_base_sample_and_accuracy_bounds
    (r D : ℕ) (beta : ℝ) (hr : 1 ≤ r) (hD : 4 ≤ D) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) :
    let w := 1 + log (r : ℝ) + log (1 / beta)
    let A := log (D : ℝ) + w
    let s := Entropy.uniformMergeSampleSize D r beta
    let k := Nat.clog D s
    let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)
    let tau := a ^ 2 / 1048576
    1 ≤ w ∧ 2 ≤ s ∧ (s : ℝ) ≤ 4097 * (r : ℝ) * A ∧ log (s : ℝ) ≤ 13 * A ∧
      1 ≤ k ∧ s ≤ D ^ k ∧ D ^ k ≤ D * s ∧ M ≤ D * s ^ 2 ∧
      0 < a ∧ a ≤ 1 / 100 ∧ a ≤ 3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) ∧
      0 < tau ∧ tau ≤ 1 / 10000 ∧ 200 * tau ≤ 1 ∧ 4 * tau ≤ a ^ 2 / 16384 ∧
      4 * log (D : ℝ) ≤ log (1 / tau) ∧
      log (1 / tau) ≤ 28 + 4 * log (D : ℝ) + 6 * log (s : ℝ) := by
  intro w A s k M a tau
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hDR : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith only [hDR]
  have hlogr : 0 ≤ log (r : ℝ) := log_nonneg hrR
  have hlogD : 0 ≤ log (D : ℝ) := log_nonneg (by linarith only [hDR])
  have hlogbeta : 0 ≤ log (1 / beta) :=
    log_nonneg ((one_le_div hbeta).mpr hbeta1)
  have hw : 1 ≤ w := by dsimp only [w]; linarith only [hlogr, hlogbeta]
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hlogD, hw]
  have hlogrA : log (r : ℝ) ≤ A - 1 := by dsimp only [A, w]; linarith only [hlogD, hlogbeta]
  have hAeq : 1 + log (r : ℝ) + log (D : ℝ) + log (1 / beta) = A := by
    dsimp only [A, w]; ring
  have hsEq : s = Nat.ceil (4096 * (r : ℝ) * A) := by
    dsimp only [s, Entropy.uniformMergeSampleSize]; rw [hAeq]
  obtain ⟨hs1, hsLower, hsUpper, hsLog⟩ := viable_node_sample_size_log_bound hr hA hlogrA
  rw [← hsEq] at hs1 hsLower hsUpper hsLog
  have hs2 : 2 ≤ s := by
    have h2 : (2 : ℝ) ≤ 4096 * (r : ℝ) * A := by nlinarith only [hrR, hA]
    exact_mod_cast h2.trans hsLower
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hs0 : (0 : ℝ) < s := by linarith only [hsR]
  have hlogs : 0 ≤ log (s : ℝ) := log_nonneg (by linarith only [hsR])
  obtain ⟨hk1, hBk, hDkUpper, hMUpper⟩ :=
    Nat.merge_single_base_rounds_bounds (by omega : 2 ≤ D) hs2
  change 1 ≤ k at hk1
  change s ≤ D ^ k at hBk
  change D ^ k ≤ D * s at hDkUpper
  change M ≤ D * s ^ 2 at hMUpper
  clear_value M k s A w
  have hD2k : D ^ (2 * k) * s ≤ D ^ 2 * s ^ 3 := by
    calc
      D ^ (2 * k) * s = (D ^ k) ^ 2 * s := by rw [Nat.mul_comm 2 k, pow_mul]
      _ ≤ (D * s) ^ 2 * s := Nat.mul_le_mul_right s (Nat.pow_le_pow_left hDkUpper 2)
      _ = D ^ 2 * s ^ 3 := by ring
  have hD2kR : (D : ℝ) ^ (2 * k) * (s : ℝ) ≤ (D : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
    exact_mod_cast hD2k
  have ha : 0 < a := by dsimp only [a]; positivity
  have hprod : (128 : ℝ) ≤ (D : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
    have h1 : (16 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hDR]
    have h2 : (8 : ℝ) ≤ (s : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hsR 3
      norm_num at h
      exact h
    nlinarith only [h1, h2]
  have ha1 : a ≤ 1 / 100 := by
    dsimp only [a]
    apply (div_le_iff₀ (by positivity : 0 < 32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)).mpr
    linarith only [hprod]
  have haLe : a ≤ 3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) := by
    dsimp only [a]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [hD2kR]
  have haSq : a ^ 2 ≤ 1 / 10000 := by nlinarith only [ha, ha1]
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have htauSmall : tau ≤ 1 / 10000 := by dsimp only [tau]; linarith only [haSq]
  have heps1 : 200 * tau ≤ 1 := by dsimp only [tau]; linarith only [haSq]
  have htauRef : 4 * tau ≤ a ^ 2 / 16384 := by dsimp only [tau]; nlinarith only [sq_nonneg a]
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hlog2up : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hratio0 : 0 ≤ log (32 / 3 : ℝ) := log_nonneg (by norm_num)
  have hratioup : log (32 / 3 : ℝ) ≤ 4 := by
    calc
      log (32 / 3 : ℝ) ≤ log ((2 : ℝ) ^ 4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := log_pow 2 4
      _ ≤ 4 := by linarith only [hlog2up]
  have haInv : 1 / a = (32 / 3 : ℝ) * (D : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
    dsimp only [a]; rw [one_div_div]; ring
  have hloga : log (1 / a) = log (32 / 3 : ℝ) + 2 * log (D : ℝ) + 3 * log (s : ℝ) := by
    rw [haInv,
      log_mul (by positivity : (32 / 3 : ℝ) * (D : ℝ) ^ 2 ≠ 0) (pow_ne_zero 3 hs0.ne'),
      log_mul (by norm_num : (32 / 3 : ℝ) ≠ 0) (pow_ne_zero 2 hD0.ne'),
      log_pow, log_pow]
    norm_num
  have htauInv : 1 / tau = 1048576 / a ^ 2 := by dsimp only [tau]; rw [one_div_div]
  have hlogNum : log (1048576 : ℝ) = 20 * log 2 := by
    calc
      log (1048576 : ℝ) = log ((2 : ℝ) ^ 20) := by norm_num
      _ = 20 * log 2 := log_pow 2 20
  have hlogtau : log (1 / tau) = 20 * log 2 + 2 * log (1 / a) := by
    rw [htauInv, log_div (by norm_num : (1048576 : ℝ) ≠ 0) (pow_ne_zero 2 ha.ne'),
      log_pow, hlogNum, one_div, log_inv]
    ring
  rw [hlogtau, hloga]
  refine ⟨hw, hs2, hsUpper, hsLog, hk1, hBk, hDkUpper, hMUpper, ha, ha1, haLe,
    htau, htauSmall, heps1, htauRef, ?_, ?_⟩
  · linarith only [hlog2, hratio0, hlogs]
  · linarith only [hlog2up, hratioup]

/-- Independent truncation threshold width bounds at the single-base count
`D = D_inner ^ 2 = (m * ell ^ 2) ^ (44 * ell)` for an arbitrary per-merge
failure target `beta ∈ (0, 1]`. Supporting ALVV, arXiv:1602.08828v2, lines
1010–1024 and 1777–1817. -/
theorem interleaved_single_base_threshold_width_bounds
    (Ctail C : ℝ) (m r : ℕ) (g beta : ℝ)
    (hCtail : 21 ≤ Ctail) (hC : 21 ≤ C) (hm : 50 ≤ m) (hr : 1 ≤ r)
    (hg : 0 < g) (hg1 : g ≤ 1) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) :
    let w := 1 + log (r : ℝ) + log (1 / beta)
    let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + sqrt w * v ^ 3 / sqrt g))
    let Dinner := (m * ell ^ 2) ^ (22 * ell)
    let D := Dinner ^ 2
    let s := Entropy.uniformMergeSampleSize D r beta
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)
    let tau := a ^ 2 / 1048576
    let t := Ctail * (1 + log (1 / g) + log (1 / tau))
    let B := log ((m : ℝ) * (ell : ℝ) ^ 2)
    1 ≤ w ∧ 21 ≤ ell ∧ 2 ≤ Dinner ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ B ∧
      log (Dinner : ℝ) = 22 * (ell : ℝ) * B ∧
      log (D : ℝ) = 44 * (ell : ℝ) * B ∧
      21 ≤ t ∧ 3 * log (Dinner : ℝ) + log 800000 / 4 ≤ t ∧
      t ≤ 4000 * Ctail * ((ell : ℝ) * B + w) := by
  intro w v ell Dinner D s a tau t B
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlogr : 0 ≤ log (r : ℝ) := log_nonneg hrR
  have hlogbeta : 0 ≤ log (1 / beta) := log_nonneg ((one_le_div hbeta).mpr hbeta1)
  have hw : 1 ≤ w := by dsimp only [w]; linarith only [hlogr, hlogbeta]
  obtain ⟨hell, hfirst, _hsecond, _hupper, _hbase, _hlogDinner⟩ :=
    interleaved_filter_scale_count_bounds C m g w hC hm hg hg1 hw
  change 21 ≤ ell at hell
  have hell0 : 0 ≤ (ell : ℝ) := Nat.cast_nonneg _
  have hellR : (21 : ℝ) ≤ ell := by exact_mod_cast hell
  have hellpos : (0 : ℝ) < ell := by linarith only [hellR]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hmPos : (0 : ℝ) < m := by linarith only [hmR]
  have hbase2 : 2 ≤ m * ell ^ 2 := by
    have hsq : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    nlinarith only [hm, hsq]
  have hDinner : 2 ≤ Dinner := Nat.one_lt_pow (by omega : 22 * ell ≠ 0) (by omega)
  have hD : 4 ≤ D := by dsimp only [D]; nlinarith only [hDinner]
  obtain ⟨_, hs2, _, hsLog, _, _, _, _, _, _, _, _, _, _, _, htauLo, htauHi⟩ :=
    interleaved_single_base_sample_and_accuracy_bounds r D beta hr hD hbeta hbeta1
  change 2 ≤ s at hs2
  change log (s : ℝ) ≤ 13 * (log (D : ℝ) + w) at hsLog
  change 4 * log (D : ℝ) ≤ log (1 / tau) at htauLo
  change log (1 / tau) ≤ 28 + 4 * log (D : ℝ) + 6 * log (s : ℝ) at htauHi
  clear_value tau a s
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith only [hmR])
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogw : 0 ≤ log (1 + w) := log_nonneg (by linarith only [hw])
  have hv : 1 ≤ v := one_le_interleaved_log_scale m g w hmR hg hg1 hw
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hInv : (ell : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith only [hellR])
  have hlogEll := one_sub_inv_le_log_of_pos hellpos
  have hBexp : B = log (m : ℝ) + 2 * log (ell : ℝ) := by
    dsimp only [B]
    rw [log_mul hmPos.ne' (pow_ne_zero 2 hellpos.ne'), log_pow]
    norm_num
  have hB : 1 ≤ B := by rw [hBexp]; linarith only [hlogm, hlogEll, hInv]
  have hDinnerCast : (Dinner : ℝ) = ((m : ℝ) * (ell : ℝ) ^ 2) ^ (22 * ell) := by
    simp only [Dinner, Nat.cast_pow, Nat.cast_mul]
  have hlogDinnerEq : log (Dinner : ℝ) = 22 * (ell : ℝ) * B := by
    rw [hDinnerCast]
    simpa only [B, Nat.cast_mul, Nat.cast_ofNat] using
      log_pow ((m : ℝ) * (ell : ℝ) ^ 2) (22 * ell)
  have hlogDEq : log (D : ℝ) = 44 * (ell : ℝ) * B := by
    have hDcast : (D : ℝ) = (Dinner : ℝ) ^ 2 := by simp only [D, Nat.cast_pow]
    rw [hDcast, log_pow, hlogDinnerEq]
    ring
  have hvEll : v ≤ (ell : ℝ) := by
    have hv6 : v ≤ v ^ 6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hv (by decide : 1 ≤ 6)
    have hCv : v ^ 6 ≤ C * v ^ 6 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ C by linarith only [hC]) (pow_nonneg hv0 6)
    have hgEll : g * (ell : ℝ) ≤ (ell : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 hell0
    exact hv6.trans (hCv.trans (hfirst.trans hgEll))
  have hEllB : (ell : ℝ) ≤ (ell : ℝ) * B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hell0
  have hgapLog : 1 + log (1 / g) ≤ (ell : ℝ) * B := by
    have hgv : 1 + log (1 / g) ≤ v := by dsimp only [v]; linarith only [hlogm, hlogw]
    exact hgv.trans (hvEll.trans hEllB)
  have hC0 : 0 ≤ Ctail := by linarith only [hCtail]
  have hlogDinner0 : 0 ≤ log (Dinner : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ Dinner by omega))
  have hinner : 1 + 8 * log (Dinner : ℝ) ≤ 1 + log (1 / g) + log (1 / tau) := by
    linarith only [htauLo, hlogDinnerEq, hlogDEq, hlogg]
  have htlower : 21 * (1 + 8 * log (Dinner : ℝ)) ≤ t :=
    mul_le_mul hCtail hinner (by linarith only [hlogDinner0]) hC0
  have ht21 : 21 ≤ t := by nlinarith only [htlower, hlogDinner0]
  have htPower : 3 * log (Dinner : ℝ) + log 800000 / 4 ≤ t := by
    nlinarith only [htlower, hlogDinner0, log_filter_margin_le]
  have hEB : 1 ≤ (ell : ℝ) * B := one_le_mul_of_one_le_of_one_le (by linarith only [hellR]) hB
  have hinnerUp : 1 + log (1 / g) + log (1 / tau) ≤ 4000 * ((ell : ℝ) * B + w) := by
    linarith only [htauHi, hsLog, hgapLog, hlogDEq, hEB, hw]
  have htUpper : t ≤ 4000 * Ctail * ((ell : ℝ) * B + w) := by
    calc
      t ≤ Ctail * (4000 * ((ell : ℝ) * B + w)) := mul_le_mul_of_nonneg_left hinnerUp hC0
      _ = 4000 * Ctail * ((ell : ℝ) * B + w) := by ring
  exact ⟨hw, hell, hDinner, hD, hs2, hB, hlogDinnerEq, hlogDEq, ht21, htPower, htUpper⟩

/-- Single-base Chebyshev filter tradeoff `D ^ 6 * Delta = 1 / 200000 ≤ 1 / 100000`
and uniform exponential suppression across `R ∈ (0, 3 * t + 4 * ell]` for every
per-merge failure parameter `beta ∈ (0, 1]`. Supporting ALVV,
arXiv:1602.08828v2, lines 1010–1024 and 1777–1817. -/
theorem interleaved_single_base_filter_tradeoff
    (Ctail C : ℝ) (m r : ℕ) (g beta : ℝ)
    (hCtail : 21 ≤ Ctail) (hC : 21 ≤ C)
    (habsorb : (100000 * (4000 * Ctail)) * (14 + 2 * log (C + 1)) ^ 3 ≤ C)
    (hm : 50 ≤ m) (hr : 1 ≤ r) (hg : 0 < g) (hg1 : g ≤ 1)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) :
    let w := 1 + log (r : ℝ) + log (1 / beta)
    let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + sqrt w * v ^ 3 / sqrt g))
    let Dinner := (m * ell ^ 2) ^ (22 * ell)
    let D := Dinner ^ 2
    let s := Entropy.uniformMergeSampleSize D r beta
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)
    let tau := a ^ 2 / 1048576
    let t := Ctail * (1 + log (1 / g) + log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 6
    (D : ℝ) ^ 6 * Delta = 1 / 200000 ∧ (D : ℝ) ^ 6 * Delta ≤ 1 / 100000 ∧
      ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * exp (-2 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta := by
  intro w v ell Dinner D s a tau t Delta
  let B := log ((m : ℝ) * (ell : ℝ) ^ 2)
  let T0 := 4000 * Ctail
  let P := 3 * log (Dinner : ℝ) + log 800000 / 4
  obtain ⟨hw, hell, hDinner, hD, _hs2, hB, hlogDinnerEq, _hlogDEq, _ht21, htPower, htWidth⟩ :=
    interleaved_single_base_threshold_width_bounds Ctail C m r g beta hCtail hC hm hr hg hg1
      hbeta hbeta1
  change 21 ≤ ell at hell
  change 2 ≤ Dinner at hDinner
  change 4 ≤ D at hD
  change 1 ≤ B at hB
  change log (Dinner : ℝ) = 22 * (ell : ℝ) * B at hlogDinnerEq
  change P ≤ t at htPower
  change t ≤ T0 * ((ell : ℝ) * B + w) at htWidth
  have hE0 : 0 ≤ (ell : ℝ) := Nat.cast_nonneg _
  have hE1 : (1 : ℝ) ≤ ell := by exact_mod_cast (show 1 ≤ ell by omega)
  have hDinner0 : (0 : ℝ) < Dinner := by exact_mod_cast (show 0 < Dinner by omega)
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hP0 : 0 ≤ P := by
    have hlogDinner0 : 0 ≤ log (Dinner : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ Dinner by omega))
    have hlogMargin : 0 ≤ log (800000 : ℝ) := log_nonneg (by norm_num)
    dsimp only [P]
    positivity
  have hEB : 1 ≤ (ell : ℝ) * B := one_le_mul_of_one_le_of_one_le hE1 hB
  have hdegree : P ≤ 72 * (ell : ℝ) * B := by
    dsimp only [P]
    linarith only [hlogDinnerEq, hEB, log_filter_margin_le]
  have hK : 1 ≤ 100000 * T0 := by dsimp only [T0]; linarith only [hCtail]
  obtain ⟨hfirst, hsecond⟩ := interleaved_filter_scale_dominates_width
    (100000 * T0) C m g w hK hC habsorb hm hg hg1 hw
  change 100000 * T0 * B ^ 3 ≤ g * (ell : ℝ) at hfirst
  change 100000 * T0 * w * B ^ 2 ≤ g * (ell : ℝ) ^ 2 at hsecond
  have hT0 : 0 ≤ T0 := by dsimp only [T0]; linarith only [hCtail]
  have hfourth := interleaved_fourth_power_bound T0 g ell B w t P
    hT0 hg.le hE0 (by linarith only [hB]) (by linarith only [hw]) hP0 htWidth hdegree
    hfirst hsecond
  have hbase : 7 ≤ (ell : ℝ) * (4 * g / 5) := by
    have hlow : 100000 * T0 ≤ 100000 * T0 * B ^ 3 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hB : 1 ≤ B ^ 3)
        (by positivity)
    have hK21 : 21 ≤ 100000 * T0 := by dsimp only [T0]; linarith only [hCtail]
    have hscale21 : 21 ≤ g * (ell : ℝ) := hK21.trans (hlow.trans hfirst)
    nlinarith only [hscale21]
  have hDeltaEq : (D : ℝ) ^ 6 * Delta = 1 / 200000 := by
    dsimp only [Delta]; field_simp [hD0.ne']
  have hDpow : (D : ℝ) ^ 6 = (Dinner : ℝ) ^ 12 := by
    have hcast : (D : ℝ) = (Dinner : ℝ) ^ 2 := by simp only [D, Nat.cast_pow]
    rw [hcast, ← pow_mul]
  refine ⟨hDeltaEq, by rw [hDeltaEq]; norm_num, ?_⟩
  intro R hR hRwidth
  have hexponent := independent_truncation_filter_exponent (ell : ℝ) t (4 * g / 5) P R
    hE0 hP0 htPower hbase hfourth hR hRwidth
  have hproduct := chebyshev_squared_count_tradeoff Dinner
    ((ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)) hDinner0 hexponent
  apply (le_div_iff₀ (pow_pos hD0 6)).mpr
  rw [mul_comm, hDpow]
  have harg := (mul_assoc (-2 : ℝ) ((ell : ℝ) ^ 2) (sqrt ((4 * g / 5) / R))).symm
  simpa only [harg] using hproduct

/-- Leaf domination of the single-base counts: `q ^ (4 * ell) ≤ D ≤ D ^ k * s` for
`D = ((m * ell ^ 2) ^ (22 * ell)) ^ 2` and `q ≤ m`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1817. -/
private theorem pow_leaf_width_le_single_base {q m ell s k D : ℕ} (hqm : q ≤ m) (hm : 1 ≤ m)
    (hell : 1 ≤ ell) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hDeq : D = ((m * ell ^ 2) ^ (22 * ell)) ^ 2) :
    q ^ (4 * ell) ≤ D ∧ D ≤ D ^ k * s := by
  have hsq : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell hell
  constructor
  · calc
      q ^ (4 * ell) ≤ m ^ (4 * ell) := Nat.pow_le_pow_left hqm (4 * ell)
      _ ≤ (m * ell ^ 2) ^ (4 * ell) :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m hsq) (4 * ell)
      _ ≤ (m * ell ^ 2) ^ (22 * ell) :=
        Nat.pow_le_pow_right (Nat.mul_pos hm hsq) (Nat.mul_le_mul_right ell (by decide))
      _ ≤ ((m * ell ^ 2) ^ (22 * ell)) ^ 2 := Nat.le_pow two_pos
      _ = D := hDeq.symm
  · exact (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk) D).trans (Nat.le_mul_of_pos_right _ hs)

/-- Universal constants construct the single-base interleaved physical parameters
for every local scale `m ≥ 50`, multiplicity `r ≥ 1`, capped gap `g ∈ (0, 1]`,
and arbitrary per-merge failure rate `beta ∈ (0, 1]`. Taking `D = D_inner ^ 2 =
(m * ell ^ 2) ^ (44 * ell)` and `k = Nat.clog D s` yields `M = D ^ k * s ≤
D * s ^ 2`, `D ^ 6 * Delta = 1 / 200000 ≤ 1 / 100000`, physical tail and
Chebyshev filter suppression, and leaf domination `q ^ (4 * ell) ≤ D ≤ M`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673,
and Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_interleaved_single_base_physical_scalar_parameters :
    ∃ Ctail C : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧
      ∀ (m r : ℕ) (g beta : ℝ), 50 ≤ m → 1 ≤ r → 0 < g → g ≤ 1 →
      0 < beta → beta ≤ 1 →
      let w := 1 + log (r : ℝ) + log (1 / beta)
      let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + w)
      let ell := Nat.ceil (C * (v ^ 6 / g + sqrt w * v ^ 3 / sqrt g))
      let Dinner := (m * ell ^ 2) ^ (22 * ell)
      let D := Dinner ^ 2
      let s := Entropy.uniformMergeSampleSize D r beta
      let k := Nat.clog D s
      let M := D ^ k * s
      let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)
      let tau := a ^ 2 / 1048576
      let epsilon := 200 * tau
      let t := Ctail * (1 + log (1 / g) + log (1 / tau))
      let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 6
      21 ≤ ell ∧ 2 ≤ Dinner ∧ 4 ≤ D ∧ 2 ≤ s ∧
        (s : ℝ) ≤ 4097 * (r : ℝ) * (log (D : ℝ) + w) ∧
        1 ≤ k ∧ s ≤ D ^ k ∧ D ^ k ≤ D * s ∧ M ≤ D * s ^ 2 ∧
        0 < a ∧ a ≤ 1 / 100 ∧ a ≤ 3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) ∧
        0 < tau ∧ tau ≤ 1 / 10000 ∧ 4 * tau ≤ a ^ 2 / 16384 ∧
        0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
        (288 * exp (11 / 8)) * exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
        (D : ℝ) ^ 6 * Delta = 1 / 200000 ∧ (D : ℝ) ^ 6 * Delta ≤ 1 / 100000 ∧
        log (D : ℝ) ≤ 44 * (C + 1) * (14 + 2 * log (C + 1)) *
          (v ^ 7 / g + sqrt w * v ^ 4 / sqrt g) ∧
        (∀ q : ℕ, q ≤ m → q ^ (4 * ell) ≤ D ∧ D ≤ M) ∧
        ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
          (2 * exp (-2 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta := by
  obtain ⟨Ctail, hCtail, hthreshold⟩ := exists_independent_truncation_threshold_constant
  have hK : 0 < 100000 * (4000 * Ctail) := by linarith only [hCtail]
  obtain ⟨C, hC, _hM, habsorb⟩ :=
    exists_interleaved_log_absorption_constant (100000 * (4000 * Ctail)) 21 hK
  refine ⟨Ctail, C, hCtail, hC, ?_⟩
  intro m r g beta hm hr hg hg1 hbeta hbeta1 w v ell Dinner D s k M a tau epsilon t Delta
  obtain ⟨hw, hell, hDinner, hD, hs2, _hB, _hlogDinner, _hlogD, ht21, _htPower, _htWidth⟩ :=
    interleaved_single_base_threshold_width_bounds Ctail C m r g beta hCtail hC hm hr hg hg1
      hbeta hbeta1
  change 21 ≤ ell at hell
  change 2 ≤ Dinner at hDinner
  change 4 ≤ D at hD
  change 2 ≤ s at hs2
  obtain ⟨_, _, hsUpper, _, hk1, hBk, hDkUpper, hMUpper, ha, ha1, haLe,
    htau, htauSmall, heps1, htauRef, _, _⟩ :=
    interleaved_single_base_sample_and_accuracy_bounds r D beta hr hD hbeta hbeta1
  change 0 < tau at htau
  change tau ≤ 1 / 10000 at htauSmall
  obtain ⟨_ht, htail⟩ := hthreshold g tau hg hg1 htau (htauSmall.trans (by norm_num))
  have htauEpsilon : tau ≤ epsilon := by dsimp only [epsilon]; linarith only [htau]
  have htailEpsilon : (288 * exp (11 / 8)) * exp (-(t - g) / 8) ≤ epsilon * g / 1000000 :=
    htail.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right htauEpsilon hg.le) (by norm_num))
  obtain ⟨hDeltaEq, hDeltaLe, hfilter⟩ := interleaved_single_base_filter_tradeoff
    Ctail C m r g beta hCtail hC habsorb hm hr hg hg1 hbeta hbeta1
  obtain ⟨_, _, _, _, _, hlogDinner⟩ :=
    interleaved_filter_scale_count_bounds C m g w hC hm hg hg1 hw
  have hlogD : log (D : ℝ) ≤ 44 * (C + 1) * (14 + 2 * log (C + 1)) *
      (v ^ 7 / g + sqrt w * v ^ 4 / sqrt g) := by
    have hcast : (D : ℝ) = (Dinner : ℝ) ^ 2 := by simp only [D, Nat.cast_pow]
    rw [hcast, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hlogDinner]
  have hleaf : ∀ q : ℕ, q ≤ m → q ^ (4 * ell) ≤ D ∧ D ≤ M := fun _ hqm ↦
    pow_leaf_width_le_single_base hqm (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hell)
      (Nat.zero_lt_of_lt hs2) hk1 rfl
  exact ⟨hell, hDinner, hD, hs2, hsUpper, hk1, hBk, hDkUpper, hMUpper,
    ha, ha1, haLe, htau, htauSmall, htauRef,
    mul_pos (by norm_num : (0 : ℝ) < 200) htau, heps1, ht21, htailEpsilon,
    hDeltaEq, hDeltaLe, hlogD, hleaf, hfilter⟩

/-- For any chain length `L`, reference bound `Dref ≥ 1`, and overlap scale `a > 0`,
the coarse final-refinement radius `1 / (1000 * (Dref * ⌈1 / a⌉₊) * √(L + 1))` is bounded
by the tree radius cap `a / (256 * Dref * √(L + 1))`. Supporting ALVV, arXiv:1602.08828v2,
`eq:algo-xi-dg`, lines 1800–1805. -/
theorem interleaved_single_base_tree_radius_le {L Dref : ℕ} {a : ℝ}
    (hDref : 1 ≤ Dref) (ha : 0 < a) :
    1 / (1000 * ((Dref * Nat.ceil (1 / a) : ℕ) : ℝ) * sqrt ((L : ℝ) + 1)) ≤
      a / (256 * (Dref : ℝ) * sqrt ((L : ℝ) + 1)) := by
  have hNtree : 1 ≤ Nat.ceil (1 / a) := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr ha)
  have hDref0 : (0 : ℝ) < Dref := by exact_mod_cast Nat.zero_lt_one.trans_le hDref
  have hNtree0 : (0 : ℝ) < Nat.ceil (1 / a) := by exact_mod_cast Nat.zero_lt_one.trans_le hNtree
  have hroot : 0 < sqrt ((L : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have haN : 1 ≤ a * (Nat.ceil (1 / a) : ℝ) := by
    have hb := (div_le_iff₀ ha).mp (Nat.le_ceil (1 / a)); linarith only [hb]
  have hDR : 0 < (Dref : ℝ) * sqrt ((L : ℝ) + 1) := mul_pos hDref0 hroot
  rw [Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right haN hDR.le, hDR.le]

private theorem effective_length_for_failure (L : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    let Leff := max L (Nat.ceil (sqrt (1 / beta)))
    L ≤ Leff ∧ 1 / beta ≤ ((Leff : ℝ) + 1) ^ 2 ∧
      (Leff : ℝ) + 1 ≤ ((L : ℝ) + 1) * (2 + sqrt (1 / beta)) := by
  intro Leff
  have hLLeff : L ≤ Leff := le_max_left _ _
  have hsq : sqrt (1 / beta) ≤ (Leff : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right L _)
  have hbetaLeff : 1 / beta ≤ ((Leff : ℝ) + 1) ^ 2 := by
    calc
      1 / beta = sqrt (1 / beta) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ (Leff : ℝ) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hsq 2
      _ ≤ ((Leff : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  have hLeffUpper : (Leff : ℝ) + 1 ≤ ((L : ℝ) + 1) * (2 + sqrt (1 / beta)) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have h2sq : (1 : ℝ) ≤ 2 + sqrt (1 / beta) := by linarith [sqrt_nonneg (1 / beta)]
    have hcast : (Leff : ℝ) = max (L : ℝ) (Nat.ceil (sqrt (1 / beta)) : ℝ) := Nat.cast_max _ _
    rw [hcast]
    rcases le_total (L : ℝ) (Nat.ceil (sqrt (1 / beta)) : ℝ) with h | h
    · rw [max_eq_right h]
      have hceil := (Nat.ceil_lt_add_one (sqrt_nonneg (1 / beta))).le
      exact (by linarith only [hceil] : _ ≤ 2 + sqrt (1 / beta)).trans
        (le_mul_of_one_le_left (by positivity) hL1)
    · rw [max_eq_left h]
      exact le_mul_of_one_le_right (by positivity) h2sq
  exact ⟨hLLeff, hbetaLeff, hLeffUpper⟩

private theorem sampleOnce_dsm_polynomial_bounds
    {KD C0 Cdsm : ℝ} {kPoly Leff r D s M : ℕ} {beta : ℝ}
    (hKD : 0 ≤ KD) (hC0 : 0 < C0) (hCdsmEq : Cdsm = exp KD * (8194 * (KD + 1)) ^ 2)
    (hp4k : Nat.ceil (2 * KD) + 4 ≤ kPoly)
    (hr : 1 ≤ r) (hD4 : 4 ≤ D) (hs2 : 2 ≤ s) (hMle : M ≤ D * s ^ 2)
    (hbeta : 0 < beta) (hbetaLeff : 1 / beta ≤ ((Leff : ℝ) + 1) ^ 2)
    (hlogD : log (D : ℝ) ≤ KD * (1 + log (r : ℝ) + log (1 / beta)))
    (hsUpper : (s : ℝ) ≤ 4097 * (r : ℝ) * (log (D : ℝ) + (1 + log (r : ℝ) + log (1 / beta)))) :
    let C := max C0 Cdsm
    let Z0 := ((Leff : ℝ) + 1) * ((r : ℝ) + 1)
    log (D : ℝ) ≤ KD * (1 + log (r : ℝ) + 2 * log ((Leff : ℝ) + 1)) ∧
    (s : ℝ) ≤ 4097 * (r : ℝ) * (log (D : ℝ) + (1 + log (r : ℝ) + 2 * log ((Leff : ℝ) + 1))) ∧
    (D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly := by
  intro C Z0
  have hC : 0 < C := lt_max_of_lt_left hC0
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hLeff1 : (1 : ℝ) ≤ (Leff : ℝ) + 1 := by
      linarith only [(Nat.cast_nonneg Leff : (0 : ℝ) ≤ Leff)]
  have hww' : 1 + log (r : ℝ) + log (1 / beta) ≤ 1 + log (r : ℝ) + 2 * log ((Leff : ℝ) + 1) := by
    have h1 := log_le_log (one_div_pos.mpr hbeta) hbetaLeff
    rw [log_pow, Nat.cast_ofNat] at h1
    linarith only [h1]
  have hlogD_w' := hlogD.trans (mul_le_mul_of_nonneg_left hww' hKD)
  have hsUpper_w' := hsUpper.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hww') (by positivity))
  have hZ0 : 1 ≤ Z0 := one_le_mul_of_one_le_of_one_le hLeff1 (by linarith only [hrR])
  have hrlZ0 : (r : ℝ) * ((Leff : ℝ) + 1) ≤ Z0 := by
    dsimp only [Z0]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  obtain ⟨hDpoly, hSpoly⟩ := interleaved_count_sample_polynomial_bounds KD hKD D s (by omega)
    (r : ℝ) ((Leff : ℝ) + 1) Z0 hrR hLeff1 hrlZ0 hlogD_w' hsUpper_w'
  have hCdsm0 : 0 ≤ Cdsm := hCdsmEq ▸ by positivity
  have hDbound : (D : ℝ) ≤ C * Z0 ^ kPoly := by
    have h1 : exp KD ≤ Cdsm := hCdsmEq ▸ le_mul_of_one_le_right (exp_pos KD).le
      (one_le_pow₀ (by linarith only [hKD] : (1 : ℝ) ≤ 8194 * (KD + 1)))
    exact hDpoly.trans ((mul_le_mul h1 (pow_le_pow_right₀ hZ0 (by omega))
      (by positivity) hCdsm0).trans
      (mul_le_mul_of_nonneg_right (le_max_right C0 Cdsm) (by positivity)))
  have hSbound : (s : ℝ) ≤ C * Z0 ^ kPoly := by
    have h1 : 8194 * (KD + 1) ≤ Cdsm := hCdsmEq ▸
      (by nlinarith only [hKD] : 8194 * (KD + 1) ≤ (8194 * (KD + 1)) ^ 2).trans
        (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr hKD))
    exact hSpoly.trans ((mul_le_mul h1 (pow_le_pow_right₀ hZ0 (by omega))
      (by positivity) hCdsm0).trans
      (mul_le_mul_of_nonneg_right (le_max_right C0 Cdsm) (by positivity)))
  have hMbound : (M : ℝ) ≤ C * Z0 ^ kPoly := by
    have hMR : (M : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hMle
    calc
      (M : ℝ) ≤ (exp KD * Z0 ^ Nat.ceil (2 * KD)) * (8194 * (KD + 1) * Z0 ^ 2) ^ 2 :=
        hMR.trans (mul_le_mul hDpoly (pow_le_pow_left₀ (Nat.cast_nonneg s) hSpoly 2)
          (by positivity) (by positivity))
      _ = Cdsm * Z0 ^ (Nat.ceil (2 * KD) + 4) := by
        rw [hCdsmEq, mul_pow (8194 * (KD + 1)), ← pow_mul Z0, pow_add Z0]; ring
      _ ≤ C * Z0 ^ kPoly := mul_le_mul (le_max_right C0 Cdsm)
        (pow_le_pow_right₀ hZ0 hp4k) (by positivity) hC.le
  exact ⟨hlogD_w', hsUpper_w', hDbound, hSbound, hMbound⟩

private theorem sampleOnce_ref_profile_mono {g u K0 x y : ℝ}
    (hg : 0 < g) (hu : 0 ≤ u) (hK0 : 0 ≤ K0) (hx : 1 ≤ x) (hxy : x ≤ y) :
    K0 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + log x) ≤
    K0 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u) * (1 + log y) := by
  have hy : 0 ≤ y := by linarith only [hx, hxy]
  have hpow : x ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) :=
    rpow_le_rpow (by linarith only [hx]) hxy (by norm_num)
  have hlog : log x ≤ log y := log_le_log (by linarith only [hx]) hxy
  have hlogx : 0 ≤ log x := log_nonneg hx
  have hfac : 0 ≤ K0 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u) := by positivity
  gcongr

private theorem nat_bout_mono {k c1 c2 n1 n2 l1 l2 m1 m2 : ℕ}
    (hc : c1 ≤ c2) (hn : n1 ≤ n2) (hl : l1 ≤ l2) (hm : m1 ≤ m2) :
    ((k * (c1 * n1) ^ 2 * l1 * m1 ^ 2 : ℕ) : ℝ) ≤
      ((k * (c2 * n2) ^ 2 * l2 * m2 ^ 2 : ℕ) : ℝ) := by
  exact Nat.cast_le.mpr (by gcongr)

private theorem sampleOnce_log_max_bound
    {gamma g u U0 K KD CK C0 Cdegree Ccoeff : ℝ}
    (hgamma : 0 < gamma) (hg : 0 < g) (hg1 : g ≤ 1) (hgGamma : g ≤ gamma)
    (hu : 0 ≤ u) (hU0 : 1 ≤ U0) (huU : u ≤ U0) (hloggU : log (1 / g) ≤ U0)
    (hK : 0 ≤ K) (hKD : 0 ≤ KD) (hCK : 0 ≤ CK) (hcount : KD ≤ CK * U0 ^ 7 / g)
    (hCcoeff : Ccoeff = 70000000 * (K + 1) * (CK + 4))
    (hlogC0 : log (max C0 1) ≤ 10000000 * (K + 1) *
      (u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u + 1) *
      (1 + KD + log (1 / g) + log (1 + 1 / gamma))) :
    let Cdsm := exp KD * (8194 * (KD + 1)) ^ 2
    log (max (max C0 Cdsm) 1) ≤ max Cdegree Ccoeff * U0 ^ 10 / g ^ 2 := by
  intro Cdsm
  have hgInv : 1 ≤ 1 / g := (le_div_iff₀ hg).mpr (by simpa using hg1)
  have hCdsm1 : 1 ≤ Cdsm := one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hKD)
    (one_le_pow₀ (by linarith only [hKD] : (1 : ℝ) ≤ 8194 * (KD + 1)))
  have hlogCdsm : log Cdsm ≤ 10000000 * (K + 1) *
      (u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u + 1) *
      (1 + KD + log (1 / g) + log (1 + 1 / gamma)) := by
    have hlogS : log (8194 * (KD + 1)) ≤ 8194 + KD := by
      rw [log_mul (by norm_num) (by positivity)]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8194),
        log_le_sub_one_of_pos (by positivity : 0 < KD + 1), hKD]
    have hraw : log Cdsm ≤ 16388 + 3 * KD := by
      dsimp only [Cdsm]
      rw [log_mul (exp_pos KD).ne' (by positivity), log_exp, log_pow]
      norm_num only [Nat.cast_ofNat]; linarith only [hlogS]
    have hfac1 : 1 ≤ u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u + 1 := by
      have : 0 ≤ u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u := by positivity
      linarith only [this]
    have hfac2 : 1 + KD ≤ 1 + KD + log (1 / g) + log (1 + 1 / gamma) := by
      have h1 : 0 ≤ log (1 / g) := log_nonneg hgInv
      have h2 : 0 ≤ log (1 + 1 / gamma) := log_nonneg
          (by linarith only [one_div_pos.mpr hgamma, hgamma])
      linarith only [h1, h2]
    have hA : 10000000 * (1 : ℝ) ≤ 10000000 * (K + 1) *
        (u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u + 1) := by nlinarith only [hK, hfac1]
    nlinarith only [hraw, hA, hfac2, hKD]
  have hmaxEq : max (max C0 Cdsm) 1 = max (max C0 1) Cdsm := by
    rw [max_assoc, max_eq_left hCdsm1, max_assoc, max_eq_right hCdsm1]
  have hle1 : log (max (max C0 Cdsm) 1) ≤ 10000000 * (K + 1) *
      (u ^ 3 / g + 5 * (1 / g) ^ (1 / 4 : ℝ) * u + 1) *
      (1 + KD + log (1 / g) + log (1 + 1 / gamma)) := by
    rw [hmaxEq]
    rcases le_total (max C0 1) Cdsm with h | h
    · rw [max_eq_right h]; exact hlogCdsm
    · rw [max_eq_left h]; exact hlogC0
  exact hle1.trans ((interleaved_log_coefficient_bound_le U0 u gamma g K KD CK
    hU0 hu huU hg hg1 hgGamma hloggU hK hKD hCK hcount).trans (by
    rw [← hCcoeff]
    apply div_le_div_of_nonneg_right _ (sq_nonneg g)
    exact mul_le_mul_of_nonneg_right (le_max_right Cdegree Ccoeff) (by positivity)))

private theorem exists_sampleOnce_effective_length_polynomial_bounds
    (Cscale Ktree Kfinal : ℝ) (hCscale : 21 ≤ Cscale) (hKtree : 0 < Ktree) (hKfinal : 0 < Kfinal) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧ ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      log (max C 1) ≤ Cdeg *
        (1 + log (max q 50 : ℕ) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + log (max q 50 : ℕ) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
      ∀ (L Leff r D s M : ℕ) (A beta : ℝ),
        L ≤ Leff → 1 ≤ r → 4 ≤ D → 2 ≤ s → M ≤ D * s ^ 2 →
        gamma ≤ A → A ≤ (L : ℝ) + 1 → 0 < beta → beta < 1 →
        1 / beta ≤ ((Leff : ℝ) + 1) ^ 2 →
        let g := min gamma 1; let m := max q 50
        let w := 1 + log (r : ℝ) + log (1 / beta)
        let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + w)
        log (D : ℝ) ≤ 44 * (Cscale + 1) * (14 + 2 * log (Cscale + 1)) *
          (v ^ 7 / g + sqrt w * v ^ 4 / sqrt g) →
        (s : ℝ) ≤ 4097 * (r : ℝ) * (log (D : ℝ) + w) →
        let Z0 := ((Leff : ℝ) + 1) * ((r : ℝ) + 1)
        ((D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly) ∧
        let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
        let c := gamma / A; let u := 1 + log (q : ℝ) + log (1 / g)
        let btree := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / tau)
        ∀ (Btree : ℕ), 1 ≤ Btree →
          log (Btree : ℝ) ≤ Ktree *
            (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * btree ^ (3 / 4 : ℝ) * u) * (1 + log btree) →
        ∀ (eta rhoTarget : ℝ), 0 < eta → eta * gamma / (2 * A + eta * gamma) ≤ rhoTarget →
          rhoTarget ≤ 1 →
          let epsilonFinal := c ^ 2 * rhoTarget / 32768
          let bfinal := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
          ∀ (Bfinal : ℕ), 1 ≤ Bfinal →
            log (Bfinal : ℝ) ≤ Kfinal *
              (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) * (1 + log bfinal) →
          let Dcommon := max (r ^ 2 * Btree * Nat.ceil (1 / a)) (r ^ 2 * Bfinal)
          let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rhoTarget))
          let Bout : ℕ := 1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2
          (Bout : ℝ) ≤ C * (Z0 * (1 + 1 / eta)) ^ kPoly := by
  let Alog := 44 * (Cscale + 1) * (14 + 2 * log (Cscale + 1))
  let CK := Alog * (18 ^ 7 + 18 ^ 4)
  let K := max Ktree Kfinal
  let Cdegree := 10 * (24 * (2 * CK + 1) + 21) * (6 * K + 1) + 60 * (2 * CK + 1) + 43
  let Ccoeff := 70000000 * (K + 1) * (CK + 4)
  have hlogC : 0 ≤ log (Cscale + 1) := log_nonneg (by linarith only [hCscale])
  have hAlog : 0 ≤ Alog := by dsimp only [Alog]; positivity
  have hCK : 0 ≤ CK := by dsimp only [CK]; positivity
  have hK : 0 ≤ K := hKtree.le.trans (le_max_left Ktree Kfinal)
  have hCdegree : 0 < Cdegree := by dsimp only [Cdegree]; positivity
  refine ⟨max Cdegree Ccoeff, hCdegree.trans_le (le_max_left _ _), ?_⟩
  intro q gamma hgamma
  let g := min gamma 1; let m := max q 50
  let u := 1 + log (q : ℝ) + log (1 / g)
  let U0 := 1 + log (m : ℝ) + log (1 / g)
  let KD := Alog * ((U0 + 17) ^ 7 / g + (U0 + 17) ^ 4 / sqrt g)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hgInv : 1 ≤ 1 / g := (le_div_iff₀ hg).mpr (by simpa using hg1)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [log_natCast_nonneg q, log_nonneg hgInv,
      hgInv]
  have hU0 : 1 ≤ U0 := by dsimp only [U0]; linarith only [log_natCast_nonneg m, log_nonneg hgInv,
      hgInv]
  have hKD : 0 ≤ KD := by dsimp only [KD]; positivity
  have huU : u ≤ U0 := by
    have hqm : log (q : ℝ) ≤ log (m : ℝ) := by
      by_cases hq : q = 0
      · simpa only [hq, Nat.cast_zero, log_zero] using log_natCast_nonneg m
      · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq)
          (by exact_mod_cast Nat.le_max_left q 50)
    dsimp only [u, U0]; linarith only [hqm]
  have hcount : KD ≤ CK * U0 ^ 7 / g := interleaved_count_coefficient_le Alog U0 g hAlog hU0 hg hg1
  obtain ⟨C0, hC0, hlogC0, kPoly, hkPoly, hpoly⟩ :=
    exists_interleaved_output_polynomial_bound_with_constants
      gamma g u Ktree Kfinal KD hgamma hg hg1 hu hKtree.le hKfinal.le hKD
  let Cdsm := exp KD * (8194 * (KD + 1)) ^ 2
  let C := max C0 Cdsm
  have hC : 0 < C := lt_max_of_lt_left hC0
  have hloggU : log (1 / g) ≤ U0 := by dsimp only [U0]; linarith only [log_natCast_nonneg m]
  have hlogMaxC : log (max C 1) ≤ max Cdegree Ccoeff * U0 ^ 10 / g ^ 2 :=
    sampleOnce_log_max_bound hgamma hg hg1 (min_le_left gamma 1) hu hU0 huU hloggU
      hK hKD hCK hcount rfl hlogC0
  have hkBound : (kPoly : ℝ) ≤ max Cdegree Ccoeff * U0 ^ 10 / g ^ 2 := by
    rw [hkPoly]
    exact (interleaved_output_polynomial_degree_le U0 u g K KD CK hU0 hu huU hg hg1
      hK hKD hCK hcount).trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg g)
      exact mul_le_mul_of_nonneg_right (le_max_left Cdegree Ccoeff) (by positivity))
  have hp4k : Nat.ceil (2 * KD) + 4 ≤ kPoly := by
    rw [hkPoly]; dsimp only [interleavedOutputPolynomialDegree]; omega
  refine ⟨C, hC, hlogMaxC, kPoly, hkBound, ?_⟩
  clear hlogMaxC hkBound hcount hlogC0 hloggU hCdegree hCK hK hlogC huU hkPoly
  intro L Leff r D s M A beta hLLeff hr hD4 hs2 hMle hgammaA hAL hbeta hbeta1 hbetaLeff
    _ _ w v hlogD hsUpper Z0
  have hw : 1 ≤ w := by
    dsimp only [w]
    linarith only [log_natCast_nonneg r, log_nonneg ((one_le_div hbeta).mpr hbeta1.le), hbeta,
      hbeta1]
  have hlogD_w : log (D : ℝ) ≤ KD * w :=
    interleaved_log_bound_le_linear Alog g U0 w (log (D : ℝ)) hAlog hg hU0 hw hlogD
  obtain ⟨hlogD_w', hsUpper_w', hDbound, hSbound, hMbound⟩ := sampleOnce_dsm_polynomial_bounds
    hKD hC0 rfl hp4k hr hD4 hs2 hMle hbeta hbetaLeff hlogD_w hsUpper
  refine ⟨⟨hDbound, hSbound, hMbound⟩, ?_⟩
  intro a tau c _ btree Btree hBtree hlogBtree eta rhoTarget heta hrhoGe hrho1
    epsilonFinal bfinal Bfinal hBfinal hlogBfinal Dcommon Nfinal Bout
  let aOld := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
  let tauOld := aOld ^ 2 / 1048576
  let rhoOld := eta * gamma / (2 * A + eta * gamma)
  let epsOld := c ^ 2 * rhoOld / 32768
  let btreeOld := 16 + log (1 / g) + log (32 * (r : ℝ) * ((Leff : ℝ) + 1) / tauOld)
  let brefOld := 16 + log (1 / g) + log (32 * (r : ℝ) * ((Leff : ℝ) + 1) / epsOld)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hLLeffR : (L : ℝ) + 1 ≤ (Leff : ℝ) + 1 := by
    have : (L : ℝ) ≤ (Leff : ℝ) := by exact_mod_cast hLLeff
    linarith only [this]
  have hDR : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have haOld0 : 0 < aOld := by dsimp only [aOld]; positivity
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have htau0 : 0 < tau := by dsimp only [tau]; positivity
  have htauOld0 : 0 < tauOld := by dsimp only [tauOld]; positivity
  have hmonoPow : (D : ℝ) ^ 2 * (s : ℝ) ^ 3 ≤ (D : ℝ) ^ 12 * (s : ℝ) ^ 5 :=
    mul_le_mul (pow_le_pow_right₀ (by linarith only [hDR]) (by decide))
      (pow_le_pow_right₀ (by linarith only [hsR]) (by decide)) (by positivity) (by positivity)
  have haOldLe : aOld ≤ a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hmonoPow])
  have htauOldLe : tauOld ≤ tau :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ haOld0.le haOldLe 2) (by norm_num)
  have hA0 : 0 < A := hgamma.trans_le hgammaA
  have hc0 : 0 < c := div_pos hgamma hA0
  have hc1 : c ≤ 1 := (div_le_one hA0).mpr hgammaA
  have hrhoOld0 : 0 < rhoOld := div_pos (mul_pos heta hgamma) (by positivity)
  have hrhoTarget0 : 0 < rhoTarget := hrhoOld0.trans_le hrhoGe
  have hepsOld0 : 0 < epsOld := by dsimp only [epsOld]; positivity
  have hepsTarget0 : 0 < epsilonFinal := by dsimp only [epsilonFinal]; positivity
  have hepsOldLe : epsOld ≤ epsilonFinal :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrhoGe (sq_nonneg c)) (by norm_num)
  have htauLe1 : tau ≤ 1 := by
    have hDs : (1 : ℝ) ≤ (D : ℝ) ^ 2 * (s : ℝ) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hDR]))
        (one_le_pow₀ (by linarith only [hsR]))
    have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hDs])
    dsimp only [tau]; nlinarith only [ha0, ha1]
  have hepsTargetLe1 : epsilonFinal ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := by linarith only [hc0, hc1, mul_nonneg hc0.le (sub_nonneg.2 hc1)]
    dsimp only [epsilonFinal]; nlinarith only [hc2, hrhoTarget0, hrho1]
  have hbtree1 : 1 ≤ btree := by
    have harg : 1 ≤ 32 * (r : ℝ) * ((L : ℝ) + 1) / tau := (one_le_div htau0).mpr (by
      have : (1 : ℝ) ≤ (r : ℝ) * ((L : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hrR hL1
      linarith only [htauLe1, this])
    dsimp only [btree]; linarith only [log_nonneg hgInv, log_nonneg harg, hgInv, hbeta, hbeta1,
        harg]
  have hbfinal1 : 1 ≤ bfinal := by
    have harg : 1 ≤ 32 * (r : ℝ) * ((L : ℝ) + 1) / epsilonFinal := (one_le_div hepsTarget0).mpr (by
      have : (1 : ℝ) ≤ (r : ℝ) * ((L : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hrR hL1
      linarith only [hepsTargetLe1, this])
    dsimp only [bfinal]; linarith only [log_nonneg hgInv, log_nonneg harg, hgInv, hbeta, hbeta1,
        harg]
  have hbtreeLe : btree ≤ btreeOld := by
    dsimp only [btree, btreeOld]
    have hdiv : 32 * (r : ℝ) * ((L : ℝ) + 1) / tau ≤ 32 * (r : ℝ) * ((Leff : ℝ) + 1) / tauOld :=
      div_le_div₀ (by positivity) (by gcongr) htauOld0 htauOldLe
    linarith only [log_le_log (by positivity) hdiv, hr, hD4, hs2, hdiv]
  have hbfinalLe : bfinal ≤ brefOld := by
    dsimp only [bfinal, brefOld]
    have hdiv : 32 * (r : ℝ) * ((L : ℝ) + 1) / epsilonFinal ≤
        32 * (r : ℝ) * ((Leff : ℝ) + 1) / epsOld :=
      div_le_div₀ (by positivity) (by gcongr) hepsOld0 hepsOldLe
    linarith only [log_le_log (by positivity) hdiv, hgamma, hr, hA0, hrhoTarget0, hdiv]
  have hboundOld := hpoly Leff r D s A eta hr (by omega) (by omega) hgammaA (hAL.trans hLLeffR)
    heta hlogD_w' hsUpper_w' Btree Bfinal hBtree hBfinal
    (hlogBtree.trans (sampleOnce_ref_profile_mono hg hu hKtree.le hbtree1 hbtreeLe))
    (hlogBfinal.trans (sampleOnce_ref_profile_mono hg hu hKfinal.le hbfinal1 hbfinalLe))
  have hcommonLe : Dcommon ≤ max (r ^ 2 * Btree * Nat.ceil (1 / aOld)) (r ^ 2 * Bfinal) :=
    max_le_max_right _
      (Nat.mul_le_mul_left _ (Nat.ceil_mono (one_div_le_one_div_of_le haOld0 haOldLe)))
  have hNfinalLe : Nfinal ≤ Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rhoOld)) :=
    Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hrhoOld0)
      (mul_le_mul_of_nonneg_left hrhoGe hc0.le))
  have hMcount : M ≤ D ^ 6 * s ^ 3 := hMle.trans (Nat.mul_le_mul
    (Nat.le_self_pow (by decide : 6 ≠ 0) D) (Nat.pow_le_pow_right (by omega) (by decide)))
  have hBoutLe : (Bout : ℝ) ≤ ((1000000 *
      (max (r ^ 2 * Btree * Nat.ceil (1 / aOld)) (r ^ 2 * Bfinal) *
        Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rhoOld))) ^ 2 * (Leff + 1) *
      (D ^ 6 * s ^ 3) ^ 2 : ℕ) : ℝ) :=
    nat_bout_mono hcommonLe hNfinalLe (Nat.add_le_add_right hLLeff 1) hMcount
  exact (hBoutLe.trans hboundOld).trans
    (mul_le_mul_of_nonneg_right (le_max_left C0 Cdsm) (by positivity))

/-- Uniform polynomial bounds on the single-base sample-once parameters `(D, s, M)` and final
output bond `1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2`, with universal
`Cdeg * (1 + log (max q 50) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2` control on both
`log (max C 1)` and `kPoly`. Covers both arbitrary `beta ∈ (0, 1)` (with factor
`2 + sqrt (1 / beta)`) and the inverse-square failure regime (`(L + 1)⁻¹ ^ 2 ≤ beta`, without
any `beta` factor), and applies to any target projection accuracy
`rhoTarget ∈ [eta * gamma / (2 * A + eta * gamma), 1]`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and Theorem
`t:alg1`, lines 1777–1817. -/
theorem exists_interleaved_single_base_output_polynomial_bound_with_constants
    (Cscale Ktree Kfinal : ℝ) (hCscale : 21 ≤ Cscale) (hKtree : 0 < Ktree) (hKfinal : 0 < Kfinal) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧ ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      log (max C 1) ≤ Cdeg *
        (1 + log (max q 50 : ℕ) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + log (max q 50 : ℕ) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
      ∀ (L r D s M : ℕ) (A beta : ℝ),
        1 ≤ r → 4 ≤ D → 2 ≤ s → M ≤ D * s ^ 2 →
        gamma ≤ A → A ≤ (L : ℝ) + 1 → 0 < beta → beta < 1 →
        let g := min gamma 1; let m := max q 50
        let w := 1 + log (r : ℝ) + log (1 / beta)
        let v := 1 + log (m : ℝ) + log (1 / g) + log (1 + w)
        log (D : ℝ) ≤ 44 * (Cscale + 1) * (14 + 2 * log (Cscale + 1)) *
          (v ^ 7 / g + sqrt w * v ^ 4 / sqrt g) →
        (s : ℝ) ≤ 4097 * (r : ℝ) * (log (D : ℝ) + w) →
        let Z0 := ((L : ℝ) + 1) * ((r : ℝ) + 1)
        let Z0beta := Z0 * (2 + sqrt (1 / beta))
        ((D : ℝ) ≤ C * Z0beta ^ kPoly ∧ (s : ℝ) ≤ C * Z0beta ^ kPoly ∧
          (M : ℝ) ≤ C * Z0beta ^ kPoly) ∧
        (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta →
          (D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly) ∧
        let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
        let c := gamma / A; let u := 1 + log (q : ℝ) + log (1 / g)
        let btree := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / tau)
        ∀ (Btree : ℕ), 1 ≤ Btree →
          log (Btree : ℝ) ≤ Ktree *
            (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * btree ^ (3 / 4 : ℝ) * u) * (1 + log btree) →
        ∀ (eta rhoTarget : ℝ), 0 < eta → eta * gamma / (2 * A + eta * gamma) ≤ rhoTarget →
          rhoTarget ≤ 1 →
          let epsilonFinal := c ^ 2 * rhoTarget / 32768
          let bfinal := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
          ∀ (Bfinal : ℕ), 1 ≤ Bfinal →
            log (Bfinal : ℝ) ≤ Kfinal *
              (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) * (1 + log bfinal) →
          let Dcommon := max (r ^ 2 * Btree * Nat.ceil (1 / a)) (r ^ 2 * Bfinal)
          let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rhoTarget))
          let Bout : ℕ := 1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2
          (Bout : ℝ) ≤ C * (Z0 * (1 + 1 / eta) * (2 + sqrt (1 / beta))) ^ kPoly ∧
          (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta → (Bout : ℝ) ≤ C * (Z0 * (1 + 1 / eta)) ^ kPoly) := by
  obtain ⟨Cdeg, hCdeg, hmain⟩ :=
    exists_sampleOnce_effective_length_polynomial_bounds Cscale Ktree Kfinal hCscale hKtree hKfinal
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro q gamma hgamma
  obtain ⟨C, hC, hlogC, kPoly, hkPoly, hEff⟩ := hmain q gamma hgamma
  refine ⟨C, hC, hlogC, kPoly, hkPoly, ?_⟩
  intro L r D s M A beta hr hD4 hs2 hMle hgammaA hAL hbeta hbeta1 _ _ _ _ hlogD hsUpper Z0 Z0beta
  obtain ⟨hLLeff, hbetaLeff, hLeffUpper⟩ := effective_length_for_failure L hbeta
  obtain ⟨⟨hDleff, hSleff, hMleff⟩, hBoutLeff⟩ :=
    hEff L (max L (Nat.ceil (sqrt (1 / beta)))) r D s M A beta hLLeff hr hD4 hs2 hMle hgammaA hAL
      hbeta hbeta1 hbetaLeff hlogD hsUpper
  have hRegA (hreg : ((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta) :=
    hEff L L r D s M A beta le_rfl hr hD4 hs2 hMle hgammaA hAL hbeta hbeta1
      (by
        rw [one_div]
        have hpos : 0 < ((L : ℝ) + 1)⁻¹ ^ 2 := by positivity
        simpa only [inv_pow, inv_inv] using inv_anti₀ hpos hreg)
      hlogD hsUpper
  have hZ0Le : (((max L (Nat.ceil (sqrt (1 / beta))) : ℕ) : ℝ) + 1) * ((r : ℝ) + 1) ≤ Z0beta := by
    calc
      (((max L (Nat.ceil (sqrt (1 / beta))) : ℕ) : ℝ) + 1) * ((r : ℝ) + 1) ≤
          ((L : ℝ) + 1) * (2 + sqrt (1 / beta)) * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hLeffUpper (by positivity)
      _ = ((L : ℝ) + 1) * ((r : ℝ) + 1) * (2 + sqrt (1 / beta)) := mul_right_comm _ _ _
  have hpowZ0 : ((((max L (Nat.ceil (sqrt (1 / beta))) : ℕ) : ℝ) + 1) * ((r : ℝ) + 1)) ^ kPoly ≤
      Z0beta ^ kPoly := pow_le_pow_left₀ (by positivity) hZ0Le kPoly
  refine ⟨⟨hDleff.trans (mul_le_mul_of_nonneg_left hpowZ0 hC.le),
    hSleff.trans (mul_le_mul_of_nonneg_left hpowZ0 hC.le),
    hMleff.trans (mul_le_mul_of_nonneg_left hpowZ0 hC.le)⟩, fun hreg ↦ (hRegA hreg).1, ?_⟩
  intro _ _ _ _ _ Btree hBtree hlogBtree eta rhoTarget heta hrhoGe hrho1
    _ _ Bfinal hBfinal hlogBfinal _ _ _
  have hZetaLe : (((max L (Nat.ceil (sqrt (1 / beta))) : ℕ) : ℝ) + 1) * ((r : ℝ) + 1) *
      (1 + 1 / eta) ≤ Z0 * (1 + 1 / eta) * (2 + sqrt (1 / beta)) := by
    calc
      (((max L (Nat.ceil (sqrt (1 / beta))) : ℕ) : ℝ) + 1) * ((r : ℝ) + 1) * (1 + 1 / eta) ≤
          Z0beta * (1 + 1 / eta) := mul_le_mul_of_nonneg_right hZ0Le (by positivity)
      _ = Z0 * (1 + 1 / eta) * (2 + sqrt (1 / beta)) := mul_right_comm _ _ _
  exact ⟨(hBoutLeff Btree hBtree hlogBtree eta rhoTarget heta hrhoGe hrho1
      Bfinal hBfinal hlogBfinal).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZetaLe kPoly) hC.le),
    fun hreg ↦ (hRegA hreg).2 Btree hBtree hlogBtree eta rhoTarget heta hrhoGe hrho1
      Bfinal hBfinal hlogBfinal⟩

end Real
