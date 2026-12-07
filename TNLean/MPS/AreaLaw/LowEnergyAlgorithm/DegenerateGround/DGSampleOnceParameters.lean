/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.InterleavedFilterParameters
import QICLean.ManyBody.Subspace.Sampling.SampleOnceMergePrime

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

namespace Real

private theorem log_800000_le : log (800000 : ℝ) ≤ 20 := by
  have hlog2 : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    log (800000 : ℝ) ≤ log ((2 : ℝ) ^ 20) := log_le_log (by norm_num) (by norm_num)
    _ = 20 * log 2 := log_pow 2 20
    _ ≤ 20 := by linarith only [hlog2]

private theorem single_base_fourth_power_bound (T0 g e B w t P : ℝ)
    (hT0 : 0 ≤ T0) (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hP : 0 ≤ P) (hwidth : t ≤ T0 * (e * B + w)) (hdegree : P ≤ 72 * e * B)
    (hfirst : 100000 * T0 * B ^ 3 ≤ g * e)
    (hsecond : 100000 * T0 * w * B ^ 2 ≤ g * e ^ 2) :
    7 * t * P ^ 2 ≤ (4 * g / 5) * e ^ 4 := by
  have hPsq := pow_le_pow_left₀ hP hdegree 2
  have hproduct := mul_le_mul hwidth hPsq (sq_nonneg P) (by positivity)
  have hbound : 7 * t * P ^ 2 ≤ 36288 * T0 * (e ^ 3 * B ^ 3 + w * e ^ 2 * B ^ 2) := by
    calc
      7 * t * P ^ 2 = 7 * (t * P ^ 2) := by ring
      _ ≤ 7 * (T0 * (e * B + w) * (72 * e * B) ^ 2) :=
        mul_le_mul_of_nonneg_left hproduct (by norm_num)
      _ = 36288 * T0 * (e ^ 3 * B ^ 3 + w * e ^ 2 * B ^ 2) := by ring
  have hfirstMul := mul_le_mul_of_nonneg_right hfirst (pow_nonneg he 3)
  have hsecondMul := mul_le_mul_of_nonneg_right hsecond (sq_nonneg e)
  have hsum : 100000 * T0 * (e ^ 3 * B ^ 3 + w * e ^ 2 * B ^ 2) ≤ 2 * g * e ^ 4 := by
    nlinarith only [hfirstMul, hsecondMul]
  nlinarith only [hbound, hsum, mul_nonneg hg (pow_nonneg he 4)]

private theorem single_base_chebyshev_tradeoff (Dinner : ℕ) (x : ℝ)
    (hD : 0 < (Dinner : ℝ)) (hx : 3 * log (Dinner : ℝ) + log 800000 / 4 ≤ x) :
    (Dinner : ℝ) ^ 12 * (2 * exp (-2 * x)) ^ 2 ≤ 1 / 200000 := by
  have hproduct : 0 < (Dinner : ℝ) ^ 12 * (2 * exp (-2 * x)) ^ 2 := by positivity
  apply (log_le_log_iff hproduct (by norm_num : (0 : ℝ) < 1 / 200000)).mp
  rw [log_mul (pow_ne_zero 12 hD.ne')
      (pow_ne_zero 2 (mul_ne_zero (by norm_num) (exp_ne_zero _))),
    log_pow, log_pow,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (exp_ne_zero _), log_exp,
    log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (200000 : ℝ) ≠ 0), log_one]
  have hconstant : log (800000 : ℝ) = 2 * log 2 + log 200000 := by
    calc
      log (800000 : ℝ) = log ((2 : ℝ) ^ 2 * 200000) := by norm_num
      _ = log ((2 : ℝ) ^ 2) + log 200000 := log_mul (by norm_num) (by norm_num)
      _ = 2 * log 2 + log 200000 := by rw [log_pow]; norm_num
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hx, hconstant]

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
    nlinarith only [hprod]
  have haLe : a ≤ 3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) := by
    dsimp only [a]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [hD2kR]
  have haSq : a ^ 2 ≤ 1 / 10000 := by nlinarith only [ha, ha1]
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have htauSmall : tau ≤ 1 / 10000 := by dsimp only [tau]; linarith only [haSq]
  have heps1 : 200 * tau ≤ 1 := by dsimp only [tau]; linarith only [haSq]
  have htauRef : 4 * tau ≤ a ^ 2 / 16384 := by dsimp only [tau]; nlinarith [sq_nonneg a]
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hlog2up : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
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
  change log (s : ℝ) ≤ 13 * (log (D : ℝ) + w) at hsLog
  change 4 * log (D : ℝ) ≤ log (1 / tau) at htauLo
  change log (1 / tau) ≤ 28 + 4 * log (D : ℝ) + 6 * log (s : ℝ) at htauHi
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
    nlinarith only [htlower, hlogDinner0, log_800000_le]
  have hEB : 1 ≤ (ell : ℝ) * B := one_le_mul_of_one_le_of_one_le (by linarith only [hellR]) hB
  have hinnerUp : 1 + log (1 / g) + log (1 / tau) ≤ 4000 * ((ell : ℝ) * B + w) := by
    nlinarith only [htauHi, hsLog, hgapLog, hlogDEq, hEB, hw]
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
    nlinarith only [hlogDinnerEq, hEB, log_800000_le]
  have hK : 1 ≤ 100000 * T0 := by dsimp only [T0]; linarith only [hCtail]
  obtain ⟨hfirst, hsecond⟩ := interleaved_filter_scale_dominates_width
    (100000 * T0) C m g w hK hC habsorb hm hg hg1 hw
  change 100000 * T0 * B ^ 3 ≤ g * (ell : ℝ) at hfirst
  change 100000 * T0 * w * B ^ 2 ≤ g * (ell : ℝ) ^ 2 at hsecond
  have hT0 : 0 ≤ T0 := by dsimp only [T0]; linarith only [hCtail]
  have hfourth := single_base_fourth_power_bound T0 g ell B w t P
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
  have hproduct := single_base_chebyshev_tradeoff Dinner
    ((ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)) hDinner0 hexponent
  apply (le_div_iff₀ (pow_pos hD0 6)).mpr
  rw [mul_comm, hDpow]
  have harg := (mul_assoc (-2 : ℝ) ((ell : ℝ) ^ 2) (sqrt ((4 * g / 5) / R))).symm
  simpa only [harg] using hproduct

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
  have hleaf : ∀ q : ℕ, q ≤ m → q ^ (4 * ell) ≤ D ∧ D ≤ M := by
    intro q hqm
    have hbase : 1 ≤ m * ell ^ 2 := by
      have hsq : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
      nlinarith only [hm, hsq]
    have hqDinner : q ^ (4 * ell) ≤ Dinner := by
      calc
        q ^ (4 * ell) ≤ m ^ (4 * ell) := Nat.pow_le_pow_left hqm (4 * ell)
        _ ≤ (m * ell ^ 2) ^ (4 * ell) :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m (by positivity)) (4 * ell)
        _ ≤ (m * ell ^ 2) ^ (22 * ell) := Nat.pow_le_pow_right hbase (by omega)
    have hDinnerD : Dinner ≤ D := by dsimp only [D]; nlinarith only [hDinner]
    have hDM : D ≤ M := by
      calc
        D = D ^ 1 * 1 := by ring
        _ ≤ D ^ k * s := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk1) (by omega)
    exact ⟨hqDinner.trans hDinnerD, hDM⟩
  exact ⟨hell, hDinner, hD, hs2, hsUpper, hk1, hBk, hDkUpper, hMUpper,
    ha, ha1, haLe, htau, htauSmall, htauRef,
    mul_pos (by norm_num : (0 : ℝ) < 200) htau, heps1, ht21, htailEpsilon,
    hDeltaEq, hDeltaLe, hlogD, hleaf, hfilter⟩

end Real
