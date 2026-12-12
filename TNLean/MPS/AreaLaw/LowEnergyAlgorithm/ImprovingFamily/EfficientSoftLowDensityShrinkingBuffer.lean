/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityUnboundedBand
import QICLean.Analysis.Parameter.SoftFamilyCalibration

/-!
# Shrinking-buffer efficient soft improving family with quasi-polynomial bounds

For fixed local dimension `q ≥ 2`, window parameter `μ > 0`, and any declared band ceiling
`η_max ≥ 0`, setting the shrinking buffer `w(N) = min 1 (μ / (3 log (N + 2)))` gives
`3 w(N) ≤ μ / log (N + 2)` (with equality whenever `μ ≤ 3 log (N + 2)`). Combining the
quartic inverse-width scale `Real.exists_soft_family_scale_half_sq` with `softBandScale η_max`
yields a natural scale `u(N) ≤ C_u (log (N + 2))⁴` for every chain length `N`, with `C_u`
independent of `N`. The calibrated efficient soft low-density family then satisfies explicit
quasi-polynomial bounds on the family count `D(N) ≤ exp (C_D (log (N + 2))³³)` and member
matrix product operator bond `((bond(N) + 2) ^ k(N) : ℝ) ≤ exp (C_B (log (N + 2))¹⁰⁴)`, and
a polylogarithmic bound `‖Ghat‖ ≤ C_M (log (N + 2))⁴¹`, together with `1 / 200` closeness on
both windows and `D(N)¹² Δ ≤ 10⁻⁵` for every band width `3 w(N) ≤ η ≤ η_max`.

This lifts the fixed-buffer restriction in the calibrated efficient low-density family
supporting ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437.

**Scope restriction (exponents, energy estimate, and running time):** the calibration uses
the scale `u(N) = O((log (N + 2))⁴)` with `ℓ = u⁸`, `m = u¹⁰`, `k = u¹⁶` rather than the
source's fourth-order truncation `t' = 4`, so the proved quasi-polynomial exponents (`33` for
`log D`, `104` for the logarithm of the member bond, and `41` for `‖Ghat‖`) are coarser than
the source's `e^{\tilde O(\log^3 n)}` and `\tilde O(\log(n)/\mu)` claims; the lower band
bound `3 w(N) ≤ η` is retained, and the energy estimate within `1 / 2` and the running
time remain open. See `docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.
-/

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- The shrinking buffer `w(N) = min 1 (μ / (3 log (N + 2)))` matching the `μ / log n` window
shift of ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def shrinkingBuffer (mu : ℝ) (N : ℕ) : ℝ :=
  min 1 (mu / (3 * Real.log ((N : ℝ) + 2)))

private lemma half_le_log_add_two (N : ℕ) : (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
  (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) N]))

private lemma pow_le_two_pow_mul_pow {L : ℝ} (hL : 1 / 2 ≤ L) {a b : ℕ} (hab : a ≤ b) :
    L ^ a ≤ (2 : ℝ) ^ (b - a) * L ^ b := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b - a) * L ^ (b - a) := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith only [hL])
  calc L ^ a = 1 * L ^ a := (one_mul _).symm
    _ ≤ ((2 : ℝ) ^ (b - a) * L ^ (b - a)) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith only [hL]) a)
    _ = (2 : ℝ) ^ (b - a) * L ^ (b - a + a) := by rw [mul_assoc, ← pow_add]
    _ = (2 : ℝ) ^ (b - a) * L ^ b := by rw [Nat.sub_add_cancel hab]

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith only [Real.log_le_sub_one_of_pos hx]

private lemma half_mul_le_log_one_add {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith only [hx0]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at h
  have hfrac : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀' h1x]
    nlinarith only [hx0, hx1]
  linarith only [h, hfrac]

private lemma log_soft_count_le {q u : ℕ} (hq : 2 ≤ q) (hu : 2 ≤ u) :
    let ell := u ^ 8
    let m := u ^ 10
    let k := u ^ 16
    let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    1 ≤ (Dc : ℝ) ∧
      Real.log (Dc : ℝ) ≤
        (u : ℝ) ^ 8 * (Real.log 2 + 40 * Real.log (q : ℝ) + 666 * Real.log (u : ℝ)) := by
  intro ell m k Dc
  have hu1 : 1 ≤ u := by omega
  have hv : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hv0 : (0 : ℝ) < (u : ℝ) := zero_lt_one.trans_le hv
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hqR
  have hdiv : u ^ 16 / u ^ 8 = u ^ 8 := by
    rw [show u ^ 16 = u ^ 8 * u ^ 8 by ring, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
  have hDformula : (Dc : ℝ) =
      ((u : ℝ) ^ 26 + 1) * ((q : ℝ) * (u : ℝ) ^ 16) ^ (40 * u ^ 8) := by
    dsimp only [Dc, m, k, ell]
    rw [show u ^ 10 * u ^ 16 = u ^ 26 by ring, hdiv,
      show 36 * u ^ 8 + 4 * u ^ 8 = 40 * u ^ 8 by ring]
    push_cast; rfl
  have hD1 : 1 ≤ (Dc : ℝ) := by
    rw [hDformula]
    exact one_le_mul_of_one_le_of_one_le
      (by nlinarith only [one_le_pow₀ hv (n := 26)])
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hqR (one_le_pow₀ hv)))
  refine ⟨hD1, ?_⟩
  have hfirst : Real.log ((u : ℝ) ^ 26 + 1) ≤ Real.log 2 + 26 * Real.log (u : ℝ) := by
    calc Real.log ((u : ℝ) ^ 26 + 1)
        ≤ Real.log (2 * (u : ℝ) ^ 26) :=
          Real.log_le_log (by positivity) (by nlinarith only [one_le_pow₀ hv (n := 26)])
      _ = Real.log 2 + 26 * Real.log (u : ℝ) := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hv0.ne'), Real.log_pow]
          norm_num
  have hlogD : Real.log (Dc : ℝ) = Real.log ((u : ℝ) ^ 26 + 1) +
      40 * (u : ℝ) ^ 8 * (Real.log (q : ℝ) + 16 * Real.log (u : ℝ)) := by
    rw [hDformula, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hq0.ne' (pow_ne_zero _ hv0.ne'), Real.log_pow]
    push_cast; ring
  rw [hlogD]
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogv : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hv
  have hextend := mul_le_mul_of_nonneg_right (one_le_pow₀ hv (n := 8))
    (by positivity : 0 ≤ Real.log 2 + 26 * Real.log (u : ℝ))
  nlinarith only [hfirst, hextend]

/-- Positivity, unit ceiling, window-shift bound, exact asymptotic window width, and linear
inverse-buffer bound for `shrinkingBuffer mu N`. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
theorem shrinkingBuffer_bounds {mu : ℝ} (hmu : 0 < mu) (N : ℕ) :
    0 < shrinkingBuffer mu N ∧ shrinkingBuffer mu N ≤ 1 ∧
      3 * shrinkingBuffer mu N ≤ mu / Real.log ((N : ℝ) + 2) ∧
      (mu ≤ 3 * Real.log ((N : ℝ) + 2) →
        3 * shrinkingBuffer mu N = mu / Real.log ((N : ℝ) + 2)) ∧
      1 + (shrinkingBuffer mu N)⁻¹ ≤ (4 + 3 / mu) * Real.log ((N : ℝ) + 2) := by
  set L := Real.log ((N : ℝ) + 2)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_add_two N
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨lt_min zero_lt_one (div_pos hmu (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have hmul : 3 * shrinkingBuffer mu N ≤ 3 * (mu / (3 * L)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hsimp : 3 * (mu / (3 * L)) = mu / L := by field_simp [hL0.ne']
    linarith only [hmul, hsimp]
  · intro hle
    have heq : shrinkingBuffer mu N = mu / (3 * L) :=
      min_eq_right ((div_le_one (by positivity)).mpr hle)
    rw [heq]; field_simp [hL0.ne']
  · rcases min_choice 1 (mu / (3 * L)) with h | h
    · change 1 + (min 1 (mu / (3 * L)))⁻¹ ≤ (4 + 3 / mu) * L
      rw [h, inv_one]
      have hpos : 0 ≤ (3 / mu) * L := by positivity
      nlinarith only [hL, hpos]
    · change 1 + (min 1 (mu / (3 * L)))⁻¹ ≤ (4 + 3 / mu) * L
      rw [h, inv_div, show 3 * L / mu = (3 / mu) * L by ring]
      linarith only [hL]

/-- For fixed `q ≥ 2`, `μ > 0`, and declared band ceiling `η_max ≥ 0`, one constant `C_u ≥ 1`
preceding the chain length gives, for every `N`, a natural scale `u ≥ 2` above both the
soft-family threshold at `w(N)² / 2` and `softBandScale η_max` with
`u ≤ C_u (log (N + 2))⁴`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_shrinking_buffer_scale (q : ℕ) (hq : 2 ≤ q)
    (mu : ℝ) (hmu : 0 < mu) (etaMax : ℝ) (_hetaMax : 0 ≤ etaMax) :
    ∃ C_u : ℝ, 1 ≤ C_u ∧ ∀ N : ℕ, ∃ u : ℕ, 2 ≤ u ∧
      Real.softFamilyThreshold q ((shrinkingBuffer mu N) ^ 2 / 2) 24 10 10 ≤ (u : ℝ) ∧
      softBandScale etaMax ≤ u ∧ (u : ℝ) ≤ C_u * (Real.log ((N : ℝ) + 2)) ^ 4 := by
  let Kq : ℝ := (64 * (5000000 + 1440 * (q : ℝ))) ^ 2 + 2
  let C_u : ℝ := Kq * (4 + 3 / mu) ^ 4 + 16 * (softBandScale etaMax : ℝ)
  have hKq : 2 ≤ Kq := by
    dsimp only [Kq]; nlinarith only [sq_nonneg (64 * (5000000 + 1440 * (q : ℝ)))]
  have hmu_ge : (1 : ℝ) ≤ 4 + 3 / mu := by
    have h : 0 < 3 / mu := by positivity
    linarith only [h]
  have hmu4 : (1 : ℝ) ≤ (4 + 3 / mu) ^ 4 := one_le_pow₀ hmu_ge
  have hsb0 : 0 ≤ (softBandScale etaMax : ℝ) := Nat.cast_nonneg _
  refine ⟨C_u, by dsimp only [C_u]; nlinarith only [hKq, hmu4, hsb0], ?_⟩
  intro N
  set L := Real.log ((N : ℝ) + 2)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_add_two N
  obtain ⟨hw, hw1, -, -, hinv⟩ := shrinkingBuffer_bounds hmu N
  obtain ⟨uw, huw2, huw_thr, huw_le⟩ := Real.exists_soft_family_scale_half_sq q hq hw hw1
  refine ⟨max uw (softBandScale etaMax), huw2.trans (le_max_left _ _),
    huw_thr.trans (Nat.cast_le.mpr (le_max_left _ _)), le_max_right _ _, ?_⟩
  rw [Nat.cast_max, max_le_iff]
  constructor
  · have hpow : (1 + (shrinkingBuffer mu N)⁻¹) ^ 4 ≤ ((4 + 3 / mu) * L) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    have h1 : (uw : ℝ) ≤ Kq * ((4 + 3 / mu) * L) ^ 4 :=
      huw_le.trans (mul_le_mul_of_nonneg_left hpow (by linarith only [hKq]))
    have h2 : Kq * ((4 + 3 / mu) * L) ^ 4 = Kq * (4 + 3 / mu) ^ 4 * L ^ 4 := by ring
    have hsb : 0 ≤ 16 * (softBandScale etaMax : ℝ) * L ^ 4 := by positivity
    dsimp only [C_u]; nlinarith only [h1, h2, hsb]
  · have h16 : (1 : ℝ) ≤ 16 * L ^ 4 := by
      have h := pow_le_two_pow_mul_pow hL (by decide : 0 ≤ 4); norm_num at h; exact h
    have h2 : 0 ≤ Kq * (4 + 3 / mu) ^ 4 * L ^ 4 := by positivity
    dsimp only [C_u]; nlinarith only [h16, hsb0, h2]

private lemma soft_count_and_norm_bounds {q N u : ℕ} {C_u xi : ℝ}
    (hq : 2 ≤ q) (hu : 2 ≤ u) (hCu : 1 ≤ C_u) (hxi1 : xi ≤ 1)
    (hu_le : (u : ℝ) ≤ C_u * (Real.log ((N : ℝ) + 2)) ^ 4) :
    let L := Real.log ((N : ℝ) + 2)
    let C_D := C_u ^ 8 * (2 + 80 * (q : ℝ) + 666 * (2 * C_u + 4))
    let C_M := C_u ^ 10 * (96 + 90 * (2 * C_u + 4))
    let Dc : ℕ := (u ^ 10 * u ^ 16 + 1) * (q * u ^ 16) ^ (36 * u ^ 8 + 4 * (u ^ 16 / u ^ 8))
    let Mc := 3 * (3 * ((u ^ 10 : ℕ) : ℝ)) * (1 + Real.log ((u ^ 10 : ℕ) : ℝ)) +
      4 * ((u ^ 8 : ℕ) : ℝ) + 34
    Real.log (u : ℝ) ≤ (2 * C_u + 4) * L ∧ 1 ≤ (Dc : ℝ) ∧ Real.log (Dc : ℝ) ≤ C_D * L ^ 33 ∧
      (Dc : ℝ) ≤ Real.exp (C_D * L ^ 33) ∧ 34 ≤ Mc ∧ Mc + xi ≤ C_M * L ^ 41 := by
  intro L C_D C_M Dc Mc
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_add_two N
  have hL0 : 0 < L := by linarith only [hL]
  have hv1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have hv0 : (0 : ℝ) < (u : ℝ) := zero_lt_one.trans_le hv1
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogv : Real.log (u : ℝ) ≤ (2 * C_u + 4) * L := by
    have h1 : Real.log (u : ℝ) ≤ Real.log (C_u * L ^ 4) := Real.log_le_log hv0 hu_le
    rw [Real.log_mul (by linarith only [hCu]) (pow_ne_zero 4 hL0.ne'), Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    have h2 := log_le_self_of_pos (by linarith only [hCu] : 0 < C_u)
    have h3 := log_le_self_of_pos hL0
    nlinarith only [h1, h2, h3, hL, hCu]
  have hv8 : (u : ℝ) ^ 8 ≤ C_u ^ 8 * L ^ 32 := by
    calc (u : ℝ) ^ 8 ≤ (C_u * L ^ 4) ^ 8 := pow_le_pow_left₀ hv0.le hu_le 8
      _ = C_u ^ 8 * L ^ 32 := by ring
  have hv10 : (u : ℝ) ^ 10 ≤ C_u ^ 10 * L ^ 40 := by
    calc (u : ℝ) ^ 10 ≤ (C_u * L ^ 4) ^ 10 := pow_le_pow_left₀ hv0.le hu_le 10
      _ = C_u ^ 10 * L ^ 40 := by ring
  obtain ⟨hD1, hlogD_raw⟩ := log_soft_count_le hq hu
  have hlogD : Real.log (Dc : ℝ) ≤ C_D * L ^ 33 := by
    have hqlog := log_le_self_of_pos (zero_lt_one.trans_le hqR)
    have hfac : Real.log 2 + 40 * Real.log (q : ℝ) + 666 * Real.log (u : ℝ) ≤
        (2 + 80 * (q : ℝ) + 666 * (2 * C_u + 4)) * L := by
      nlinarith only [hlog2, hqlog, hlogv, hL, hqR]
    have hnn : 0 ≤ Real.log 2 + 40 * Real.log (q : ℝ) + 666 * Real.log (u : ℝ) := by
      linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
        Real.log_nonneg hqR, Real.log_nonneg hv1]
    calc Real.log (Dc : ℝ)
        ≤ (u : ℝ) ^ 8 * (Real.log 2 + 40 * Real.log (q : ℝ) + 666 * Real.log (u : ℝ)) :=
          hlogD_raw
      _ ≤ (C_u ^ 8 * L ^ 32) * ((2 + 80 * (q : ℝ) + 666 * (2 * C_u + 4)) * L) :=
          mul_le_mul hv8 hfac hnn (by positivity)
      _ = C_D * L ^ 33 := by dsimp only [C_D]; ring
  have hDbound : (Dc : ℝ) ≤ Real.exp (C_D * L ^ 33) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hD1)]; exact Real.exp_le_exp.mpr hlogD
  have hMform : Mc = 9 * (u : ℝ) ^ 10 * (1 + 10 * Real.log (u : ℝ)) + 4 * (u : ℝ) ^ 8 + 34 := by
    dsimp only [Mc]; push_cast; rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; ring
  have hlogv0 : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hv1
  have hM34 : 34 ≤ Mc := by
    rw [hMform]
    have h1 : 0 ≤ 9 * (u : ℝ) ^ 10 * (1 + 10 * Real.log (u : ℝ)) := by positivity
    have h2 : 0 ≤ 4 * (u : ℝ) ^ 8 := by positivity
    linarith only [h1, h2]
  have hMxi : Mc + xi ≤ C_M * L ^ 41 := by
    have hv8_10 : (u : ℝ) ^ 8 ≤ (u : ℝ) ^ 10 := pow_le_pow_right₀ hv1 (by decide)
    have hMstep : Mc + xi ≤ (u : ℝ) ^ 10 * (48 + 90 * Real.log (u : ℝ)) := by
      rw [hMform]; nlinarith only [hv8_10, one_le_pow₀ hv1 (n := 10), hxi1]
    have hfac : 48 + 90 * Real.log (u : ℝ) ≤ (96 + 90 * (2 * C_u + 4)) * L := by
      nlinarith only [hlogv, hL]
    calc Mc + xi ≤ (u : ℝ) ^ 10 * (48 + 90 * Real.log (u : ℝ)) := hMstep
      _ ≤ (C_u ^ 10 * L ^ 40) * ((96 + 90 * (2 * C_u + 4)) * L) :=
          mul_le_mul hv10 hfac (by linarith only [hlogv0]) (by positivity)
      _ = C_M * L ^ 41 := by dsimp only [C_M]; ring
  exact ⟨hlogv, hD1, hlogD, hDbound, hM34, hMxi⟩

private lemma soft_cluster_order_le {N u : ℕ} {mu C_u C_D C_M Dc Mc : ℝ}
    (hmu : 0 < mu) (hu : 2 ≤ u) (hCu : 1 ≤ C_u) (hCD : 0 < C_D) (hCM : 0 < C_M)
    (hD1 : 1 ≤ Dc) (hM34 : 34 ≤ Mc)
    (hu_le : (u : ℝ) ≤ C_u * (Real.log ((N : ℝ) + 2)) ^ 4)
    (hlogv : Real.log (u : ℝ) ≤ (2 * C_u + 4) * Real.log ((N : ℝ) + 2))
    (hlogD : Real.log Dc ≤ C_D * (Real.log ((N : ℝ) + 2)) ^ 33)
    (hM_le : Mc ≤ C_M * (Real.log ((N : ℝ) + 2)) ^ 41) :
    let L := Real.log ((N : ℝ) + 2)
    let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
    let A_xi1 := 40002 + 11 * (2 * C_M + 41) + 2 * (4 * (4 + 3 / mu) ^ 2 + 2)
    let C_xi := A_xi1 * 2 ^ 39 + 24 * C_D * 2 ^ 7
    let C_W := (6 + 10 * (2 * C_u + 4)) * 2 ^ 39 + 2 * C_u ^ 10
    let C_ord := (2 * 2 ^ 39 + 2 ^ 40 + C_W + C_xi) / d + 2 ^ 40
    let w := shrinkingBuffer mu N
    let m := u ^ 10
    let t := 3 * (m : ℝ)
    let tau := 1 / (Dc ^ 24 * Mc ^ 10)
    let g := w ^ 2 / 2
    let xi := min 1 (tau * g ^ 2 / (20000 * (Mc + g + 8)))
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / d⌉₊
    (order : ℝ) ≤ C_ord * L ^ 40 := by
  intro L d A_xi1 C_xi C_W C_ord w m t tau g xi order
  have hbase := TNLean.MPS.AreaLaw.softHeat_base_bounds
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hbase.1 hbase.2)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_add_two N
  have hL0 : 0 < L := by linarith only [hL]
  have hv1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have hv0 : (0 : ℝ) < (u : ℝ) := zero_lt_one.trans_le hv1
  have hD0 : 0 < Dc := zero_lt_one.trans_le hD1
  have hM0 : 0 < Mc := by linarith only [hM34]
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogL := log_le_self_of_pos hL0
  have hv10 : (u : ℝ) ^ 10 ≤ C_u ^ 10 * L ^ 40 := by
    calc (u : ℝ) ^ 10 ≤ (C_u * L ^ 4) ^ 10 := pow_le_pow_left₀ hv0.le hu_le 10
      _ = C_u ^ 10 * L ^ 40 := by ring
  obtain ⟨hw, hw1, -, -, hinv⟩ := shrinkingBuffer_bounds hmu N
  have hg0 : 0 < g := by dsimp only [g]; positivity
  have hg1 : g ≤ 1 := by dsimp only [g]; nlinarith only [hw, hw1]
  have htau0 : 0 < tau := by dsimp only [tau]; positivity
  have htau1 : tau ≤ 1 := by
    dsimp only [tau]; rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ (by linarith only [hM34]))
  have hxi0 : 0 < xi := lt_min zero_lt_one (by positivity)
  have hxi1 : xi ≤ 1 := min_le_left _ _
  have hxi_eq : xi = tau * g ^ 2 / (20000 * (Mc + g + 8)) := by
    apply min_eq_right; rw [div_le_one (by positivity)]
    have htg : tau * g ^ 2 ≤ 1 := by nlinarith only [htau0, htau1, hg0, hg1]
    linarith only [htg, hM34, hg0]
  have hlogM : Real.log Mc ≤ (2 * C_M + 41) * L := by
    have h1 : Real.log Mc ≤ Real.log (C_M * L ^ 41) := Real.log_le_log hM0 hM_le
    rw [Real.log_mul hCM.ne' (pow_ne_zero 41 hL0.ne'), Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    nlinarith only [h1, log_le_self_of_pos hCM, hlogL, hL, hCM]
  have hlog_ginv : Real.log g⁻¹ ≤ (4 * (4 + 3 / mu) ^ 2 + 2) * L := by
    have hginv : g⁻¹ = 2 * (w⁻¹) ^ 2 := by dsimp only [g]; field_simp [hw.ne']
    have hsq : (w⁻¹) ^ 2 ≤ ((4 + 3 / mu) * L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hinv]) 2
    have h1 : Real.log g⁻¹ ≤ Real.log ((2 * (4 + 3 / mu) ^ 2) * L ^ 2) :=
      Real.log_le_log (inv_pos.mpr hg0) (by
        rw [hginv]; have heq : 2 * ((4 + 3 / mu) * L) ^ 2 = (2 * (4 + 3 / mu) ^ 2) * L ^ 2 :=
          by ring
        linarith only [hsq, heq])
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 hL0.ne'), Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    have hc := log_le_self_of_pos (by positivity : 0 < 2 * (4 + 3 / mu) ^ 2)
    have hpos : 0 ≤ (4 + 3 / mu) ^ 2 := by positivity
    nlinarith only [h1, hc, hlogL, hL, hpos]
  have hL1_40 : L ≤ (2 : ℝ) ^ 39 * L ^ 40 := by
    simpa only [pow_one] using pow_le_two_pow_mul_pow hL (by decide : 1 ≤ 40)
  have hL0_40 : (1 : ℝ) ≤ (2 : ℝ) ^ 40 * L ^ 40 := by
    simpa only [pow_zero] using pow_le_two_pow_mul_pow hL (by decide : 0 ≤ 40)
  have hL33_40 : L ^ 33 ≤ (2 : ℝ) ^ 7 * L ^ 40 :=
    pow_le_two_pow_mul_pow hL (by decide : 33 ≤ 40)
  have hlog_xi_inv : Real.log xi⁻¹ ≤ C_xi * L ^ 40 := by
    have hxi_inv : xi⁻¹ = (20000 * (Mc + g + 8) * Dc ^ 24 * Mc ^ 10) / g ^ 2 := by
      rw [hxi_eq]; dsimp only [tau]; field_simp [hD0.ne', hM0.ne', hg0.ne']
    have hlog_exp : Real.log xi⁻¹ = Real.log 20000 + Real.log (Mc + g + 8) +
        24 * Real.log Dc + 10 * Real.log Mc + 2 * Real.log g⁻¹ := by
      rw [hxi_inv, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]
      norm_num only [Nat.cast_ofNat]; ring
    have hlogMg : Real.log (Mc + g + 8) ≤ 1 + Real.log Mc := by
      calc Real.log (Mc + g + 8) ≤ Real.log (2 * Mc) :=
            Real.log_le_log (by positivity) (by linarith only [hM34, hg1])
        _ = Real.log 2 + Real.log Mc := Real.log_mul (by norm_num) hM0.ne'
        _ ≤ 1 + Real.log Mc := by linarith only [hlog2]
    have hAxi1 : 0 ≤ A_xi1 := by dsimp only [A_xi1]; positivity
    have hlin : Real.log 20000 + Real.log (Mc + g + 8) + 10 * Real.log Mc +
        2 * Real.log g⁻¹ ≤ A_xi1 * L := by
      dsimp only [A_xi1]
      nlinarith only [log_le_self_of_pos (by norm_num : (0 : ℝ) < 20000), hlogMg, hlogM,
        hlog_ginv, hL]
    have hpart1 : A_xi1 * L ≤ A_xi1 * (2 ^ 39 * L ^ 40) :=
      mul_le_mul_of_nonneg_left hL1_40 hAxi1
    have hpart2 : 24 * Real.log Dc ≤ 24 * C_D * (2 ^ 7 * L ^ 40) := by
      have h2 := mul_le_mul_of_nonneg_left hL33_40 (by positivity : 0 ≤ 24 * C_D)
      linarith only [hlogD, h2]
    rw [hlog_exp]; dsimp only [C_xi]; linarith only [hlin, hpart1, hpart2]
  let W : ℝ := t * (2 : ℝ) ^ (m + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (one_le_pow₀ (by omega) : 1 ≤ m)
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by dsimp only [t]; linarith only [hm1])
    (one_le_pow₀ (by norm_num))
  have hW0 : 0 < W := zero_lt_one.trans_le hW1
  have hlogW : Real.log W ≤ C_W * L ^ 40 := by
    have hWform : W = 3 * (u : ℝ) ^ 10 * (2 : ℝ) ^ (m + 1) := by
      dsimp only [W, t, m]; push_cast; ring
    have hlogW_eq : Real.log W =
        Real.log 3 + 10 * Real.log (u : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hWform, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (pow_ne_zero 10 hv0.ne'), Real.log_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
    have hm_log2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * C_u ^ 10 * L ^ 40 := by
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (u : ℝ) ^ 10 := by
        dsimp only [m]; push_cast; linarith only [one_le_pow₀ hv1 (n := 10)]
      calc ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (u : ℝ) ^ 10) * 1 :=
            mul_le_mul hm1_le hlog2 (Real.log_nonneg (by norm_num)) (by positivity)
        _ ≤ 2 * (C_u ^ 10 * L ^ 40) := by linarith only [hv10]
        _ = 2 * C_u ^ 10 * L ^ 40 := by ring
    have hlin : Real.log 3 + 10 * Real.log (u : ℝ) ≤
        (6 + 10 * (2 * C_u + 4)) * (2 ^ 39 * L ^ 40) := by
      have h1 : Real.log 3 + 10 * Real.log (u : ℝ) ≤ (6 + 10 * (2 * C_u + 4)) * L := by
        linarith only [log_le_self_of_pos (by norm_num : (0 : ℝ) < 3), hlogv, hL]
      exact h1.trans (mul_le_mul_of_nonneg_left hL1_40 (by linarith only [hCu]))
    rw [hlogW_eq]; dsimp only [C_W]; linarith only [hlin, hm_log2]
  have hlog1 : xi / (2 * W) ≤ Real.log (1 + xi / W) := by
    have h := half_mul_le_log_one_add (div_pos hxi0 hW0) ((div_le_one hW0).mpr (hxi1.trans hW1))
    linarith only [h, show xi / W / 2 = xi / (2 * W) by ring]
  have hneglog : -Real.log (Real.log (1 + xi / W)) ≤ 1 + Real.log W + Real.log xi⁻¹ := by
    have h1 := Real.log_le_log (by positivity) hlog1
    have h2 : Real.log (xi / (2 * W)) = -Real.log xi⁻¹ - Real.log 2 - Real.log W := by
      rw [Real.log_div hxi0.ne' (by positivity), Real.log_mul (by norm_num) hW0.ne', Real.log_inv]
      ring
    linarith only [h1, h2, hlog2]
  have hlogN : Real.log (max 1 ((N : ℝ) ^ 2)) ≤ 2 * L := by
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    calc Real.log (max 1 ((N : ℝ) ^ 2))
        ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
          (max_le (by nlinarith only [hN0]) (by nlinarith only [hN0]))
      _ = 2 * L := by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; rfl
  have hquot : (Real.log (max 1 ((N : ℝ) ^ 2)) - Real.log (Real.log (1 + xi / W))) / d ≤
      ((2 * 2 ^ 39 + 2 ^ 40 + C_W + C_xi) / d) * L ^ 40 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [hlogN, hneglog, hlogW, hlog_xi_inv, hL1_40, hL0_40]) hd.le
  have hCord0 : 0 ≤ C_ord := by
    have hAxi1 : 0 ≤ A_xi1 := by dsimp only [A_xi1]; positivity
    have hCxi : 0 ≤ C_xi := by dsimp only [C_xi]; positivity
    have hCW : 0 ≤ C_W := by dsimp only [C_W]; positivity
    dsimp only [C_ord]; positivity
  have hceil_le :
      (⌈(Real.log (max 1 ((N : ℝ) ^ 2)) - Real.log (Real.log (1 + xi / W))) / d⌉₊ : ℝ) ≤
        C_ord * L ^ 40 := by
    by_cases hy : 0 ≤ (Real.log (max 1 ((N : ℝ) ^ 2)) - Real.log (Real.log (1 + xi / W))) / d
    · have hc := (Nat.ceil_lt_add_one hy).le
      dsimp only [C_ord]; linarith only [hc, hquot, hL0_40]
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hy), Nat.cast_zero]; positivity
  dsimp only [order]
  change ((max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / d⌉₊ : ℕ) : ℝ) ≤ C_ord * L ^ 40
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  refine ⟨?_, hceil_le⟩
  have hpos_part : 0 ≤ ((2 * 2 ^ 39 + 2 ^ 40 + C_W + C_xi) / d) * L ^ 40 := by
    have hAxi1 : 0 ≤ A_xi1 := by dsimp only [A_xi1]; positivity
    have hCxi : 0 ≤ C_xi := by dsimp only [C_xi]; positivity
    have hCW : 0 ≤ C_W := by dsimp only [C_W]; positivity
    positivity
  dsimp only [C_ord]; linarith only [hL0_40, hpos_part]

private lemma soft_member_bond_le_of_order {q N u order : ℕ} {C_u C_ord : ℝ}
    (hq : 2 ≤ q) (hu : 2 ≤ u) (horder1 : 1 ≤ order) (hCu : 1 ≤ C_u)
    (hu_le : (u : ℝ) ≤ C_u * (Real.log ((N : ℝ) + 2)) ^ 4)
    (hlogv : Real.log (u : ℝ) ≤ (2 * C_u + 4) * Real.log ((N : ℝ) + 2))
    (hord_le : (order : ℝ) ≤ C_ord * (Real.log ((N : ℝ) + 2)) ^ 40) :
    let L := Real.log ((N : ℝ) + 2)
    let C_logB := 2 ^ 40 + (2 + 10 * (2 * C_u + 4)) * 2 ^ 39 + (2 + (q : ℝ)) * C_ord
    let C_B := 2 * C_u ^ 16 * C_logB
    let B := ((order ^ 2 * q ^ order) * 2) * (u ^ 10 + 1)
    (((B + 2) ^ (u ^ 16) : ℕ) : ℝ) ≤ Real.exp (C_B * L ^ 104) := by
  intro L C_logB C_B B
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_add_two N
  have hv1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have hv0 : (0 : ℝ) < (u : ℝ) := zero_lt_one.trans_le hv1
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have horder0 : (0 : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : 0 < order)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hB2 : 2 ≤ B := by
    have h3 : 1 ≤ order ^ 2 * q ^ order := Nat.mul_le_mul (one_le_pow₀ horder1)
      (one_le_pow₀ (by omega))
    simpa only [Nat.mul_one] using Nat.mul_le_mul (by omega : 2 ≤ (order ^ 2 * q ^ order) * 2)
      (Nat.succ_pos (u ^ 10))
  have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBstep : (((B + 2) ^ (u ^ 16) : ℕ) : ℝ) ≤ (B : ℝ) ^ (2 * u ^ 16) := by
    have hnat : (B + 2) ^ (u ^ 16) ≤ B ^ (2 * u ^ 16) := by
      calc (B + 2) ^ (u ^ 16) ≤ (B * B) ^ (u ^ 16) :=
            Nat.pow_le_pow_left (by nlinarith only [hB2]) _
        _ = (B ^ 2) ^ (u ^ 16) := by rw [pow_two]
        _ = B ^ (2 * u ^ 16) := (pow_mul B 2 _).symm
    simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hBcast : (B : ℝ) = ((order : ℝ) ^ 2 * (q : ℝ) ^ order) * 2 * ((u : ℝ) ^ 10 + 1) := by
    dsimp only [B]; push_cast; ring
  have hlogB_eq : Real.log (B : ℝ) =
      2 * Real.log (order : ℝ) + (order : ℝ) * Real.log (q : ℝ) +
        Real.log 2 + Real.log ((u : ℝ) ^ 10 + 1) := by
    rw [hBcast, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  have hlog_m1 : Real.log ((u : ℝ) ^ 10 + 1) ≤ (2 + 10 * (2 * C_u + 4)) * L := by
    have h1 : Real.log ((u : ℝ) ^ 10 + 1) ≤ Real.log (2 * (u : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by linarith only [one_le_pow₀ hv1 (n := 10)])
    rw [Real.log_mul (by norm_num) (pow_ne_zero 10 hv0.ne'), Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [h1, hlog2, hlogv, hL]
  have hL1_40 : L ≤ (2 : ℝ) ^ 39 * L ^ 40 := by
    simpa only [pow_one] using pow_le_two_pow_mul_pow hL (by decide : 1 ≤ 40)
  have hL0_40 : (1 : ℝ) ≤ (2 : ℝ) ^ 40 * L ^ 40 := by
    simpa only [pow_zero] using pow_le_two_pow_mul_pow hL (by decide : 0 ≤ 40)
  have hlogB_le : Real.log (B : ℝ) ≤ C_logB * L ^ 40 := by
    rw [hlogB_eq]
    have hq_term : (order : ℝ) * Real.log (q : ℝ) ≤ (C_ord * (q : ℝ)) * L ^ 40 := by
      have h1 := mul_le_mul_of_nonneg_left (log_le_self_of_pos hq0) horder0.le
      have h2 := mul_le_mul_of_nonneg_right hord_le hq0.le
      linarith only [h1, h2]
    have hm_term : Real.log ((u : ℝ) ^ 10 + 1) ≤
        (2 + 10 * (2 * C_u + 4)) * (2 ^ 39 * L ^ 40) :=
      hlog_m1.trans (mul_le_mul_of_nonneg_left hL1_40 (by linarith only [hCu]))
    dsimp only [C_logB]
    linarith only [log_le_self_of_pos horder0, hord_le, hq_term, hlog2, hL0_40, hm_term]
  have hv16 : (u : ℝ) ^ 16 ≤ C_u ^ 16 * L ^ 64 := by
    calc (u : ℝ) ^ 16 ≤ (C_u * L ^ 4) ^ 16 := pow_le_pow_left₀ hv0.le hu_le 16
      _ = C_u ^ 16 * L ^ 64 := by ring
  have hpow_eq : (B : ℝ) ^ (2 * u ^ 16) = Real.exp (((2 * u ^ 16 : ℕ) : ℝ) * Real.log (B : ℝ)) :=
    by rw [Real.exp_natCast_mul, Real.exp_log hB0]
  have hexp_le : ((2 * u ^ 16 : ℕ) : ℝ) * Real.log (B : ℝ) ≤ C_B * L ^ 104 := by
    have hlogB0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
    rw [show ((2 * u ^ 16 : ℕ) : ℝ) = 2 * (u : ℝ) ^ 16 by push_cast; ring]
    calc (2 * (u : ℝ) ^ 16) * Real.log (B : ℝ)
        ≤ (2 * (C_u ^ 16 * L ^ 64)) * (C_logB * L ^ 40) :=
          mul_le_mul (by linarith only [hv16]) hlogB_le hlogB0 (by positivity)
      _ = C_B * L ^ 104 := by dsimp only [C_B]; ring
  exact hBstep.trans (hpow_eq.le.trans (Real.exp_le_exp.mpr hexp_le))

/-- **Explicit quasi-polynomial bounds from a quartic-logarithmic scale.** Whenever a natural
scale `u ≥ 2` satisfies `u ≤ C_u (log (N + 2))⁴` at the shrinking buffer `w(N)`, the family
count satisfies `D(N) ≤ exp (C_D (log (N + 2))³³)`, the member matrix product operator bond
satisfies `(B(N) + 2) ^ k(N) ≤ exp (C_B (log (N + 2))¹⁰⁴)`, and the soft-approximant norm
ceiling satisfies `M(N) + ξ(N) ≤ C_M (log (N + 2))⁴¹`, with constants `C_D, C_B, C_M > 0`
depending only on `q`, `μ`, and `C_u`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_soft_family_quasipolynomial_bounds (q : ℕ) (hq : 2 ≤ q)
    (mu : ℝ) (hmu : 0 < mu) (C_u : ℝ) (hCu : 1 ≤ C_u) :
    ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ (N u : ℕ), 2 ≤ u → (u : ℝ) ≤ C_u * (Real.log ((N : ℝ) + 2)) ^ 4 →
        let w := shrinkingBuffer mu N
        let ell := u ^ 8
        let m := u ^ 10
        let t := 3 * (m : ℝ)
        let k := u ^ 16
        let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
        let Mc := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
        let tau := 1 / ((Dc : ℝ) ^ 24 * Mc ^ 10)
        let g := w ^ 2 / 2
        let xi := min 1 (tau * g ^ 2 / (20000 * (Mc + g + 8)))
        let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / (-Real.log base)⌉₊
        let B := ((order ^ 2 * q ^ order) * 2) * (m + 1)
        (Dc : ℝ) ≤ Real.exp (C_D * (Real.log ((N : ℝ) + 2)) ^ 33) ∧
          (((B + 2) ^ k : ℕ) : ℝ) ≤ Real.exp (C_B * (Real.log ((N : ℝ) + 2)) ^ 104) ∧
          Mc + xi ≤ C_M * (Real.log ((N : ℝ) + 2)) ^ 41 := by
  have hbase := TNLean.MPS.AreaLaw.softHeat_base_bounds
  let d : ℝ := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hbase.1 hbase.2)
  let C_D : ℝ := C_u ^ 8 * (2 + 80 * (q : ℝ) + 666 * (2 * C_u + 4))
  let C_M : ℝ := C_u ^ 10 * (96 + 90 * (2 * C_u + 4))
  let A_xi1 : ℝ := 40002 + 11 * (2 * C_M + 41) + 2 * (4 * (4 + 3 / mu) ^ 2 + 2)
  let C_xi : ℝ := A_xi1 * 2 ^ 39 + 24 * C_D * 2 ^ 7
  let C_W : ℝ := (6 + 10 * (2 * C_u + 4)) * 2 ^ 39 + 2 * C_u ^ 10
  let C_ord : ℝ := (2 * 2 ^ 39 + 2 ^ 40 + C_W + C_xi) / d + 2 ^ 40
  let C_logB : ℝ := 2 ^ 40 + (2 + 10 * (2 * C_u + 4)) * 2 ^ 39 + (2 + (q : ℝ)) * C_ord
  let C_B : ℝ := 2 * C_u ^ 16 * C_logB
  have hCD : 0 < C_D := by dsimp only [C_D]; positivity
  have hCM : 0 < C_M := by dsimp only [C_M]; positivity
  have hCB : 0 < C_B := by
    have hAxi1 : 0 < A_xi1 := by dsimp only [A_xi1]; positivity
    have hCxi : 0 < C_xi := by dsimp only [C_xi]; positivity
    have hCW : 0 < C_W := by dsimp only [C_W]; positivity
    have hCord : 0 < C_ord := by dsimp only [C_ord]; positivity
    have hClogB : 0 < C_logB := by dsimp only [C_logB]; positivity
    dsimp only [C_B]; positivity
  refine ⟨C_D, C_B, C_M, hCD, hCB, hCM, ?_⟩
  intro N u hu hu_le w ell m t k Dc Mc tau g xi base order B
  obtain ⟨hlogv, hD1, hlogD, hDbound, hM34, hMxi⟩ :=
    soft_count_and_norm_bounds hq hu hCu (min_le_left _ _) hu_le
  have hxi0 : 0 < xi := by
    obtain ⟨hw, -, -, -, -⟩ := shrinkingBuffer_bounds hmu N
    have hg0 : 0 < g := by dsimp only [g]; positivity
    have hD0 : (0 : ℝ) < (Dc : ℝ) := zero_lt_one.trans_le hD1
    have hM0 : 0 < Mc := by linarith only [hM34]
    have htau0 : 0 < tau := by dsimp only [tau]; positivity
    exact lt_min zero_lt_one (by positivity)
  have hM_le : Mc ≤ C_M * (Real.log ((N : ℝ) + 2)) ^ 41 := by linarith only [hMxi, hxi0]
  have hord_le : (order : ℝ) ≤ C_ord * (Real.log ((N : ℝ) + 2)) ^ 40 :=
    soft_cluster_order_le hmu hu hCu hCD hCM hD1 hM34 hu_le hlogv hlogD hM_le
  have hBbound : (((B + 2) ^ k : ℕ) : ℝ) ≤ Real.exp (C_B * (Real.log ((N : ℝ) + 2)) ^ 104) :=
    soft_member_bond_le_of_order hq hu (le_max_left _ _) hCu hu_le hlogv hord_le
  exact ⟨hDbound, hBbound, hMxi⟩

open Classical in
/-- **Shrinking-buffer efficient soft improving family with explicit quasi-polynomial bounds.**
For fixed local dimension `q ≥ 2`, window parameter `μ > 0`, and any declared band ceiling
`η_max ≥ 0`, there exist constants `C_D, C_B, C_M > 0` preceding the chain length `N` such
that with buffer `w(N) = min 1 (μ / (3 log (N + 2)))` (so `3 w(N) ≤ μ / log (N + 2)`, with
equality whenever `μ ≤ 3 log (N + 2)`), every chain of length `N + 1` admits a calibrated
efficient soft improving family with family count `D(N) ≤ exp (C_D (log (N + 2))³³)`, member
matrix product operator bond `((bond(N) + 2) ^ k(N) : ℝ) ≤ exp (C_B (log (N + 2))¹⁰⁴)`, soft
approximant norm `‖Ghat‖ ≤ C_M (log (N + 2))⁴¹`, `1 / 200` closeness on both windows at
`E + η` and `E + η - 3 w(N)`, and `D(N)¹² Δ ≤ 10⁻⁵` for every band width
`3 w(N) ≤ η ≤ η_max`. No spectral gap is assumed. Corrected version of ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_shrinking_buffer_efficient_soft_low_density_family
    (q : ℕ) (hq : 2 ≤ q) (mu : ℝ) (hmu : 0 < mu) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ N : ℕ,
        let w := shrinkingBuffer mu N
        ∃ u : ℕ, 2 ≤ u ∧
          let ell := u ^ 8
          let m := u ^ 10
          let t := 3 * (m : ℝ)
          let k := u ^ 16
          let T := (u : ℝ) ^ 9
          let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
          let Mc := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
          let tau := 1 / ((Dc : ℝ) ^ 24 * Mc ^ 10)
          let g := w ^ 2 / 2
          let xi := min 1 (tau * g ^ 2 / (20000 * (Mc + g + 8)))
          let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
            Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / (-Real.log base)⌉₊
          let B := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ 0 < w ∧ w ≤ 1 ∧
            3 * w ≤ mu / Real.log ((N : ℝ) + 2) ∧
            (mu ≤ 3 * Real.log ((N : ℝ) + 2) → 3 * w = mu / Real.log ((N : ℝ) + 2)) ∧
            0 < xi ∧
            (Dc : ℝ) ≤ Real.exp (C_D * (Real.log ((N : ℝ) + 2)) ^ 33) ∧
            (((B + 2) ^ k : ℕ) : ℝ) ≤ Real.exp (C_B * (Real.log ((N : ℝ) + 2)) ^ 104) ∧
            Mc + xi ≤ C_M * (Real.log ((N : ℝ) + 2)) ^ 41 ∧
            ∀ (a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
              (Φ : ManyBody.BondInteraction (N + 1) q)
              (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
          (by
            exact (show Prop from
            let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
            let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
            let Sbulk : Finset (Fin 5) := {0, 2, 4}
            let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
            let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
              fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
                (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
            let crossings := Finset.univ.filter
              (fun i : Fin N ↦ i.val + 1 ∈
                ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
            let Y := Φ.partialHamiltonian crossings
            let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
            let eK := intervalShiftOrderIso
              (hab.trans (Nat.le_succ b))
              (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
            let J := interval (N + 1) (a + ell) (b + ell + 1)
            let eJ := intervalShiftOrderIso
              ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
                (Nat.le_succ (b + ell)))
              (Nat.succ_le_succ ((Nat.add_le_add_left
                (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
            let beta := fun _ : Fin (N + 1) ↦ Fin q
            let midConfig := ManyBody.RegionConfig beta J
            let extConfig := ManyBody.ComplConfig beta J
            let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
            let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
              ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
                (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
              (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
                (EuclideanSpace ℂ midConfig))
            let heatWeight := t * (2 : ℝ) ^ (m + 1)
            let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
            let order' := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
              Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
            let bond := ((order' ^ 2 * q ^ order') * 2) * (m + 1)
            ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
              star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
              (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
              let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
              (∃ z : (Fin (N + 1) → Fin q) → ℂ, star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
                (H - (E : ℂ) • 1).PosSemidef) ∧
              ∃ (bH : OrthonormalBasis (Fin (N + 1) → Fin q) ℂ
                  (EuclideanSpace ℂ (Fin (N + 1) → Fin q)))
                (aH : (Fin (N + 1) → Fin q) → ℝ),
                (∀ v, toEuclideanCLM (n := Fin (N + 1) → Fin q) (𝕜 := ℂ) H (bH v) =
                  (aH v : ℂ) • bH v) ∧
              ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
                (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
                let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
                  (∑ j : Fin (m + 1), z ^ j.val • C j)
                let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
                  (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
                ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
                  n ≤ D ∧
                  (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
                    ((bond + 2) ^ k) (fun w ↦ W i
                      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
                      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
                  ∀ (p : Fin 5 → ℝ)
                    (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
                    (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
                    let z := Real.exp ((p 2 - e 2) / t)
                    let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                        (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
                      cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
                    let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                      (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
                    let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                      G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
                    ∃ (hGhat : Ghat.IsHermitian),
                      ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                      ‖Ghat‖ ≤ C_M * (Real.log ((N : ℝ) + 2)) ^ 41 ∧
                      ∃ mu0 : ℝ, -30 ≤ mu0 ∧ mu0 ≤ E ∧
                        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                          let C := (crossings.card : ℝ)
                          let eta1 := eta - 3 * w
                          let rho1 := 3 * ((8 * C) *
                            Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                            (t / (m : ℝ)) * (T / t) ^ m)
                          let c1 := mu0 + eta - w
                          let c0 := mu0 + eta - 2 * w + rho1
                          let Thi := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                            hGhat.eigenvalues c1
                          let Tlo := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                            hGhat.eigenvalues c0
                          let Delta := (2 * Real.exp (-2 * (k : ℝ) *
                            Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
                          rho1 ≤ w ^ 2 / 2000000 ∧ Tlo ≤ Thi ∧
                          Submodule.IsCloseTo (1 / 200)
                            (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                          Submodule.IsCloseTo (1 / 200) Tlo
                            (Submodule.spectralSpanLE bH aH (E + eta1)) ∧
                          (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
                          ∀ (S : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                            Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta S
                              (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                            let grow := ⨆ i : Fin n, S.map
                              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)).toLinearMap
                            Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
                              Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                                (Delta / (1 - delta) ^ 2) grow
                                (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  classical
  obtain ⟨C_u, hCu, hscale⟩ := exists_shrinking_buffer_scale q hq mu hmu etaMax hetaMax
  obtain ⟨C_D, C_B, C_M, hCD, hCB, hCM, hqp⟩ :=
    exists_soft_family_quasipolynomial_bounds q hq mu hmu C_u hCu
  refine ⟨C_D, C_B, C_M, hCD, hCB, hCM, ?_⟩
  intro N w
  obtain ⟨hw, hw1, h3w, h3weq, -⟩ := shrinkingBuffer_bounds hmu N
  obtain ⟨u, hu, hthr, hband, hu_le⟩ := hscale N
  obtain ⟨-, hell, hm, hk, hxi, hfam⟩ :=
    calibrated_efficient_soft_low_density_family_of_threshold q hq w hw hw1 etaMax hetaMax u
      hthr hband
  obtain ⟨hDbound, hBbound, hMxi⟩ := hqp N u hu hu_le
  refine ⟨u, hu, ?_⟩
  intro ell m t k T Dc Mc tau g xi base order B
  refine ⟨hell, hm, hk, hw, hw1, h3w, h3weq, hxi, hDbound, hBbound, hMxi, ?_⟩
  intro a b hab hb Φ h0 h1 resultType
  unfold resultType
  intro Msoft D Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig split Tm heatWeight clusterBase order' bond
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
    hfam N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hGhat, hError, hNorm, mu0, hmu30, hmuE, hwins⟩ := hcenter p hpl hpu
  exact ⟨hGhat, hError, hNorm, hNorm.trans hMxi, mu0, hmu30, hmuE, by convert hwins using 0⟩

end TNLean.MPS.AreaLaw.ALVV
