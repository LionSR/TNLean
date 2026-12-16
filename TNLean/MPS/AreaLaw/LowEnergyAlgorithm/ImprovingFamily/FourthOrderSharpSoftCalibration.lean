/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftParentEnergy

/-!
# Fourth-order sharp parameter calibration and unrestricted regional energy estimate (ALVV)

This file establishes the scalar calibration for the fourth-order soft-truncation improving family
(`m = 4`, `t = 3 ℓ`, `k = ℓ²` at `ℓ = ⌈10¹⁰ (η_max + 3)² S² / w⌉₊`, where
`S = log(q / w) + log(η_max + 3) + 20`), the sharp cluster-expansion order and member MPO bond
estimates, and the unrestricted regional soft-truncation energy estimate `|eSoftHat - eP| < 1 / 2`.

Combined with `FourthOrderSharpSoftFamily.lean` and `RestrictedRegionalEnergyCounterexample.lean`,
this resolves the sharp parameter exponents, lower band bound removal, strict `D¹² Δ < 10⁻⁵`
contraction, and regional energy clauses of ALVV, arXiv:1602.08828v2, Theorems 5.8
(`t:aisefficient`, lines 1373–1420) and 5.9 (`t:aisgaplessefficient`, lines 1424–1437).

**Scope restriction (running time and lower-estimate convention):** as in the preceding ALVV
modules, computational running time is outside scope and soft-truncation centers satisfy the
one-sided estimate `e_j - 10 ≤ p_j ≤ e_j` of Definition `def:soft-trunc`. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.fourthOrderEll`: the sharp fourth-order length scale
  `⌈10¹⁰ (η_max + 3)² S² / w⌉₊` (using `fourthOrderLogScale` from `SoftLDTreeCalibration`).

## Main results

* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_scalar_calibration`: uniform residual, norm, count, and
  strict `D¹² Δ < 10⁻⁵` contraction inequalities at `m = 4, t = 3 ℓ, k = ℓ²`.
* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_cluster_order_and_bond`: sharp truncation-order and
  member-bond upper bounds.
* `TNLean.MPS.AreaLaw.ALVV.exists_fourthOrder_unrestricted_regional_energy_lt_half`: unrestricted
  regional soft-truncation energy estimate `|eSoftHat - eP| < 1 / 2`.
-/

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-! ## Fourth-order scale definitions and scalar estimates -/

/-- Sharp fourth-order collar length `ℓ = ⌈10¹⁰ (η_max + 3)² S² / w⌉₊` (`m = 4`, `t = 3 ℓ`,
`k = ℓ²`) for ALVV, arXiv:1602.08828v2, `t:aisefficient` and `t:aisgaplessefficient`. -/
noncomputable def fourthOrderEll (q : ℕ) (w etaMax : ℝ) : ℕ :=
  ⌈(10000000000 : ℝ) * (etaMax + 3) ^ 2 * (fourthOrderLogScale q w etaMax) ^ 2 / w⌉₊

private lemma exp_neg_twelve_lt : Real.exp (-12 : ℝ) < 1 / 100000 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hpow : (100000 : ℝ) < (2.7 : ℝ) ^ 12 := by norm_num
  have h12 : (100000 : ℝ) < Real.exp 12 := by
    calc (100000 : ℝ) < (2.7 : ℝ) ^ 12 := hpow
      _ < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he (by norm_num) (by decide)
      _ = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h12

private lemma log_two_ten_pow_ten_le : Real.log (20000000000 : ℝ) ≤ 25 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (20000000000 : ℝ) ≤ (2.7 : ℝ) ^ 25 := by norm_num
    _ ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) he.le 25
    _ = Real.exp 25 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma log_three_billion_le : Real.log (3072000000 : ℝ) ≤ 23 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (3072000000 : ℝ) ≤ (2.7 : ℝ) ^ 23 := by norm_num
    _ ≤ (Real.exp 1) ^ 23 := pow_le_pow_left₀ (by norm_num) he.le 23
    _ = Real.exp 23 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma log_five_hundred_million_le : Real.log (500000000 : ℝ) ≤ 21 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (500000000 : ℝ) ≤ (2.7 : ℝ) ^ 21 := by norm_num
    _ ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) he.le 21
    _ = Real.exp 21 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma fourthOrder_residual_le {q ell : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hell0 : (0 : ℝ) < (ell : ℝ))
    (hell_lo : (10000000000 : ℝ) * (etaMax + 3) ^ 2 *
      (fourthOrderLogScale q w etaMax) ^ 2 / w ≤ (ell : ℝ))
    (hS20 : 20 ≤ fourthOrderLogScale q w etaMax)
    (hlogqw : 0 ≤ Real.log ((q : ℝ) / w)) (hloge : 0 ≤ Real.log (etaMax + 3))
    (hT_floor : 2 * (etaMax + 44) ≤
      2 * (etaMax + 44) + 8 * Real.log (192 / (w ^ 2 / (2000000 * (8 * etaMax + 24)))))
    {C V : ℝ} (hC4 : C ≤ 4) (hV : V ≤ 2 * (etaMax + 44)) :
    let t := 3 * (ell : ℝ)
    let Bres := w ^ 2 / (2000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres := by
  intro t Bres T
  set S := fourthOrderLogScale q w etaMax
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  have hBres_pos : 0 < Bres := by dsimp only [Bres]; positivity
  have hexp : Real.exp (-(T - V) / 8) ≤ Bres / 192 := by
    have harg : -(T - V) / 8 ≤ -Real.log (192 / Bres) := by dsimp only [T]; linarith only [hV]
    calc Real.exp (-(T - V) / 8) ≤ Real.exp (-Real.log (192 / Bres)) := Real.exp_le_exp.mpr harg
      _ = (192 / Bres)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = Bres / 192 := by rw [inv_div]
  have hpart1 : 3 * ((8 * C) * Real.exp (-(T - V) / 8)) ≤ Bres / 2 := by
    have h8 : (8 * C) * Real.exp (-(T - V) / 8) ≤ 32 * (Bres / 192) :=
      mul_le_mul (by linarith only [hC4]) hexp (Real.exp_pos _).le (by norm_num)
    linarith only [h8]
  have hT_hi : T ≤ 13 * (etaMax + 3) * S := by
    have h192 : 192 / Bres = 3072000000 * (etaMax + 3) / w ^ 2 := by
      dsimp only [Bres]
      field_simp [hw.ne', (by linarith only [hetaMax] : 8 * etaMax + 24 ≠ 0)]; ring
    have hlog_invw : Real.log (w⁻¹) ≤ S := by
      have h1 : w⁻¹ ≤ (q : ℝ) / w := by rw [inv_eq_one_div]; gcongr; linarith only [hqR]
      have h2 : Real.log (w⁻¹) ≤ Real.log ((q : ℝ) / w) := Real.log_le_log (by positivity) h1
      dsimp only [S, fourthOrderLogScale]; linarith only [h2, hloge]
    have hlog192_le : Real.log (192 / Bres) ≤ 23 + 3 * S := by
      rw [h192, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith only [hetaMax]), Real.log_pow]
      have h1 : Real.log (etaMax + 3) ≤ S := by
        dsimp only [S, fourthOrderLogScale]; linarith only [hlogqw]
      have h2 : -Real.log w = Real.log (w⁻¹) := (Real.log_inv w).symm
      norm_num; linarith only [log_three_billion_le, h1, hlog_invw, h2]
    have hES1 : (etaMax + 3) * 20 ≤ (etaMax + 3) * S :=
      mul_le_mul_of_nonneg_left hS20 (by linarith only [hE3])
    have hES2 : 3 * S ≤ (etaMax + 3) * S :=
      mul_le_mul_of_nonneg_right hE3 (by linarith only [hS20])
    have hES3 : (60 : ℝ) ≤ (etaMax + 3) * S := by
      calc (60 : ℝ) = 3 * 20 := by norm_num
        _ ≤ (etaMax + 3) * S := mul_le_mul hE3 hS20 (by norm_num) (by linarith only [hE3])
    dsimp only [T]; linarith only [hlog192_le, hES1, hES2, hES3]
  have hpart2 : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres / 2 := by
    have hsimp : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) = T ^ 4 / (36 * (ell : ℝ) ^ 3) := by
      dsimp only [t]; field_simp [hell0.ne']; ring
    rw [hsimp]; dsimp only [Bres]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT0 : 0 ≤ T := by
      change 2 * (etaMax + 44) ≤ T at hT_floor; linarith only [hT_floor, hetaMax]
    have hT4 : T ^ 4 ≤ (13 * (etaMax + 3) * S) ^ 4 := pow_le_pow_left₀ hT0 hT_hi 4
    have hT4' : T ^ 4 * (2000000 * (8 * etaMax + 24) * 2) ≤
        (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by
      have hnum : (13 * (etaMax + 3) * S) ^ 4 * (2000000 * (8 * etaMax + 24) * 2) =
          (913952000000 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by ring
      have hmul := mul_le_mul_of_nonneg_right hT4
        (by linarith only [hetaMax] : (0 : ℝ) ≤ 2000000 * (8 * etaMax + 24) * 2)
      rw [hnum] at hmul
      have hcoef : (913952000000 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤
          (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by gcongr; norm_num
      exact hmul.trans hcoef
    have hell3 : (10000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / w ^ 3 ≤ (ell : ℝ) ^ 3 := by
      have hpow := pow_le_pow_left₀ (by positivity) hell_lo 3
      simpa [mul_pow, div_pow, ← pow_mul] using hpow
    have hRHS : (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤ w ^ 2 * (36 * (ell : ℝ) ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left hell3 (by positivity : (0 : ℝ) ≤ 36 * w ^ 2)
      have hsimpR : 36 * w ^ 2 *
          ((10000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / w ^ 3) =
          36 * (10000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / w := by
        field_simp [hw.ne']
      have h1 : (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤
          36 * (10000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / w := by
        rw [le_div_iff₀ hw]
        have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ (by linarith only [hS20])
        have hES : (etaMax + 3) ^ 5 * S ^ 4 ≤ (etaMax + 3) ^ 6 * S ^ 6 := by
          have hprod : (1 : ℝ) ≤ (etaMax + 3) * S ^ 2 :=
            one_le_mul_of_one_le_of_one_le (by linarith only [hE3]) hS2
          calc (etaMax + 3) ^ 5 * S ^ 4
              = (etaMax + 3) ^ 5 * S ^ 4 * 1 := (mul_one _).symm
            _ ≤ (etaMax + 3) ^ 5 * S ^ 4 * ((etaMax + 3) * S ^ 2) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = (etaMax + 3) ^ 6 * S ^ 6 := by ring
        calc (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 * w
            ≤ (10 ^ 12 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left hw1 (by positivity)
          _ = (10 ^ 12 : ℝ) * ((etaMax + 3) ^ 5 * S ^ 4) := by ring
          _ ≤ (36 * (10000000000 : ℝ) ^ 3) * ((etaMax + 3) ^ 6 * S ^ 6) :=
              mul_le_mul (by norm_num) hES (by positivity) (by norm_num)
          _ = 36 * (10000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 := by ring
      linarith only [h1, hmul, hsimpR]
    exact hT4'.trans hRHS
  linarith only [hpart1, hpart2]

private lemma fourthOrder_contraction_lt {Dc ell : ℕ} {w S etaMax Msoft xi c0 c1 : ℝ}
    (hw : 0 < w) (hetaMax : 0 ≤ etaMax) (hS20 : 20 ≤ S) (hDc1 : 1 ≤ Dc)
    (hell100R : (100 : ℝ) ≤ (ell : ℝ))
    (hell_lo : (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w ≤ (ell : ℝ))
    (hM_lo : etaMax + 34 ≤ Msoft) (hM_hi : Msoft ≤ 30 * (ell : ℝ))
    (hxi_pos : 0 < xi) (hxi_one : xi ≤ 1)
    (hlogD : Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S)
    (hc0 : -32 ≤ c0) (hc0_hi : c0 ≤ etaMax + 4) (hgap : w / 2 ≤ c1 - c0) :
    (Dc : ℝ) ^ 12 *
      (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
      1 / 100000 := by
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  have hDpos : (0 : ℝ) < (Dc : ℝ) := by exact_mod_cast hDc1
  have hden_le : Msoft + xi - c0 ≤ 32 * (ell : ℝ) := by
    linarith only [hM_hi, hxi_one, hc0, hell100R]
  have hden_pos : 0 < Msoft + xi - c0 := by linarith only [hM_lo, hxi_pos, hc0_hi]
  have hratio : w / (64 * (ell : ℝ)) ≤ (c1 - c0) / (Msoft + xi - c0) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    calc w * (Msoft + xi - c0)
        ≤ w * (32 * (ell : ℝ)) := mul_le_mul_of_nonneg_left hden_le hw.le
      _ = (w / 2) * (64 * (ell : ℝ)) := by ring
      _ ≤ (c1 - c0) * (64 * (ell : ℝ)) := mul_le_mul_of_nonneg_right hgap (by positivity)
  have hsqrt : Real.sqrt (w * (ell : ℝ)) / (8 * (ell : ℝ)) ≤
      Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
    have heq : Real.sqrt (w / (64 * (ell : ℝ))) =
        Real.sqrt (w * (ell : ℝ)) / (8 * (ell : ℝ)) := by
      have h1 : w / (64 * (ell : ℝ)) = (w * (ell : ℝ)) / (8 * (ell : ℝ)) ^ 2 := by
        field_simp [hell0.ne']; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [← heq]; exact Real.sqrt_le_sqrt hratio
  have hwell : (100000 * S) ^ 2 ≤ w * (ell : ℝ) := by
    have h1 : (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 ≤ w * (ell : ℝ) :=
      (div_le_iff₀ hw).mp hell_lo |>.trans_eq (mul_comm _ _)
    have hE2 : (1 : ℝ) ≤ (etaMax + 3) ^ 2 := one_le_pow₀ (by linarith only [hE3])
    calc (100000 * S) ^ 2
        = (10000000000 : ℝ) * 1 * S ^ 2 := by ring
      _ ≤ (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 := by gcongr
      _ ≤ w * (ell : ℝ) := h1
  have hsqrt_well : 100000 * S ≤ Real.sqrt (w * (ell : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100000 * S)]
    exact Real.sqrt_le_sqrt hwell
  have hexp_ge : 50000 * (ell : ℝ) * S ≤
      4 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
    rw [Nat.cast_pow]
    calc 50000 * (ell : ℝ) * S
        = 4 * (ell : ℝ) ^ 2 * ((100000 * S) / (8 * (ell : ℝ))) := by
          field_simp [hell0.ne']; ring
      _ ≤ 4 * (ell : ℝ) ^ 2 * (Real.sqrt (w * (ell : ℝ)) / (8 * (ell : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsqrt_well (by positivity)) (by positivity)
      _ ≤ 4 * (ell : ℝ) ^ 2 * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num; linarith only [Real.log_two_lt_d9]
  have hrewrite : (Dc : ℝ) ^ 12 *
      (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 =
      Real.exp (Real.log 4 + 12 * Real.log (Dc : ℝ) -
        4 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0))) := by
    have hD12 : (Dc : ℝ) ^ 12 = Real.exp (12 * Real.log (Dc : ℝ)) := by
      rw [← Real.exp_log hDpos, ← Real.exp_natCast_mul]; norm_num
    have hsq : (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
          Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 =
        Real.exp (Real.log 4 +
          (-4 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) := by
      rw [mul_pow, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num; ring_nf
    rw [hD12, hsq, ← Real.exp_add]; congr 1; ring
  rw [hrewrite]
  have hprod : (2000 : ℝ) ≤ (ell : ℝ) * S := by
    calc (2000 : ℝ) = 100 * 20 := by norm_num
      _ ≤ (ell : ℝ) * S := mul_le_mul hell100R hS20 (by norm_num) (by linarith only [hell100R])
  have harg : Real.log 4 + 12 * Real.log (Dc : ℝ) -
      4 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) ≤ -12 := by
    linarith only [hlog4, hlogD, hexp_ge, hprod]
  exact (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twelve_lt

/-- Uniform scalar inequalities for the fourth-order sharp calibration (`m = 4`, `t = 3 ℓ`,
`k = ℓ²`): scale bounds, soft-operator norm, error tolerance `ξ`, window residual budget `Bres`,
family-count exponent `log D ≤ 581 ℓ S`, and strict contraction `D¹² Δ < 10⁻⁵`.
ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`. -/
theorem fourthOrder_scalar_calibration {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let Bres := w ^ 2 / (2000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    20 ≤ S ∧ 100 ≤ ell ∧
      (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w ≤ (ell : ℝ) ∧
      (ell : ℝ) ≤ (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w ∧
      etaMax + 34 ≤ Msoft ∧ Msoft ≤ 30 * (ell : ℝ) ∧
      0 < xi ∧ xi ≤ 1 ∧ xi = w ^ 4 / (80000 * (Msoft + 8)) ∧
      2 * (etaMax + 44) ≤ t ∧ 2 * (etaMax + 44) ≤ T ∧
      Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S ∧
      (∀ C V : ℝ, 0 ≤ C → C ≤ 4 → V ≤ 2 * (etaMax + 44) →
        3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres) ∧
      (∀ c0 c1 : ℝ, -32 ≤ c0 → c0 ≤ etaMax + 4 → w / 2 ≤ c1 - c0 →
        (Dc : ℝ) ^ 12 *
          (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
          1 / 100000) := by
  intro S ell t k Dc Msoft Bres T xi
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqw : (2 : ℝ) ≤ (q : ℝ) / w := by
    rw [le_div_iff₀ hw]
    calc (2 : ℝ) * w ≤ 2 * 1 := mul_le_mul_of_nonneg_left hw1 (by norm_num)
      _ ≤ (q : ℝ) := by linarith only [hqR]
  have hlogqw : 0 ≤ Real.log ((q : ℝ) / w) := Real.log_nonneg (by linarith only [hqw])
  have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
  have hS20 : 20 ≤ S := by dsimp only [S, fourthOrderLogScale]; linarith only [hlogqw, hloge]
  have hS0 : 0 < S := by linarith only [hS20]
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  have hS2 : (400 : ℝ) ≤ S ^ 2 :=
    (by norm_num : (400 : ℝ) = 20 ^ 2) ▸ pow_le_pow_left₀ (by norm_num) hS20 2
  let X : ℝ := (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w
  have hbase_ge : (36000000000000 : ℝ) ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hw]
    have hE2 : (9 : ℝ) ≤ (etaMax + 3) ^ 2 :=
      (by norm_num : (9 : ℝ) = 3 ^ 2) ▸ pow_le_pow_left₀ (by norm_num) hE3 2
    calc (36000000000000 : ℝ) * w
        ≤ (36000000000000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw1 (by norm_num)
      _ = (10000000000 : ℝ) * 9 * 400 := by norm_num
      _ ≤ (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 := by gcongr
  have hell_lo : X ≤ (ell : ℝ) := Nat.le_ceil _
  have hell_hi : (ell : ℝ) ≤ (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w := by
    have hceil : (ell : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2X : (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w = 2 * X := by
      dsimp only [X]; ring
    rw [h2X]
    linarith only [hceil, hbase_ge]
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by linarith only [hell_lo, hbase_ge]
  have hell100 : 100 ≤ ell := by exact_mod_cast hell100R
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hE44_le_X : etaMax + 44 ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hw]
    have hEsq : etaMax + 3 ≤ (etaMax + 3) ^ 2 := by
      calc etaMax + 3 = (etaMax + 3) * 1 := (mul_one _).symm
        _ ≤ (etaMax + 3) * (etaMax + 3) :=
          mul_le_mul_of_nonneg_left (by linarith only [hE3]) (by linarith only [hE3])
        _ = (etaMax + 3) ^ 2 := (sq _).symm
    calc (etaMax + 44) * w
        ≤ (etaMax + 44) * 1 := mul_le_mul_of_nonneg_left hw1 (by linarith only [hetaMax])
      _ ≤ 15 * (etaMax + 3) * 1 := by linarith only [hetaMax]
      _ ≤ (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 := by
          gcongr
          · norm_num
          · linarith only [hS2]
  have hlog4_ge : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog4_le : Real.log (4 : ℝ) ≤ 7 / 5 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num; linarith only [Real.log_two_lt_d9]
  have hM_lo : etaMax + 34 ≤ Msoft := by
    have h1 : 9 * (ell : ℝ) * 1 ≤ 9 * (ell : ℝ) * (1 + Real.log (4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog4_ge]) (by positivity)
    dsimp only [Msoft, t]; linarith only [h1, hE44_le_X, hell_lo, hell100R]
  have hM_hi : Msoft ≤ 30 * (ell : ℝ) := by
    have h1 : 9 * (ell : ℝ) * (1 + Real.log (4 : ℝ)) ≤ 9 * (ell : ℝ) * (12 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog4_le]) (by positivity)
    dsimp only [Msoft, t]; linarith only [h1, hell100R]
  have hM34 : 34 ≤ Msoft := by linarith only [hM_lo, hetaMax]
  have hxi_le : w ^ 4 / (80000 * (Msoft + 8)) ≤ 1 := by
    rw [div_le_one (by linarith only [hM34])]
    have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ hw.le hw1
    linarith only [hw4, hM34]
  have hxi_eq : xi = w ^ 4 / (80000 * (Msoft + 8)) := min_eq_right hxi_le
  have hxi_pos : 0 < xi := by rw [hxi_eq]; positivity
  have hxi_one : xi ≤ 1 := min_le_left _ _
  have hBres_pos : 0 < Bres := by dsimp only [Bres]; positivity
  have hBres_lt : Bres < 1 := by
    dsimp only [Bres]
    rw [div_lt_one (by linarith only [hetaMax])]
    have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
    linarith only [hw2, hetaMax]
  have hlog192 : 0 ≤ Real.log (192 / Bres) :=
    Real.log_nonneg ((one_le_div hBres_pos).mpr (by linarith only [hBres_lt]))
  have ht_floor : 2 * (etaMax + 44) ≤ t := by
    dsimp only [t]; linarith only [hE44_le_X, hell_lo]
  have hT_floor : 2 * (etaMax + 44) ≤ T := by dsimp only [T]; linarith only [hlog192]
  have hlogqell : Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * S := by
    have hprod : (q : ℝ) * (ell : ℝ) ≤
        (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w) := by
      have := mul_le_mul_of_nonneg_left hell_hi (by positivity : (0 : ℝ) ≤ q)
      linarith only [this, show (q : ℝ) * ((20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w) =
        (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w) by ring]
    have hlogS : Real.log S ≤ S := by linarith only [Real.log_le_sub_one_of_pos hS0]
    calc Real.log ((q : ℝ) * (ell : ℝ))
        ≤ Real.log ((20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w)) :=
          Real.log_le_log (by positivity) hprod
      _ = Real.log 20000000000 + 2 * Real.log (etaMax + 3) + 2 * Real.log S +
            Real.log ((q : ℝ) / w) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow]
          norm_num
      _ ≤ 25 + 2 * S + 2 * S + S := by
          have h1 : Real.log (etaMax + 3) ≤ S := by
            dsimp only [S, fourthOrderLogScale]; linarith only [hlogqw]
          have h2 : Real.log ((q : ℝ) / w) ≤ S := by
            dsimp only [S, fourthOrderLogScale]; linarith only [hloge]
          linarith only [log_two_ten_pow_ten_le, h1, h2, hlogS]
      _ ≤ 7 * S := by linarith only [hS20]
  have hlogD : Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S :=
    log_Dc_le_of_log_q_mul_ell_le hq hell100 hlogqell
  have hDc1 : 1 ≤ Dc := by
    dsimp only [Dc]
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by dsimp only [k]; positivity) _)
  refine ⟨hS20, hell100, hell_lo, hell_hi, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    ht_floor, hT_floor, hlogD,
    fun C V _ hC4 hV ↦ fourthOrder_residual_le hq hw hw1 hetaMax hell0 hell_lo hS20 hlogqw hloge
      hT_floor hC4 hV,
    fun c0 c1 hc0 hc0_hi hgap ↦ fourthOrder_contraction_lt hw hetaMax hS20 hDc1 hell100R hell_lo
      hM_lo hM_hi hxi_pos hxi_one hlogD hc0 hc0_hi hgap⟩

/-- Sharp cluster-expansion truncation order and member MPO bond bound for the fourth-order
calibration (`m = 4`, `t = 3 ℓ`, `k = ℓ²`).
ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`. -/
theorem fourthOrder_cluster_order_and_bond {q N : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * 2 ^ 5)))) / (-Real.log base)⌉₊
    let B := ((order ^ 2 * q ^ order) * 2) * 5
    (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S ∧
      (((B + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) := by
  intro S ell t k Msoft xi base order B
  obtain ⟨hS20, hell100, _, hell_hi, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    -, -, -, -, -⟩ := fourthOrder_scalar_calibration hq hw hw1 hetaMax
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change etaMax + 34 ≤ Msoft at hM_lo
  change 0 < xi at hxi_pos
  change xi ≤ 1 at hxi_one
  change xi = w ^ 4 / (80000 * (Msoft + 8)) at hxi_eq
  have hell0 : (0 : ℝ) < (ell : ℝ) := by positivity
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (by norm_num) hqR
    linarith only [this, Real.log_two_gt_d9]
  have hhw : t * (2 : ℝ) ^ 5 = 96 * (ell : ℝ) := by dsimp only [t]; ring
  have hxihw : xi / (t * (2 : ℝ) ^ 5) ≤ 1 := by
    rw [div_le_one (by rw [hhw]; positivity), hhw]
    have hell1 : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : 1 ≤ ell)
    linarith only [hxi_one, hell1]
  have hhalf_log : (xi / (t * (2 : ℝ) ^ 5)) / 2 ≤ Real.log (1 + xi / (t * (2 : ℝ) ^ 5)) := by
    have hx : 0 < xi / (t * (2 : ℝ) ^ 5) := div_pos hxi_pos (by rw [hhw]; positivity)
    have h1x : 0 < 1 + xi / (t * (2 : ℝ) ^ 5) := by linarith only [hx]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h
    have hfrac : (xi / (t * (2 : ℝ) ^ 5)) / 2 ≤ 1 - (1 + xi / (t * (2 : ℝ) ^ 5))⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀' h1x]
      nlinarith only [hx, hxihw]
    linarith only [h, hfrac]
  have hM8 : Msoft + 8 ≤ 31 * (ell : ℝ) := by
    have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    linarith only [hM_hi, hell100R]
  have hratio_le : 2 * (t * (2 : ℝ) ^ 5) / xi ≤ (500000000 : ℝ) * (ell : ℝ) ^ 2 / w ^ 4 := by
    rw [hhw, hxi_eq]
    have hsimp : 2 * (96 * (ell : ℝ)) / (w ^ 4 / (80000 * (Msoft + 8))) =
        15360000 * (ell : ℝ) * (Msoft + 8) / w ^ 4 := by
      field_simp [hw.ne', (by linarith only [hM_lo, hetaMax] : Msoft + 8 ≠ 0)]; ring
    rw [hsimp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hM8, hell0]
  have hlogqell : Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * S := by
    have hS0 : 0 < S := by linarith only [hS20]
    have hlogS : Real.log S ≤ S := by linarith only [Real.log_le_sub_one_of_pos hS0]
    have hqw : (2 : ℝ) ≤ (q : ℝ) / w := by rw [le_div_iff₀ hw]; nlinarith only [hqR, hw, hw1]
    have hlogqw : 0 ≤ Real.log ((q : ℝ) / w) := Real.log_nonneg (by linarith only [hqw])
    have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
    have hprod : (q : ℝ) * (ell : ℝ) ≤
        (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w) := by
      have := mul_le_mul_of_nonneg_left hell_hi (by positivity : (0 : ℝ) ≤ q)
      linarith only [this, show (q : ℝ) * ((20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w) =
        (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w) by ring]
    calc Real.log ((q : ℝ) * (ell : ℝ))
        ≤ Real.log ((20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / w)) :=
          Real.log_le_log (by positivity) hprod
      _ = Real.log 20000000000 + 2 * Real.log (etaMax + 3) + 2 * Real.log S +
            Real.log ((q : ℝ) / w) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
      _ ≤ 25 + 2 * S + 2 * S + S := by
          have h1 : Real.log (etaMax + 3) ≤ S := by
            dsimp only [S, fourthOrderLogScale]; linarith only [hlogqw]
          have h2 : Real.log ((q : ℝ) / w) ≤ S := by
            dsimp only [S, fourthOrderLogScale]; linarith only [hloge]
          linarith only [log_two_ten_pow_ten_le, h1, h2, hlogS]
      _ ≤ 7 * S := by linarith only [hS20]
  have hlogell : Real.log (ell : ℝ) ≤ 7 * S :=
    (Real.log_le_log hell0 (by nlinarith only [hqR, hell0])).trans hlogqell
  have hlog_invw : Real.log (w⁻¹) ≤ S := by
    have h1 : w⁻¹ ≤ (q : ℝ) / w := by rw [inv_eq_one_div]; gcongr; linarith only [hqR]
    have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
    have h2 : Real.log (w⁻¹) ≤ Real.log ((q : ℝ) / w) := Real.log_le_log (by positivity) h1
    dsimp only [S, fourthOrderLogScale]; linarith only [h2, hloge]
  have hneg_log_inner : -Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5))) ≤ 20 * S := by
    have hpos1 : 0 < (xi / (t * (2 : ℝ) ^ 5)) / 2 :=
      div_pos (div_pos hxi_pos (by rw [hhw]; positivity)) (by norm_num)
    have h1 : Real.log ((xi / (t * (2 : ℝ) ^ 5)) / 2) ≤
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5))) := Real.log_le_log hpos1 hhalf_log
    have hinv : ((xi / (t * (2 : ℝ) ^ 5)) / 2)⁻¹ = 2 * (t * (2 : ℝ) ^ 5) / xi := by
      field_simp [hxi_pos.ne', (by rw [hhw]; positivity : t * (2 : ℝ) ^ 5 ≠ 0)]
    have h2 : -Real.log ((xi / (t * (2 : ℝ) ^ 5)) / 2) = Real.log (2 * (t * (2 : ℝ) ^ 5) / xi) := by
      rw [← Real.log_inv, hinv]
    have h3 : Real.log (2 * (t * (2 : ℝ) ^ 5) / xi) ≤
        Real.log ((500000000 : ℝ) * (ell : ℝ) ^ 2 / w ^ 4) :=
      Real.log_le_log (by rw [hhw]; positivity) hratio_le
    have h3rhs : Real.log ((500000000 : ℝ) * (ell : ℝ) ^ 2 / w ^ 4) =
        Real.log (500000000 : ℝ) + 2 * Real.log (ell : ℝ) - 4 * Real.log w := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [h3rhs] at h3
    have h4 : -Real.log w = Real.log (w⁻¹) := (Real.log_inv w).symm
    linarith only [h1, h2, h3, h4, log_five_hundred_million_le, hlogell, hlog_invw, hS20]
  have hlogN : Real.log (max 1 ((N : ℝ) ^ 2)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hle : max 1 ((N : ℝ) ^ 2) ≤ ((N : ℝ) + 2) ^ 2 := by
      apply max_le
      · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith only [hN0]
      · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith only [hN0]
    calc Real.log (max 1 ((N : ℝ) ^ 2))
        ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
  have hbase_neg : (1 / 5 : ℝ) ≤ -Real.log base := neg_log_clusterBase_ge
  have hlogN_pos : (0 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have horder_le : (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S := by
    have hnum_le : Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5))) ≤
        2 * Real.log ((N : ℝ) + 2) + 20 * S := by
      linarith only [hlogN, hneg_log_inner]
    have hdiv_le : (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base) ≤
        5 * (2 * Real.log ((N : ℝ) + 2) + 20 * S) := by
      rw [div_le_iff₀ (by linarith only [hbase_neg])]
      have hnonneg : 0 ≤ 2 * Real.log ((N : ℝ) + 2) + 20 * S := by linarith only [hlogN_pos, hS20]
      nlinarith only [hnum_le, hbase_neg, hnonneg]
    dsimp only [order]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hlogN_pos, hS20]) ?_
    by_cases hpos : 0 ≤ (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base)
    · have hceil := (Nat.ceil_lt_add_one hpos).le
      linarith only [hceil, hdiv_le, hS20]
    · push Not at hpos
      rw [Nat.ceil_eq_zero.mpr hpos.le, Nat.cast_zero]
      linarith only [hlogN_pos, hS20]
  refine ⟨horder_le, ?_⟩
  have horder1 : (1 : ℝ) ≤ (order : ℝ) := by exact_mod_cast le_max_left 1 _
  have hB2_le : ((B + 2 : ℕ) : ℝ) ≤ 12 * (order : ℝ) ^ 2 * (q : ℝ) ^ order := by
    have hBform : ((B + 2 : ℕ) : ℝ) = 10 * (order : ℝ) ^ 2 * (q : ℝ) ^ order + 2 := by
      dsimp only [B]; push_cast; ring
    rw [hBform]
    have hqord : (1 : ℝ) ≤ (q : ℝ) ^ order := one_le_pow₀ (by linarith only [hqR])
    nlinarith only [horder1, hqord]
  have hlogB2 : Real.log ((B + 2 : ℕ) : ℝ) ≤ 11 * (order : ℝ) * Real.log (q : ℝ) := by
    have h12 : Real.log (12 : ℝ) ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (12 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have hlogord : Real.log (order : ℝ) ≤ (order : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [horder1] : (0 : ℝ) < order)]
    calc Real.log ((B + 2 : ℕ) : ℝ)
        ≤ Real.log (12 * (order : ℝ) ^ 2 * (q : ℝ) ^ order) :=
          Real.log_le_log (by positivity) hB2_le
      _ = Real.log 12 + 2 * Real.log (order : ℝ) + (order : ℝ) * Real.log (q : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; norm_num
      _ ≤ 5 * (order : ℝ) + (order : ℝ) * Real.log (q : ℝ) := by
          nlinarith only [h12, hlogord, horder1]
      _ ≤ 11 * (order : ℝ) * Real.log (q : ℝ) := by nlinarith only [hlogq, horder1]
  have hBk_pos : (0 : ℝ) < (((B + 2) ^ k : ℕ) : ℝ) := by positivity
  rw [← Real.exp_log hBk_pos]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_pow, Real.log_pow]
  have hk_eq : (k : ℝ) = (ell : ℝ) ^ 2 := by dsimp only [k]; push_cast; rfl
  rw [hk_eq]
  have h1 := mul_le_mul_of_nonneg_left hlogB2 (by positivity : (0 : ℝ) ≤ (ell : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left horder_le
    (by positivity : (0 : ℝ) ≤ 11 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
  nlinarith only [h1, h2]

/-! ## Unrestricted regional soft-truncation energy estimate within `1 / 2` -/

/-- **Unrestricted regional energy estimate `|eSoftHat - eP| < 1 / 2`:** under the fourth-order
calibration (`m = 4`, `t = 3 ℓ`, `ℓ = fourthOrderEll q w etaMax`), for every middle interval
`[l, r)` and inner soft region `[u, v)` with collar widths at most `2 ℓ`, the exact soft-truncated
regional Hamiltonian `R` has unrestricted minimum `eSoft` satisfying `eSoft ≤ eP` and
`eP - eSoft < 1 / 4`, and every Hermitian operator `Rhat` within `ξ` of `R` has unrestricted
minimum `eSoftHat` satisfying `|eSoftHat - eP| < 1 / 2`.
Positive unrestricted counterpart to `RestrictedRegionalEnergyCounterexample.lean` for ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_fourthOrder_unrestricted_regional_energy_lt_half
    {L q l u v r : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * fourthOrderEll q w etaMax)
    (hright : r - v ≤ 2 * fourthOrderEll q w etaMax)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    let P := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r))
    let M := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v))
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧ (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧ (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ (p : ℝ), eM - 10 ≤ p → p ≤ eM →
        let R := P - M + (p : ℂ) • 1 + cfc (Real.softTruncation t 4) (M - (p : ℂ) • 1)
        ∃ (eSoft : ℝ) (w0 : (Fin L → Fin q) → ℂ),
          star w0 ⬝ᵥ w0 = 1 ∧ R *ᵥ w0 = (eSoft : ℂ) • w0 ∧ (R - (eSoft : ℂ) • 1).PosSemidef ∧
          eSoft ≤ eP ∧ eP - eSoft < 1 / 4 ∧
          ∀ (Rhat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (eSoftHat : ℝ)
            (wHat : (Fin L → Fin q) → ℂ),
            ‖R - Rhat‖ ≤ xi →
            star wHat ⬝ᵥ wHat = 1 → Rhat *ᵥ wHat = (eSoftHat : ℂ) • wHat →
            (Rhat - (eSoftHat : ℂ) • 1).PosSemidef →
            |eSoftHat - eP| < 1 / 2 := by
  intro ell t Msoft xi P M
  obtain ⟨_, hell100, _, _, hM_lo, _, _, _, hxi_eq, _, hT_floor, _, hres, _⟩ :=
    fourthOrder_scalar_calibration hq hw hw1 hetaMax
  change etaMax + 34 ≤ Msoft at hM_lo
  change xi = w ^ 4 / (80000 * (Msoft + 8)) at hxi_eq
  obtain ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, hsoft⟩ :=
    exists_native_soft_parent_energy_bound (by omega : 0 < q) hlu huv hvr hrL hleft hright Φ h0 h1
  refine ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, ?_⟩
  intro p hpl hpu R
  have ht48 : 48 ≤ t := by
    have : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    dsimp only [t]; linarith only [this]
  obtain ⟨eSoft, _, w0, _, _, _, hw0, hRw0, hRmin, _, hresid⟩ :=
    hsoft p t 4 hpl hpu (by linarith only [ht48]) (by decide)
  let Bres := w ^ 2 / (2000000 * (8 * etaMax + 24))
  let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
  change 2 * (etaMax + 44) ≤ T at hT_floor
  have hT48 : 48 ≤ T := by linarith only [hT_floor, hetaMax]
  obtain ⟨hSoftLE, hShift, _⟩ := hresid T ht48 hT48
  have hBres_lt : Bres < 1 / 4 := by
    dsimp only [Bres]
    have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
    rw [div_lt_iff₀ (by linarith only [hetaMax])]
    linarith only [hw2, hetaMax]
  have hrho_le : 32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4 ≤ Bres := by
    have h1 : 3 * (32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres := by
      simpa only [show (8 : ℝ) * 4 = 32 by norm_num] using
        hres 4 48 (by norm_num) le_rfl (by linarith only [hetaMax])
    have hpos : 0 ≤ 32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4 := by
      have hT0 : 0 ≤ T := by linarith only [hT48]
      have ht0 : 0 ≤ t := by linarith only [ht48]
      positivity
    linarith only [h1, hpos]
  have hShift_lt : eP - eSoft < 1 / 4 := lt_of_le_of_lt (hShift.trans hrho_le) hBres_lt
  have hxi_lt : xi < 1 / 4 := by
    rw [hxi_eq]
    have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ hw.le hw1
    have hM34 : 34 ≤ Msoft := by linarith only [hM_lo, hetaMax]
    rw [div_lt_iff₀ (by linarith only [hM34])]
    linarith only [hw4, hM34]
  refine ⟨eSoft, w0, hw0, hRw0, hRmin, hSoftLE, hShift_lt, ?_⟩
  intro Rhat eSoftHat wHat hnorm hwHat hRhatw hRhatmin
  have hdiff_eval : ∀ (u : (Fin L → Fin q) → ℂ), star u ⬝ᵥ u = 1 →
      |(star u ⬝ᵥ ((R - Rhat) *ᵥ u)).re| ≤ xi := by
    intro u hu1
    let uE : EuclideanSpace ℂ (Fin L → Fin q) := (WithLp.linearEquiv 2 ℂ _).symm u
    have huE1 : ‖uE‖ = 1 := by
      have hsq : ‖uE‖ ^ 2 = 1 := by
        have hi : (inner ℂ uE uE).re = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          have hdot : u ⬝ᵥ star u = star u ⬝ᵥ u := dotProduct_comm u (star u)
          change (u ⬝ᵥ star u).re = 1
          rw [hdot, hu1]; simp
        rw [inner_self_eq_norm_sq_to_K] at hi
        simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using hi
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith only [norm_nonneg uE])
    have hin : inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE) =
        star u ⬝ᵥ ((R - Rhat) *ᵥ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [← hin]
    calc |(inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE)).re|
        ≤ ‖inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖uE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE‖ := norm_inner_le_norm _ _
      _ ≤ ‖uE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat)‖ * ‖uE‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖R - Rhat‖ := by rw [huE1, one_mul, mul_one]; exact Matrix.l2_opNorm_def _
      _ ≤ xi := hnorm
  have h1 : eSoft ≤ eSoftHat + xi := by
    have hlow : 0 ≤ (star wHat ⬝ᵥ ((R - (eSoft : ℂ) • 1) *ᵥ wHat)).re :=
      Matrix.PosSemidef.re_dotProduct_nonneg hRmin wHat
    have hterm : star wHat ⬝ᵥ ((Rhat - (eSoft : ℂ) • 1) *ᵥ wHat) =
        ((eSoftHat - eSoft : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, hRhatw, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hwHat, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      norm_cast
    have hlin : star wHat ⬝ᵥ ((R - (eSoft : ℂ) • 1) *ᵥ wHat) =
        star wHat ⬝ᵥ ((R - Rhat) *ᵥ wHat) + ((eSoftHat - eSoft : ℝ) : ℂ) := by
      have hmat : R - (eSoft : ℂ) • 1 = (R - Rhat) + (Rhat - (eSoft : ℂ) • 1) := by abel
      rw [hmat, Matrix.add_mulVec, dotProduct_add, hterm]
    rw [hlin, Complex.add_re, Complex.ofReal_re] at hlow
    have habs := (abs_le.mp (hdiff_eval wHat hwHat)).2
    linarith only [hlow, habs]
  have h2 : eSoftHat ≤ eSoft + xi := by
    have hlow : 0 ≤ (star w0 ⬝ᵥ ((Rhat - (eSoftHat : ℂ) • 1) *ᵥ w0)).re :=
      Matrix.PosSemidef.re_dotProduct_nonneg hRhatmin w0
    have hterm : star w0 ⬝ᵥ ((R - (eSoftHat : ℂ) • 1) *ᵥ w0) = ((eSoft - eSoftHat : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, hRw0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hw0, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      norm_cast
    have hlin : star w0 ⬝ᵥ ((Rhat - (eSoftHat : ℂ) • 1) *ᵥ w0) =
        -(star w0 ⬝ᵥ ((R - Rhat) *ᵥ w0)) + ((eSoft - eSoftHat : ℝ) : ℂ) := by
      have hmat : Rhat - (eSoftHat : ℂ) • 1 = -(R - Rhat) + (R - (eSoftHat : ℂ) • 1) := by abel
      rw [hmat, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, hterm]
    rw [hlin, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hlow
    have habs := (abs_le.mp (hdiff_eval w0 hw0)).1
    linarith only [hlow, habs]
  rw [abs_lt]
  constructor <;> linarith only [h1, h2, hSoftLE, hShift_lt, hxi_lt]

end TNLean.MPS.AreaLaw.ALVV
