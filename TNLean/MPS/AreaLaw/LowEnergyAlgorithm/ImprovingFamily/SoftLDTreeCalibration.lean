/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameterized fourth-order soft-truncation scalar calibration (ALVV)

This file establishes the parameterized fourth-order soft-truncation scalar calibration
(`m = 4`, `t = 3 ℓ`, `k = ℓ²` at `ℓ = ⌈C_ell (η_max + 3)² S² / g⌉₊`, where `0 < g ≤ 1` and
`S = fourthOrderLogScale q g η_max = log(q / g) + log(η_max + 3) + 20`) uniformly over scale
factors `10¹⁰ ≤ C_ell ≤ 10¹²`, residual denominators `1 ≤ K_res ≤ 10⁸`, and precision denominators
`1 ≤ K_xi ≤ 4 × 10⁶`:

- At `C_ell = 10¹²`, `K_res = 10⁸`, `K_xi = 4 × 10⁶`, `g = min w 1`, it yields the tightened
  `1 / 10000`-accuracy merge-tree calibration (`softLDTreeEll`, `softLDTree_scalar_calibration`).
- At `C_ell = 10¹⁰`, `K_res = 2 × 10⁶`, `K_xi = 8 × 10⁴`, `g = w ≤ 1`, it yields the sharp
  `1 / 200`-accuracy calibration (`fourthOrderEll`, `fourthOrder_scalar_calibration`, and
  `fourthOrder_cluster_order_and_bond` in `FourthOrderSharpSoftCalibration.lean`).

This supports ALVV, arXiv:1602.08828v2, Theorems 5.8 (`t:aisefficient`, lines 1373–1420), 5.9
(`t:aisgaplessefficient`, lines 1424–1437), and 6.3 (`t:alg2`, lines 1869–1878).

**Scope restriction (running time and lower-estimate convention):** computational running time is
outside scope and soft-truncation centers satisfy the one-sided lower-estimate convention
`e_j - 10 ≤ p_j ≤ e_j`. See `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.fourthOrderLogScale`: logarithmic scale
  `log(q / w) + log(η_max + 3) + 20`.
* `TNLean.MPS.AreaLaw.ALVV.softLDTreeEll`: tightened fourth-order collar length
  `⌈10¹² (η_max + 3)² S² / min w 1⌉₊`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.log_le_three_mul_of_le_pow_twenty`: logarithmic bound `log x ≤ 3 n`
  whenever `0 < x ≤ 20 ^ n`.
* `TNLean.MPS.AreaLaw.ALVV.neg_log_clusterBase_ge`: universal lower bound
  `1 / 5 ≤ -log (2 (exp (1 / 3) - 1))`.
* `TNLean.MPS.AreaLaw.ALVV.log_q_mul_ell_le_of_scale` and
  `TNLean.MPS.AreaLaw.ALVV.log_q_mul_softLDTreeEll_le`: logarithmic scale bound
  `log (q · ℓ) ≤ 7 S`.
* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_scalar_calibration_of_scale` and
  `TNLean.MPS.AreaLaw.ALVV.softLDTree_scalar_calibration`: uniform scale, norm, count, residual,
  and strict `Dc¹² Δ < 10⁻⁵` contraction inequalities.
* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_cluster_order_and_bond_of_scale`: parameterized sharp
  cluster-expansion truncation order and member MPO bond bound.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

/-- Logarithmic scale factor `S = log(q / w) + log(η_max + 3) + 20` governing the fourth-order
calibration of ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`, `t:aisgaplessefficient`, and
`t:alg2` (lines 1373–1437 and 1869–1878). -/
noncomputable def fourthOrderLogScale (q : ℕ) (w etaMax : ℝ) : ℝ :=
  Real.log ((q : ℝ) / w) + Real.log (etaMax + 3) + 20

/-- Tightened fourth-order collar length `ℓ = ⌈10¹² (η_max + 3)² S² / min w 1⌉₊` (`m = 4`,
`t = 3 ℓ`, `k = ℓ²`) supporting `1 / 10000`-accurate window closeness in the low-density merge
tree. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
noncomputable def softLDTreeEll (q : ℕ) (w etaMax : ℝ) : ℕ :=
  let g := min w 1
  ⌈(1000000000000 : ℝ) * (etaMax + 3) ^ 2 * (fourthOrderLogScale q g etaMax) ^ 2 / g⌉₊

private lemma twenty_le_exp_three : (20 : ℝ) ≤ Real.exp 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma exp_neg_twelve_lt_tight : Real.exp (-12 : ℝ) < 1 / 100000 := by
  have h12 : (100000 : ℝ) < Real.exp 12 := by
    calc (100000 : ℝ) < (20 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 3) ^ 4 := pow_le_pow_left₀ (by norm_num) twenty_le_exp_three 4
      _ = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h12

private lemma fourthOrderLogScale_bounds {q : ℕ} {g etaMax : ℝ}
    (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q g etaMax
    20 ≤ S ∧ Real.log (etaMax + 3) ≤ S ∧ Real.log ((q : ℝ) / g) ≤ S ∧ Real.log (g⁻¹) ≤ S := by
  intro S
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqg : (2 : ℝ) ≤ (q : ℝ) / g := by rw [le_div_iff₀ hg]; linarith only [hg1, hqR]
  have hlogqg : 0 ≤ Real.log ((q : ℝ) / g) := Real.log_nonneg (by linarith only [hqg])
  have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
  have hinv : Real.log (g⁻¹) ≤ Real.log ((q : ℝ) / g) :=
    Real.log_le_log (by positivity) (by rw [inv_eq_one_div]; gcongr; linarith only [hqR])
  dsimp only [S, fourthOrderLogScale]
  exact ⟨by linarith only [hlogqg, hloge], by linarith only [hlogqg], by linarith only [hloge],
    by linarith only [hinv, hloge]⟩

/-- Elementary logarithm ceiling: if `0 < x ≤ 20 ^ n`, then `log x ≤ 3 n` (since `20 ≤ exp 3`).
Numerical auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`. -/
theorem log_le_three_mul_of_le_pow_twenty (x : ℝ) (n : ℕ) (hx : 0 < x)
    (h : x ≤ (20 : ℝ) ^ n) : Real.log x ≤ 3 * (n : ℝ) := by
  rw [Real.log_le_iff_le_exp hx]
  calc x ≤ (20 : ℝ) ^ n := h
    _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) twenty_le_exp_three n
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Universal lower bound `1 / 5 ≤ -log (2 (exp (1 / 3) - 1))` on the cluster-expansion decay
exponent. Numerical auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`,
`t:aisgaplessefficient`, and `t:alg2`. -/
theorem neg_log_clusterBase_ge :
    (1 / 5 : ℝ) ≤ -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) := by
  have hbase : 0 < 2 * (Real.exp (1 / 3 : ℝ) - 1) :=
    mul_pos two_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
  have hexp3 : Real.exp (1 / 3 : ℝ) < 1.4 := by
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 < (1.4 : ℝ) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      simpa using Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (1.4 : ℝ) ^ 3)
    by_contra hge
    push Not at hge
    linarith only [hpow, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4) hge 3]
  have hlog : Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) ≤ Real.log (4 / 5 : ℝ) :=
    Real.log_le_log hbase (by linarith only [hexp3])
  linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]

/-- Parameterized logarithmic scale bound `log (q · ℓ) ≤ 7 S` for any positive collar length `ℓ`
bounded by `2 C_ell (η_max + 3)² S² / g` with `0 < g ≤ 1` and `0 < C_ell ≤ 10¹²`.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`, `t:aisgaplessefficient`, and
`t:alg2`, lines 1373–1437 and 1869–1878. -/
theorem log_q_mul_ell_le_of_scale {q ell : ℕ} {g etaMax C_ell : ℝ}
    (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hC_pos : 0 < C_ell) (hC_hi : C_ell ≤ 1000000000000) (hell0 : (0 : ℝ) < (ell : ℝ))
    (hell_hi : (ell : ℝ) ≤
      (2 * C_ell) * (etaMax + 3) ^ 2 * (fourthOrderLogScale q g etaMax) ^ 2 / g)
    (hS20 : 20 ≤ fourthOrderLogScale q g etaMax) :
    Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * fourthOrderLogScale q g etaMax := by
  set S := fourthOrderLogScale q g etaMax
  obtain ⟨_, hlogeS, hlogqgS, _⟩ := fourthOrderLogScale_bounds hq hg hg1 hetaMax
  have hprod : (q : ℝ) * (ell : ℝ) ≤ (2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g) := by
    have := mul_le_mul_of_nonneg_left hell_hi (by positivity : (0 : ℝ) ≤ q)
    linarith only [this, show (q : ℝ) * ((2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 / g) =
      (2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g) by ring]
  have hlogS : Real.log S ≤ S := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hS20])]
  have hlog2C : Real.log (2 * C_ell) ≤ 30 :=
    (log_le_three_mul_of_le_pow_twenty (2 * C_ell) 10 (by positivity)
      (by linarith only [hC_hi, (by norm_num : (2000000000000 : ℝ) ≤ (20 : ℝ) ^ 10)])).trans
      (by norm_num)
  calc Real.log ((q : ℝ) * (ell : ℝ))
      ≤ Real.log ((2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g)) :=
        Real.log_le_log (by positivity) hprod
    _ = Real.log (2 * C_ell) + 2 * Real.log (etaMax + 3) + 2 * Real.log S +
          Real.log ((q : ℝ) / g) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    _ ≤ 7 * S := by linarith only [hlog2C, hlogeS, hlogqgS, hlogS, hS20]

/-- Logarithmic scale bound `log (q · ℓ_tree) ≤ 7 S` for the tightened fourth-order collar length
`softLDTreeEll`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and
`t:alg2`, lines 1424–1437 and 1869–1878. -/
theorem log_q_mul_softLDTreeEll_le {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax)
    (hell_hi : (softLDTreeEll q w etaMax : ℝ) ≤
      (2000000000000 : ℝ) * (etaMax + 3) ^ 2 *
        (fourthOrderLogScale q (min w 1) etaMax) ^ 2 / min w 1)
    (hS20 : 20 ≤ fourthOrderLogScale q (min w 1) etaMax) :
    Real.log ((q : ℝ) * (softLDTreeEll q w etaMax : ℝ)) ≤
      7 * fourthOrderLogScale q (min w 1) etaMax := by
  have hg : 0 < min w 1 := lt_min hw zero_lt_one
  have hell0 : (0 : ℝ) < (softLDTreeEll q w etaMax : ℝ) := by
    have hS0 : 0 < fourthOrderLogScale q (min w 1) etaMax := by linarith only [hS20]
    exact_mod_cast Nat.ceil_pos.mpr (by positivity :
      0 < (1000000000000 : ℝ) * (etaMax + 3) ^ 2 *
        (fourthOrderLogScale q (min w 1) etaMax) ^ 2 / min w 1)
  exact log_q_mul_ell_le_of_scale hq hg (min_le_right w 1) hetaMax (C_ell := 1000000000000)
    (by norm_num) le_rfl hell0
    (by simpa only [show (2 : ℝ) * 1000000000000 = 2000000000000 by norm_num] using hell_hi) hS20

/-- Family-count logarithm bound `log Dc ≤ 581 ℓ S` for `k = ℓ²` and
`Dc = (4 k + 1) (q k)^{36 ℓ + 4 (k / ℓ)}` whenever `2 ≤ q`, `100 ≤ ℓ`, and
`log (q · ℓ) ≤ 7 S`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`,
`t:aisgaplessefficient`, and `t:alg2`. -/
theorem log_Dc_le_of_log_q_mul_ell_le {q ell : ℕ} {S : ℝ}
    (hq : 2 ≤ q) (hell100 : 100 ≤ ell)
    (hlogqell : Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * S) :
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S := by
  intro k Dc
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
  have hDform : (Dc : ℝ) = (4 * (ell : ℝ) ^ 2 + 1) * ((q : ℝ) * (ell : ℝ) ^ 2) ^ (40 * ell) := by
    have hdiv : ell ^ 2 / ell = ell := by rw [pow_two, Nat.mul_div_cancel _ (by omega)]
    dsimp only [Dc, k]
    rw [hdiv, show 36 * ell + 4 * ell = 40 * ell by omega]; push_cast; rfl
  have hfirst : 4 * (ell : ℝ) ^ 2 + 1 ≤ ((q : ℝ) * (ell : ℝ)) ^ 3 := by
    have h8 : (8 : ℝ) * (ell : ℝ) ^ 3 ≤ ((q : ℝ) * (ell : ℝ)) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (8 : ℝ) = 2 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hqR 3) (by positivity)
    have hsq : (ell : ℝ) ^ 2 ≤ (ell : ℝ) ^ 3 := by nlinarith only [hell100R, sq_nonneg (ell : ℝ)]
    have h1 : (1 : ℝ) ≤ (ell : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hell100R])
    linarith only [h8, hsq, h1]
  have hqell2 : (q : ℝ) * (ell : ℝ) ^ 2 ≤ ((q : ℝ) * (ell : ℝ)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hqR]) (sq_nonneg _)
  have hlogD1 : Real.log (Dc : ℝ) ≤ 83 * (ell : ℝ) * Real.log ((q : ℝ) * (ell : ℝ)) := by
    rw [hDform, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl1 : Real.log (4 * (ell : ℝ) ^ 2 + 1) ≤ 3 * Real.log ((q : ℝ) * (ell : ℝ)) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hfirst
    have hl2 : Real.log ((q : ℝ) * (ell : ℝ) ^ 2) ≤ 2 * Real.log ((q : ℝ) * (ell : ℝ)) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hqell2
    have hl0 : 0 ≤ Real.log ((q : ℝ) * (ell : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [hqR])
        (by linarith only [hell100R]))
    push_cast
    nlinarith only [hl1, hl2, hl0, hell100R]
  calc Real.log (Dc : ℝ) ≤ 83 * (ell : ℝ) * Real.log ((q : ℝ) * (ell : ℝ)) := hlogD1
    _ ≤ 83 * (ell : ℝ) * (7 * S) := mul_le_mul_of_nonneg_left hlogqell (by positivity)
    _ = 581 * (ell : ℝ) * S := by ring

private lemma fourthOrder_residual_le_of_scale {q ell : ℕ} {g etaMax C_ell K_res : ℝ}
    (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hC_lo : 10000000000 ≤ C_ell) (hK_lo : 1 ≤ K_res) (hK_hi : K_res ≤ 100000000)
    (hell0 : (0 : ℝ) < (ell : ℝ))
    (hell_lo : C_ell * (etaMax + 3) ^ 2 *
      (fourthOrderLogScale q g etaMax) ^ 2 / g ≤ (ell : ℝ))
    (hT_floor : 2 * (etaMax + 44) ≤
      2 * (etaMax + 44) + 8 * Real.log (192 / (g ^ 2 / (K_res * (8 * etaMax + 24)))))
    {C V : ℝ} (hC4 : C ≤ 4) (hV : V ≤ 2 * (etaMax + 44)) :
    let t := 3 * (ell : ℝ)
    let Bres := g ^ 2 / (K_res * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres := by
  intro t Bres T
  set S := fourthOrderLogScale q g etaMax
  obtain ⟨hS20, hlogeS, _, hlog_invg⟩ :
      20 ≤ S ∧ Real.log (etaMax + 3) ≤ S ∧ Real.log ((q : ℝ) / g) ≤ S ∧ Real.log (g⁻¹) ≤ S :=
    fourthOrderLogScale_bounds hq hg hg1 hetaMax
  clear_value S
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  have hK0 : 0 < K_res := by linarith only [hK_lo]
  have hC0 : 0 < C_ell := by linarith only [hC_lo]
  have hBres_pos : 0 < Bres := by dsimp only [Bres]; positivity
  have hexp : Real.exp (-(T - V) / 8) ≤ Bres / 192 := by
    calc Real.exp (-(T - V) / 8) ≤ Real.exp (-Real.log (192 / Bres)) :=
          Real.exp_le_exp.mpr (by dsimp only [T]; linarith only [hV])
      _ = Bres / 192 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hpart1 : 3 * ((8 * C) * Real.exp (-(T - V) / 8)) ≤ Bres / 2 := by
    have h8 : (8 * C) * Real.exp (-(T - V) / 8) ≤ 32 * (Bres / 192) :=
      mul_le_mul (by linarith only [hC4]) hexp (Real.exp_pos _).le (by norm_num)
    linarith only [h8]
  have hT_hi : T ≤ 14 * (etaMax + 3) * S := by
    have h192 : 192 / Bres = (1536 * K_res) * (etaMax + 3) / g ^ 2 := by
      dsimp only [Bres]
      field_simp [hg.ne', (by linarith only [hetaMax] : 8 * etaMax + 24 ≠ 0)]; ring
    have hlog1536 : Real.log (1536 * K_res) ≤ 27 :=
      (log_le_three_mul_of_le_pow_twenty (1536 * K_res) 9 (by positivity)
        (by linarith only [hK_hi, (by norm_num : (153600000000 : ℝ) ≤ (20 : ℝ) ^ 9)])).trans
        (by norm_num)
    have hlog192_le : Real.log (192 / Bres) ≤ 27 + 3 * S := by
      rw [h192, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by linarith only [hetaMax]), Real.log_pow]
      have h2 : -Real.log g = Real.log (g⁻¹) := (Real.log_inv g).symm
      norm_num; linarith only [hlog1536, hlogeS, hlog_invg, h2]
    dsimp only [T]
    nlinarith only [hlog192_le, hS20, hE3]
  have hpart2 : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres / 2 := by
    have hsimp : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) = T ^ 4 / (36 * (ell : ℝ) ^ 3) := by
      dsimp only [t]; field_simp [hell0.ne']; ring
    rw [hsimp]; dsimp only [Bres]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT0 : 0 ≤ T := by
      change 2 * (etaMax + 44) ≤ T at hT_floor; linarith only [hT_floor, hetaMax]
    have hT4 : T ^ 4 ≤ (14 * (etaMax + 3) * S) ^ 4 := pow_le_pow_left₀ hT0 hT_hi 4
    have hT4' : T ^ 4 * (K_res * (8 * etaMax + 24) * 2) ≤
        (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by
      calc T ^ 4 * (K_res * (8 * etaMax + 24) * 2)
          ≤ (14 * (etaMax + 3) * S) ^ 4 * (K_res * (8 * etaMax + 24) * 2) :=
            mul_le_mul_of_nonneg_right hT4 (by positivity)
        _ = (614656 * K_res) * (etaMax + 3) ^ 5 * S ^ 4 := by ring
        _ ≤ (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by
            gcongr; linarith only [hK_hi, (by norm_num : (61465600000000 : ℝ) ≤ (10 ^ 14 : ℝ))]
    have hell3 : C_ell ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g ^ 3 ≤ (ell : ℝ) ^ 3 := by
      simpa only [div_pow, mul_pow, ← pow_mul,
        Nat.reduceMul] using pow_le_pow_left₀ (by positivity) hell_lo 3
    have hC3 : (10 ^ 14 : ℝ) ≤ 36 * C_ell ^ 3 := by
      have hpow : (10000000000 : ℝ) ^ 3 ≤ C_ell ^ 3 := pow_le_pow_left₀ (by norm_num) hC_lo 3
      linarith only [hpow, (by norm_num : (10 ^ 14 : ℝ) ≤ 36 * (10000000000 : ℝ) ^ 3)]
    have hES : (etaMax + 3) ^ 5 * S ^ 4 ≤ (etaMax + 3) ^ 6 * S ^ 6 := by
      have hprod : (1 : ℝ) ≤ (etaMax + 3) * S ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hE3])
          (one_le_pow₀ (by linarith only [hS20]))
      calc (etaMax + 3) ^ 5 * S ^ 4 = (etaMax + 3) ^ 5 * S ^ 4 * 1 := (mul_one _).symm
        _ ≤ (etaMax + 3) ^ 5 * S ^ 4 * ((etaMax + 3) * S ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (etaMax + 3) ^ 6 * S ^ 6 := by ring
    have hRHS : (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤ g ^ 2 * (36 * (ell : ℝ) ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left hell3 (by positivity : (0 : ℝ) ≤ 36 * g ^ 2)
      have hsimpR : 36 * g ^ 2 * (C_ell ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g ^ 3) =
          36 * C_ell ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g := by field_simp [hg.ne']
      have h1 : (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤
          36 * C_ell ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g := by
        rw [le_div_iff₀ hg]
        calc (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 * g
            ≤ (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left hg1 (by positivity)
          _ = (10 ^ 14 : ℝ) * ((etaMax + 3) ^ 5 * S ^ 4) := by ring
          _ ≤ (36 * C_ell ^ 3) * ((etaMax + 3) ^ 6 * S ^ 6) :=
              mul_le_mul hC3 hES (by positivity) (by positivity)
          _ = 36 * C_ell ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 := by ring
      linarith only [h1, hmul, hsimpR]
    exact hT4'.trans hRHS
  linarith only [hpart1, hpart2]

private lemma fourthOrder_contraction_lt_of_scale {Dc ell : ℕ}
    {g S etaMax Msoft xi c0 c1 C_ell : ℝ}
    (hg : 0 < g) (hetaMax : 0 ≤ etaMax) (hS20 : 20 ≤ S) (hDc1 : 1 ≤ Dc)
    (hC_lo : 10000000000 ≤ C_ell) (hell100R : (100 : ℝ) ≤ (ell : ℝ))
    (hell_lo : C_ell * (etaMax + 3) ^ 2 * S ^ 2 / g ≤ (ell : ℝ))
    (hM_lo : etaMax + 34 ≤ Msoft) (hM_hi : Msoft ≤ 30 * (ell : ℝ))
    (hxi_pos : 0 < xi) (hxi_one : xi ≤ 1)
    (hlogD : Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S)
    (hc0 : -32 ≤ c0) (hc0_hi : c0 ≤ etaMax + 4) (hgap : g / 2 ≤ c1 - c0) :
    (Dc : ℝ) ^ 12 *
      (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
      1 / 100000 := by
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hDpos : (0 : ℝ) < (Dc : ℝ) := by exact_mod_cast hDc1
  have hratio : g / (64 * (ell : ℝ)) ≤ (c1 - c0) / (Msoft + xi - c0) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith only [hM_lo, hxi_pos, hc0_hi])]
    nlinarith only [hg, hM_hi, hxi_one, hc0, hell100R, hgap]
  have hsqrt : Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ)) ≤
      Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
    have heq : Real.sqrt (g / (64 * (ell : ℝ))) =
        Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ)) := by
      have h1 : g / (64 * (ell : ℝ)) = (g * (ell : ℝ)) / (8 * (ell : ℝ)) ^ 2 := by
        field_simp [hell0.ne']; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    exact heq ▸ Real.sqrt_le_sqrt hratio
  have hsqrt_gell : 100000 * S ≤ Real.sqrt (g * (ell : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100000 * S)]
    apply Real.sqrt_le_sqrt
    have h1 : C_ell * (etaMax + 3) ^ 2 * S ^ 2 ≤ g * (ell : ℝ) :=
      (div_le_iff₀ hg).mp hell_lo |>.trans_eq (mul_comm _ _)
    have hE2 : (1 : ℝ) ≤ (etaMax + 3) ^ 2 := one_le_pow₀ (by linarith only [hetaMax])
    calc (100000 * S) ^ 2 = (10000000000 : ℝ) * 1 * S ^ 2 := by ring
      _ ≤ C_ell * (etaMax + 3) ^ 2 * S ^ 2 := by gcongr
      _ ≤ g * (ell : ℝ) := h1
  have hexp_ge : 50000 * (ell : ℝ) * S ≤
      4 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
    rw [Nat.cast_pow]
    calc 50000 * (ell : ℝ) * S
        = 4 * (ell : ℝ) ^ 2 * ((100000 * S) / (8 * (ell : ℝ))) := by field_simp [hell0.ne']; ring
      _ ≤ 4 * (ell : ℝ) ^ 2 * (Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ))) := by gcongr
      _ ≤ 4 * (ell : ℝ) ^ 2 * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith only [Real.log_two_lt_d9]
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
  have hprod : (2000 : ℝ) ≤ (ell : ℝ) * S := by nlinarith only [hell100R, hS20]
  exact (Real.exp_le_exp.mpr (by linarith only [hlog4, hlogD, hexp_ge, hprod])).trans_lt
    exp_neg_twelve_lt_tight

/-- Parameterized uniform scalar inequalities for fourth-order soft-truncation calibrations
(`m = 4`, `t = 3 ℓ`, `k = ℓ²`) with scale factor `10¹⁰ ≤ C_ell ≤ 10¹²`, residual denominator
`1 ≤ K_res ≤ 10⁸`, and precision denominator `1 ≤ K_xi`: recovers `softLDTree_scalar_calibration`
(at `C_ell = 10¹²`, `K_res = 10⁸`, `K_xi = 4 × 10⁶`) and `fourthOrder_scalar_calibration`
(at `C_ell = 10¹⁰`, `K_res = 2 × 10⁶`, `K_xi = 8 × 10⁴`). ALVV, arXiv:1602.08828v2, Theorems
`t:aisefficient`, `t:aisgaplessefficient`, and `t:alg2`, lines 1373–1437 and 1869–1878. -/
theorem fourthOrder_scalar_calibration_of_scale {q : ℕ} {g etaMax C_ell K_res K_xi : ℝ}
    (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hC_lo : 10000000000 ≤ C_ell) (hC_hi : C_ell ≤ 1000000000000)
    (hK_res_lo : 1 ≤ K_res) (hK_res_hi : K_res ≤ 100000000)
    (hK_xi_lo : 1 ≤ K_xi) :
    let S := fourthOrderLogScale q g etaMax
    let ell := ⌈C_ell * (etaMax + 3) ^ 2 * S ^ 2 / g⌉₊
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let Bres := g ^ 2 / (K_res * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let xi := min 1 (g ^ 4 / (K_xi * (Msoft + 8)))
    20 ≤ S ∧ 100 ≤ ell ∧
      C_ell * (etaMax + 3) ^ 2 * S ^ 2 / g ≤ (ell : ℝ) ∧
      (ell : ℝ) ≤ (2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 / g ∧
      etaMax + 34 ≤ Msoft ∧ Msoft ≤ 30 * (ell : ℝ) ∧
      0 < xi ∧ xi ≤ 1 ∧ xi = g ^ 4 / (K_xi * (Msoft + 8)) ∧
      2 * (etaMax + 44) ≤ t ∧ 2 * (etaMax + 44) ≤ T ∧
      Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S ∧
      (∀ C V : ℝ, 0 ≤ C → C ≤ 4 → V ≤ 2 * (etaMax + 44) →
        3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres) ∧
      (∀ c0 c1 : ℝ, -32 ≤ c0 → c0 ≤ etaMax + 4 → g / 2 ≤ c1 - c0 →
        (Dc : ℝ) ^ 12 *
          (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
          1 / 100000) := by
  intro S ell t k Dc Msoft Bres T xi
  obtain ⟨hS20, _, _, _⟩ := fourthOrderLogScale_bounds hq hg hg1 hetaMax
  have hC0 : 0 < C_ell := by linarith only [hC_lo]
  have hK_res0 : 0 < K_res := by linarith only [hK_res_lo]
  have hK_xi0 : 0 < K_xi := by linarith only [hK_xi_lo]
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  have hS2 : (400 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
  let X : ℝ := C_ell * (etaMax + 3) ^ 2 * S ^ 2 / g
  have hbase_ge : (36000000000000 : ℝ) ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ hg]
    have hE2 : (9 : ℝ) ≤ (etaMax + 3) ^ 2 := by nlinarith only [hE3]
    calc (36000000000000 : ℝ) * g ≤ (10000000000 : ℝ) * 9 * 400 := by linarith only [hg1]
      _ ≤ C_ell * (etaMax + 3) ^ 2 * S ^ 2 := by gcongr
  have hell_lo : X ≤ (ell : ℝ) := Nat.le_ceil _
  have hell_hi : (ell : ℝ) ≤ (2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 / g := by
    have hceil : (ell : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2X : (2 * C_ell) * (etaMax + 3) ^ 2 * S ^ 2 / g = 2 * X := by dsimp only [X]; ring
    rw [h2X]; linarith only [hceil, hbase_ge]
  clear_value ell
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by linarith only [hell_lo, hbase_ge]
  have hell100 : 100 ≤ ell := by exact_mod_cast hell100R
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hE44_le_X : etaMax + 44 ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ hg]
    have hEsq : etaMax + 3 ≤ (etaMax + 3) ^ 2 := by nlinarith only [hE3]
    calc (etaMax + 44) * g ≤ 15 * (etaMax + 3) * 1 := by nlinarith only [hg1, hetaMax]
      _ ≤ C_ell * (etaMax + 3) ^ 2 * S ^ 2 := by gcongr <;> linarith only [hC_lo, hS2]
  have hlog4_ge : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog4_le : Real.log (4 : ℝ) ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith only [Real.log_two_lt_d9]
  have hM_lo : etaMax + 34 ≤ Msoft := by
    dsimp only [Msoft, t]; nlinarith only [hlog4_ge, hE44_le_X, hell_lo, hell100R]
  have hM_hi : Msoft ≤ 30 * (ell : ℝ) := by
    dsimp only [Msoft, t]; nlinarith only [hlog4_le, hell100R]
  have hM34 : 34 ≤ Msoft := by linarith only [hM_lo, hetaMax]
  have hxi_eq : xi = g ^ 4 / (K_xi * (Msoft + 8)) := min_eq_right <| by
    rw [div_le_one (by positivity)]
    have hg4 : g ^ 4 ≤ 1 := pow_le_one₀ hg.le hg1
    nlinarith only [hg4, hM34, hK_xi_lo]
  have hxi_pos : 0 < xi := by rw [hxi_eq]; positivity
  have hxi_one : xi ≤ 1 := min_le_left _ _
  have hBres_pos : 0 < Bres := by dsimp only [Bres]; positivity
  have hBres_lt : Bres < 1 := by
    dsimp only [Bres]; rw [div_lt_one (by positivity)]
    have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    nlinarith only [hg2, hetaMax, hK_res_lo]
  have hlog192 : 0 ≤ Real.log (192 / Bres) :=
    Real.log_nonneg ((one_le_div hBres_pos).mpr (by linarith only [hBres_lt]))
  have ht_floor : 2 * (etaMax + 44) ≤ t := by dsimp only [t]; linarith only [hE44_le_X, hell_lo]
  have hT_floor : 2 * (etaMax + 44) ≤ T := by dsimp only [T]; linarith only [hlog192]
  have hlogD : Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S :=
    log_Dc_le_of_log_q_mul_ell_le hq hell100
      (log_q_mul_ell_le_of_scale hq hg hg1 hetaMax hC0 hC_hi hell0 hell_hi hS20)
  have hDc1 : 1 ≤ Dc := by
    dsimp only [Dc]
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by dsimp only [k]; positivity) _)
  refine ⟨hS20, hell100, hell_lo, hell_hi, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    ht_floor, hT_floor, hlogD,
    fun C V _ hC4 hV ↦ fourthOrder_residual_le_of_scale hq hg hg1 hetaMax hC_lo hK_res_lo hK_res_hi
      hell0 hell_lo hT_floor hC4 hV,
    fun c0 c1 hc0 hc0_hi hgap ↦ fourthOrder_contraction_lt_of_scale hg hetaMax hS20 hDc1 hC_lo
      hell100R hell_lo hM_lo hM_hi hxi_pos hxi_one hlogD hc0 hc0_hi hgap⟩

/-- Uniform scalar inequalities for the tightened fourth-order merge-tree calibration (`m = 4`,
`t = 3 ℓ`, `k = ℓ²`, `g = min w 1`): scale bounds, soft-operator norm, `50×`-tightened residual
budget `Bres` and precision `ξ`, family-count exponent `log Dc ≤ 581 ℓ S`, and strict contraction
`Dc¹² Δ < 10⁻⁵`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`,
lines 1424–1437 and 1869–1878. -/
theorem softLDTree_scalar_calibration {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax) :
    let g := min w 1
    let S := fourthOrderLogScale q g etaMax
    let ell := softLDTreeEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let Bres := g ^ 2 / (100000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
    0 < g ∧ g ≤ 1 ∧ g ≤ w ∧ 20 ≤ S ∧ 100 ≤ ell ∧
      (1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g ≤ (ell : ℝ) ∧
      (ell : ℝ) ≤ (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g ∧
      etaMax + 34 ≤ Msoft ∧ Msoft ≤ 30 * (ell : ℝ) ∧
      0 < xi ∧ xi ≤ 1 ∧ xi = g ^ 4 / (4000000 * (Msoft + 8)) ∧
      2 * (etaMax + 44) ≤ t ∧ 2 * (etaMax + 44) ≤ T ∧
      Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S ∧
      (∀ C V : ℝ, 0 ≤ C → C ≤ 4 → V ≤ 2 * (etaMax + 44) →
        3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres) ∧
      (∀ c0 c1 : ℝ, -32 ≤ c0 → c0 ≤ etaMax + 4 → g / 2 ≤ c1 - c0 →
        (Dc : ℝ) ^ 12 *
          (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
          1 / 100000) := by
  have hg : 0 < min w 1 := lt_min hw zero_lt_one
  have hg1 : min w 1 ≤ 1 := min_le_right w 1
  have hgw : min w 1 ≤ w := min_le_left w 1
  obtain ⟨hS20, hell100, hell_lo, hell_hi, hrest⟩ :=
    fourthOrder_scalar_calibration_of_scale hq hg hg1 hetaMax
      (C_ell := 1000000000000) (K_res := 100000000) (K_xi := 4000000)
      (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  rw [show (2 : ℝ) * 1000000000000 = 2000000000000 by norm_num] at hell_hi
  exact ⟨hg, hg1, hgw, hS20, hell100, hell_lo, hell_hi, hrest⟩

/-- Parameterized sharp cluster-expansion truncation order and member MPO bond bound for
fourth-order soft-truncation calibrations (`m = 4`, `t = 3 ℓ`, `k = ℓ²`) with scale factor
`10¹⁰ ≤ C_ell ≤ 10¹²` and precision denominator `1 ≤ K_xi ≤ 4 × 10⁶`.
ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`, `t:aisgaplessefficient`, and `t:alg2`. -/
theorem fourthOrder_cluster_order_and_bond_of_scale {q N : ℕ} {g etaMax C_ell K_xi : ℝ}
    (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hC_lo : 10000000000 ≤ C_ell) (hC_hi : C_ell ≤ 1000000000000)
    (hK_xi_lo : 1 ≤ K_xi) (hK_xi_hi : K_xi ≤ 4000000) :
    let S := fourthOrderLogScale q g etaMax
    let ell := ⌈C_ell * (etaMax + 3) ^ 2 * S ^ 2 / g⌉₊
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (g ^ 4 / (K_xi * (Msoft + 8)))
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
    -, -, -, -, -⟩ := fourthOrder_scalar_calibration_of_scale hq hg hg1 hetaMax
      (C_ell := C_ell) (K_res := 100000000) (K_xi := K_xi)
      hC_lo hC_hi (by norm_num) le_rfl hK_xi_lo
  change 100 ≤ ell at hell100; change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change etaMax + 34 ≤ Msoft at hM_lo; change 0 < xi at hxi_pos; change xi ≤ 1 at hxi_one
  change xi = g ^ 4 / (K_xi * (Msoft + 8)) at hxi_eq
  change 20 ≤ S at hS20
  have hlog_invg : Real.log (g⁻¹) ≤ S := (fourthOrderLogScale_bounds hq hg hg1 hetaMax).2.2.2
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hK0 : 0 < K_xi := by linarith only [hK_xi_lo]
  have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
    linarith only [Real.log_le_log (by norm_num) hqR, Real.log_two_gt_d9]
  have hhw : t * (2 : ℝ) ^ 5 = 96 * (ell : ℝ) := by dsimp only [t]; ring
  have hx : 0 < xi / (t * (2 : ℝ) ^ 5) := div_pos hxi_pos (by rw [hhw]; positivity)
  have hx1 : xi / (t * (2 : ℝ) ^ 5) ≤ 1 := by
    rw [div_le_one (by rw [hhw]; positivity), hhw]; linarith only [hxi_one, hell100R]
  have hhalf_log : (xi / (t * (2 : ℝ) ^ 5)) / 2 ≤ Real.log (1 + xi / (t * (2 : ℝ) ^ 5)) := by
    have h1x : 0 < 1 + xi / (t * (2 : ℝ) ^ 5) := by linarith only [hx]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h
    have hfrac : (xi / (t * (2 : ℝ) ^ 5)) / 2 ≤ 1 - (1 + xi / (t * (2 : ℝ) ^ 5))⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀' h1x]
      nlinarith only [hx, hx1]
    linarith only [h, hfrac]
  have hratio_le : 2 * (t * (2 : ℝ) ^ 5) / xi ≤ (25000000000 : ℝ) * (ell : ℝ) ^ 2 / g ^ 4 := by
    rw [hhw, hxi_eq]
    have hsimp : 2 * (96 * (ell : ℝ)) / (g ^ 4 / (K_xi * (Msoft + 8))) =
        (192 * K_xi) * (ell : ℝ) * (Msoft + 8) / g ^ 4 := by
      field_simp [hg.ne', (by linarith only [hM_lo, hetaMax] : Msoft + 8 ≠ 0)]; ring
    rw [hsimp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hM8 : Msoft + 8 ≤ 31 * (ell : ℝ) := by linarith only [hM_hi, hell100R]
    calc (192 * K_xi) * (ell : ℝ) * (Msoft + 8)
        ≤ (192 * K_xi) * (ell : ℝ) * (31 * (ell : ℝ)) := by gcongr
      _ = (5952 * K_xi) * (ell : ℝ) ^ 2 := by ring
      _ ≤ 25000000000 * (ell : ℝ) ^ 2 := by gcongr; linarith only [hK_xi_hi]
  have hlogell : Real.log (ell : ℝ) ≤ 7 * S :=
    (Real.log_le_log hell0 (by nlinarith only [hqR, hell0])).trans
      (log_q_mul_ell_le_of_scale hq hg hg1 hetaMax (by linarith only [hC_lo]) hC_hi hell0 hell_hi
        hS20)
  clear_value xi Msoft t ell S
  have hneg_log_inner : -Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5))) ≤ 20 * S := by
    have h1 := Real.log_le_log (by positivity) hhalf_log
    have h2 : -Real.log ((xi / (t * (2 : ℝ) ^ 5)) / 2) = Real.log (2 * (t * (2 : ℝ) ^ 5) / xi) := by
      rw [← Real.log_inv]
      congr 1; field_simp [hxi_pos.ne', (by rw [hhw]; positivity : t * (2 : ℝ) ^ 5 ≠ 0)]
    have h3 : Real.log (2 * (t * (2 : ℝ) ^ 5) / xi) ≤
        Real.log (25000000000 : ℝ) + 2 * Real.log (ell : ℝ) - 4 * Real.log g := by
      calc Real.log (2 * (t * (2 : ℝ) ^ 5) / xi)
          ≤ Real.log ((25000000000 : ℝ) * (ell : ℝ) ^ 2 / g ^ 4) :=
            Real.log_le_log (by rw [hhw]; positivity) hratio_le
        _ = Real.log (25000000000 : ℝ) + 2 * Real.log (ell : ℝ) - 4 * Real.log g := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    have h4 : -Real.log g = Real.log (g⁻¹) := (Real.log_inv g).symm
    have hlog25e9 : Real.log (25000000000 : ℝ) ≤ 24 :=
      (log_le_three_mul_of_le_pow_twenty 25000000000 8 (by norm_num) (by norm_num)).trans
        (by norm_num)
    linarith only [h1, h2, h3, h4, hlog25e9, hlogell, hlog_invg, hS20]
  have hlogN : Real.log (max 1 ((N : ℝ) ^ 2)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hle : max 1 ((N : ℝ) ^ 2) ≤ ((N : ℝ) + 2) ^ 2 :=
      max_le (by nlinarith only [Nat.cast_nonneg (α := ℝ) N])
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) N])
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  have hbase_neg : (1 / 5 : ℝ) ≤ -Real.log base := neg_log_clusterBase_ge
  have hlogN_pos : (0 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have horder_le : (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S := by
    have hdiv_le : (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base) ≤
        5 * (2 * Real.log ((N : ℝ) + 2) + 20 * S) := by
      rw [div_le_iff₀ (by linarith only [hbase_neg])]
      nlinarith only [hlogN, hneg_log_inner, hbase_neg, hlogN_pos, hS20]
    dsimp only [order]; rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hlogN_pos, hS20]) ?_
    by_cases hpos : 0 ≤ (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base)
    · linarith only [(Nat.ceil_lt_add_one hpos).le, hdiv_le, hS20]
    · push Not at hpos; rw [Nat.ceil_eq_zero.mpr hpos.le, Nat.cast_zero]
      linarith only [hlogN_pos, hS20]
  refine ⟨horder_le, ?_⟩
  have horder1 : (1 : ℝ) ≤ (order : ℝ) := by exact_mod_cast le_max_left 1 _
  clear_value order
  have hB2_le : ((B + 2 : ℕ) : ℝ) ≤ 12 * (order : ℝ) ^ 2 * (q : ℝ) ^ order := by
    have hBform : ((B + 2 : ℕ) : ℝ) = 10 * (order : ℝ) ^ 2 * (q : ℝ) ^ order + 2 := by
      dsimp only [B]; push_cast; ring
    rw [hBform]
    have hqord : (1 : ℝ) ≤ (q : ℝ) ^ order := one_le_pow₀ (by linarith only [hqR])
    nlinarith only [horder1, hqord]
  have hlogB2 : Real.log ((B + 2 : ℕ) : ℝ) ≤ 11 * (order : ℝ) * Real.log (q : ℝ) := by
    have h12 : Real.log (12 : ℝ) ≤ 3 :=
      (log_le_three_mul_of_le_pow_twenty 12 1 (by norm_num) (by norm_num)).trans (by norm_num)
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
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (((B + 2) ^ k : ℕ) : ℝ))]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_pow, Real.log_pow, show (k : ℝ) = (ell : ℝ) ^ 2 by dsimp only [k]; push_cast; rfl]
  calc (ell : ℝ) ^ 2 * Real.log ((B + 2 : ℕ) : ℝ)
      ≤ (ell : ℝ) ^ 2 * (11 * (order : ℝ) * Real.log (q : ℝ)) := by gcongr
    _ = 11 * (ell : ℝ) ^ 2 * (order : ℝ) * Real.log (q : ℝ) := by ring
    _ ≤ 11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) * Real.log (q : ℝ) := by
        gcongr

end TNLean.MPS.AreaLaw.ALVV
