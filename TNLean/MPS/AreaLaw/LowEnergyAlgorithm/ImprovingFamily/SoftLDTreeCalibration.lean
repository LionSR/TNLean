/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tightened fourth-order soft-truncation calibration for the low-density merge tree

This file establishes the tightened `1 / 10000`-accuracy scalar calibration for the fourth-order
soft-truncation improving family (`m = 4`, `t = 3 ℓ`, `k = ℓ²` at
`ℓ = ⌈10¹² (η_max + 3)² S² / g⌉₊`, where `g = min w 1` and
`S = softLDTreeLogScale q g η_max = log(q / g) + log(η_max + 3) + 20`). Tightening the
`FourthOrderSharpSoftCalibration` denominators (`Bres`, `hwin`, `xi`) by a factor of `50` lowers
the two-sided window comparison loss from `1 / 200` to `2 (1 / 50000 + 1 / 50000) = 1 / 12500 ≤
1 / 10000`—as required by the single-base merge-tree node failure bound—while preserving the sharp
fourth-order exponent `log Dc ≤ 581 ℓ S` and strict contraction `D_single⁶ Δ = Dc¹² Δ < 10⁻⁵`
(where `D_single = Dc²`). Cluster-bond, tight loss, and shrinking-buffer bounds follow in
`SoftLDTreeAsymptotics.lean`.

This supports ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878).

**Scope restriction (running time and lower-estimate convention):** as in
`FourthOrderSharpSoftCalibration`, computational running time is outside scope and soft-truncation
centers satisfy the one-sided lower-estimate convention `e_j - 10 ≤ p_j ≤ e_j`. See
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.softLDTreeLogScale`: logarithmic scale
  `log(q / g) + log(η_max + 3) + 20` (matching `fourthOrderLogScale`).
* `TNLean.MPS.AreaLaw.ALVV.softLDTreeEll`: tightened fourth-order collar length
  `⌈10¹² (η_max + 3)² S² / min w 1⌉₊`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.softLDTree_scalar_calibration`: uniform scale, norm, count, residual,
  and strict `Dc¹² Δ < 10⁻⁵` contraction inequalities at `50×`-tightened denominators.
-/

namespace TNLean.MPS.AreaLaw.ALVV

/-- Logarithmic scale factor `S(q, g, η_max) = log(q / g) + log(η_max + 3) + 20` used in the
tightened fourth-order merge-tree calibration (definitionally equal to `fourthOrderLogScale`).
ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
noncomputable def softLDTreeLogScale (q : ℕ) (g etaMax : ℝ) : ℝ :=
  Real.log ((q : ℝ) / g) + Real.log (etaMax + 3) + 20

/-- Tightened fourth-order collar length `ℓ = ⌈10¹² (η_max + 3)² S² / min w 1⌉₊` (`m = 4`,
`t = 3 ℓ`, `k = ℓ²`) supporting `1 / 10000`-accurate window closeness in the low-density merge
tree. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
noncomputable def softLDTreeEll (q : ℕ) (w etaMax : ℝ) : ℕ :=
  let g := min w 1
  ⌈(1000000000000 : ℝ) * (etaMax + 3) ^ 2 * (softLDTreeLogScale q g etaMax) ^ 2 / g⌉₊

private lemma twenty_le_exp_three : (20 : ℝ) ≤ Real.exp 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

private lemma exp_neg_twelve_lt_tight : Real.exp (-12 : ℝ) < 1 / 100000 := by
  have h12 : (100000 : ℝ) < Real.exp 12 := by
    calc (100000 : ℝ) < (20 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 3) ^ 4 := pow_le_pow_left₀ (by norm_num) twenty_le_exp_three 4
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h12

private lemma log_le_three_mul_of_le_pow_twenty (x : ℝ) (n : ℕ) (hx : 0 < x)
    (h : x ≤ (20 : ℝ) ^ n) : Real.log x ≤ 3 * (n : ℝ) := by
  rw [Real.log_le_iff_le_exp hx]
  calc x ≤ (20 : ℝ) ^ n := h
    _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) twenty_le_exp_three n
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma log_q_mul_softLDTreeEll_le {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax)
    (hell_hi : (softLDTreeEll q w etaMax : ℝ) ≤
      (2000000000000 : ℝ) * (etaMax + 3) ^ 2 *
        (softLDTreeLogScale q (min w 1) etaMax) ^ 2 / min w 1)
    (hS20 : 20 ≤ softLDTreeLogScale q (min w 1) etaMax) :
    Real.log ((q : ℝ) * (softLDTreeEll q w etaMax : ℝ)) ≤
      7 * softLDTreeLogScale q (min w 1) etaMax := by
  set g := min w 1
  set S := softLDTreeLogScale q g etaMax
  set ell := softLDTreeEll q w etaMax
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right w 1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqg : (2 : ℝ) ≤ (q : ℝ) / g := by rw [le_div_iff₀ hg]; nlinarith only [hqR, hg, hg1]
  have hlogqg : 0 ≤ Real.log ((q : ℝ) / g) := Real.log_nonneg (by linarith only [hqg])
  have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
  have hS0 : 0 < S := by linarith only [hS20]
  have hell0 : (0 : ℝ) < (ell : ℝ) := by
    have : (1 : ℝ) ≤ (ell : ℝ) := by
      have hpos : 0 < (1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g := by positivity
      exact_mod_cast Nat.ceil_pos.mpr hpos
    linarith only [this]
  have hprod : (q : ℝ) * (ell : ℝ) ≤
      (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g) := by
    have := mul_le_mul_of_nonneg_left hell_hi (by positivity : (0 : ℝ) ≤ q)
    linarith only [this, show (q : ℝ) * ((2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g) =
      (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g) by ring]
  have hlogS : Real.log S ≤ S := by linarith only [Real.log_le_sub_one_of_pos hS0]
  have hlog2e12 : Real.log (2000000000000 : ℝ) ≤ 30 :=
    (log_le_three_mul_of_le_pow_twenty 2000000000000 10 (by norm_num) (by norm_num)).trans
      (by norm_num)
  calc Real.log ((q : ℝ) * (ell : ℝ))
      ≤ Real.log ((2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((q : ℝ) / g)) :=
        Real.log_le_log (by positivity) hprod
    _ = Real.log 2000000000000 + 2 * Real.log (etaMax + 3) + 2 * Real.log S +
          Real.log ((q : ℝ) / g) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
    _ ≤ 30 + 2 * S + 2 * S + S := by
        have h1 : Real.log (etaMax + 3) ≤ S := by
          dsimp only [S, softLDTreeLogScale]; linarith only [hlogqg]
        have h2 : Real.log ((q : ℝ) / g) ≤ S := by
          dsimp only [S, softLDTreeLogScale]; linarith only [hloge]
        linarith only [hlog2e12, h1, h2, hlogS]
    _ ≤ 7 * S := by linarith only [hS20]

/-- Uniform scalar inequalities for the tightened fourth-order merge-tree calibration (`m = 4`,
`t = 3 ℓ`, `k = ℓ²`, `g = min w 1`): scale bounds, soft-operator norm, `50×`-tightened residual
budget `Bres` and precision `ξ`, family-count exponent `log Dc ≤ 581 ℓ S`, and strict contraction
`Dc¹² Δ < 10⁻⁵`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`,
lines 1424–1437 and 1869–1878. -/
theorem softLDTree_scalar_calibration {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax) :
    let g := min w 1
    let S := softLDTreeLogScale q g etaMax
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
  intro g S ell t k Dc Msoft Bres T xi
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right w 1
  have hgw : g ≤ w := min_le_left w 1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqg : (2 : ℝ) ≤ (q : ℝ) / g := by
    rw [le_div_iff₀ hg]; nlinarith only [hqR, hg, hg1]
  have hlogqg : 0 ≤ Real.log ((q : ℝ) / g) := Real.log_nonneg (by linarith only [hqg])
  have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
  have hS20 : 20 ≤ S := by dsimp only [S, softLDTreeLogScale]; linarith only [hlogqg, hloge]
  have hS0 : 0 < S := by linarith only [hS20]
  have hE3 : (3 : ℝ) ≤ etaMax + 3 := by linarith only [hetaMax]
  let X : ℝ := (1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g
  have hbase_ge : (3600000000000000 : ℝ) ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hg]
    have hE2 : (9 : ℝ) ≤ (etaMax + 3) ^ 2 := by nlinarith only [hE3]
    have hS2 : (400 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
    nlinarith only [hE2, hS2, hg, hg1]
  have hell_lo : X ≤ (ell : ℝ) := Nat.le_ceil _
  have hell_hi : (ell : ℝ) ≤ (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g := by
    have hceil : (ell : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2X : (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / g = 2 * X := by
      dsimp only [X]; ring
    rw [h2X]; linarith only [hceil, hbase_ge]
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by linarith only [hell_lo, hbase_ge]
  have hell100 : 100 ≤ ell := by exact_mod_cast hell100R
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell100R]
  have hlog4_ge : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog4_le : Real.log (4 : ℝ) ≤ 7 / 5 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num; linarith only [Real.log_two_lt_d9]
  have hM_lo : etaMax + 34 ≤ Msoft := by
    have hEllE : etaMax ≤ (ell : ℝ) := by
      have h1 : etaMax + 3 ≤ X := by
        dsimp only [X]; rw [le_div_iff₀ hg]
        have hS2 : (400 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
        nlinarith only [hE3, hS2, hg, hg1]
      linarith only [h1, hell_lo]
    dsimp only [Msoft, t]; nlinarith only [hlog4_ge, hEllE, hell100R]
  have hM_hi : Msoft ≤ 30 * (ell : ℝ) := by
    dsimp only [Msoft, t]; nlinarith only [hlog4_le, hell100R]
  have hM34 : 34 ≤ Msoft := by linarith only [hM_lo, hetaMax]
  have hxi_le : g ^ 4 / (4000000 * (Msoft + 8)) ≤ 1 := by
    rw [div_le_one (by linarith only [hM34])]
    have hg4 : g ^ 4 ≤ 1 := pow_le_one₀ hg.le hg1
    linarith only [hg4, hM34]
  have hxi_eq : xi = g ^ 4 / (4000000 * (Msoft + 8)) := min_eq_right hxi_le
  have hxi_pos : 0 < xi := by rw [hxi_eq]; positivity
  have hxi_one : xi ≤ 1 := min_le_left _ _
  have hBres_pos : 0 < Bres := by dsimp only [Bres]; positivity
  have hBres_lt : Bres < 1 := by
    dsimp only [Bres]; rw [div_lt_one (by linarith only [hetaMax])]
    have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    linarith only [hg2, hetaMax]
  have hlog192 : 0 ≤ Real.log (192 / Bres) :=
    Real.log_nonneg ((one_le_div hBres_pos).mpr (by linarith only [hBres_lt]))
  have ht_floor : 2 * (etaMax + 44) ≤ t := by
    have h1 : etaMax + 44 ≤ X := by
      dsimp only [X]; rw [le_div_iff₀ hg]
      have hS2 : (400 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
      nlinarith only [hE3, hS2, hg, hg1]
    dsimp only [t]; linarith only [h1, hell_lo]
  have hT_floor : 2 * (etaMax + 44) ≤ T := by dsimp only [T]; linarith only [hlog192]
  have hlogqell : Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * S :=
    log_q_mul_softLDTreeEll_le hq hw hetaMax hell_hi hS20
  have hlogD : Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S := by
    have hdiv : k / ell = ell := by
      dsimp only [k]; rw [pow_two, Nat.mul_div_cancel _ (by omega)]
    have hDform : (Dc : ℝ) = (4 * (ell : ℝ) ^ 2 + 1) * ((q : ℝ) * (ell : ℝ) ^ 2) ^ (40 * ell) := by
      dsimp only [Dc, k]
      rw [show ell ^ 2 / ell = ell from hdiv, show 36 * ell + 4 * ell = 40 * ell by omega]
      push_cast; rfl
    have hfirst : 4 * (ell : ℝ) ^ 2 + 1 ≤ ((q : ℝ) * (ell : ℝ)) ^ 3 := by
      have h1 : (8 : ℝ) ≤ (q : ℝ) ^ 3 :=
        (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hqR 3
      have h2 : (8 : ℝ) * (ell : ℝ) ^ 3 ≤ ((q : ℝ) * (ell : ℝ)) ^ 3 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : 4 * (ell : ℝ) ^ 2 + 1 ≤ 8 * (ell : ℝ) ^ 3 := by
        have hsq : (ell : ℝ) ^ 2 ≤ (ell : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left (by linarith only [hell100R] : (1 : ℝ) ≤ ell)
            (sq_nonneg (ell : ℝ))
          linarith only [this, show (ell : ℝ) ^ 2 * ell = (ell : ℝ) ^ 3 by ring]
        nlinarith only [hsq, hell100R]
      linarith only [h2, h3]
    have hqell2 : (q : ℝ) * (ell : ℝ) ^ 2 ≤ ((q : ℝ) * (ell : ℝ)) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hqR]) (sq_nonneg _)
    have hlogD1 : Real.log (Dc : ℝ) ≤ 83 * (ell : ℝ) * Real.log ((q : ℝ) * (ell : ℝ)) := by
      rw [hDform, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hl1 : Real.log (4 * (ell : ℝ) ^ 2 + 1) ≤ 3 * Real.log ((q : ℝ) * (ell : ℝ)) := by
        calc Real.log (4 * (ell : ℝ) ^ 2 + 1)
            ≤ Real.log (((q : ℝ) * (ell : ℝ)) ^ 3) := Real.log_le_log (by positivity) hfirst
          _ = 3 * Real.log ((q : ℝ) * (ell : ℝ)) := by rw [Real.log_pow]; norm_num
      have hl2 : Real.log ((q : ℝ) * (ell : ℝ) ^ 2) ≤ 2 * Real.log ((q : ℝ) * (ell : ℝ)) := by
        calc Real.log ((q : ℝ) * (ell : ℝ) ^ 2)
            ≤ Real.log (((q : ℝ) * (ell : ℝ)) ^ 2) := Real.log_le_log (by positivity) hqell2
          _ = 2 * Real.log ((q : ℝ) * (ell : ℝ)) := by rw [Real.log_pow]; norm_num
      have hl0 : 0 ≤ Real.log ((q : ℝ) * (ell : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hqR, hell100R])
      have h3e : 3 * Real.log ((q : ℝ) * (ell : ℝ)) ≤
          3 * (ell : ℝ) * Real.log ((q : ℝ) * (ell : ℝ)) := by nlinarith only [hl0, hell100R]
      push_cast; nlinarith only [hl1, hl2, h3e, hell0]
    calc Real.log (Dc : ℝ) ≤ 83 * (ell : ℝ) * Real.log ((q : ℝ) * (ell : ℝ)) := hlogD1
      _ ≤ 83 * (ell : ℝ) * (7 * S) := mul_le_mul_of_nonneg_left hlogqell (by positivity)
      _ = 581 * (ell : ℝ) * S := by ring
  refine ⟨hg, hg1, hgw, hS20, hell100, hell_lo, hell_hi, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    ht_floor, hT_floor, hlogD, ?_, ?_⟩
  · intro C V hC0 hC4 hV
    have hexp : Real.exp (-(T - V) / 8) ≤ Bres / 192 := by
      have harg : -(T - V) / 8 ≤ -Real.log (192 / Bres) := by dsimp only [T]; linarith only [hV]
      calc Real.exp (-(T - V) / 8) ≤ Real.exp (-Real.log (192 / Bres)) := Real.exp_le_exp.mpr harg
        _ = (192 / Bres)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = Bres / 192 := by rw [inv_div]
    have hpart1 : 3 * ((8 * C) * Real.exp (-(T - V) / 8)) ≤ Bres / 2 := by
      have h8 : (8 * C) * Real.exp (-(T - V) / 8) ≤ 32 * (Bres / 192) :=
        mul_le_mul (by linarith only [hC4]) hexp (Real.exp_pos _).le (by norm_num)
      linarith only [h8]
    have hT_hi : T ≤ 14 * (etaMax + 3) * S := by
      have h192 : 192 / Bres = 153600000000 * (etaMax + 3) / g ^ 2 := by
        dsimp only [Bres]
        field_simp [hg.ne', (by linarith only [hetaMax] : 8 * etaMax + 24 ≠ 0)]; ring
      have hlog_invg : Real.log (g⁻¹) ≤ S := by
        have h1 : g⁻¹ ≤ (q : ℝ) / g := by rw [inv_eq_one_div]; gcongr; linarith only [hqR]
        have h2 : Real.log (g⁻¹) ≤ Real.log ((q : ℝ) / g) := Real.log_le_log (by positivity) h1
        dsimp only [S, softLDTreeLogScale]; linarith only [h2, hloge]
      have hlog1536 : Real.log (153600000000 : ℝ) ≤ 27 :=
        (log_le_three_mul_of_le_pow_twenty 153600000000 9 (by norm_num) (by norm_num)).trans
          (by norm_num)
      have hlog192_le : Real.log (192 / Bres) ≤ 27 + 3 * S := by
        rw [h192, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by linarith only [hetaMax]), Real.log_pow]
        have h1 : Real.log (etaMax + 3) ≤ S := by
          dsimp only [S, softLDTreeLogScale]; linarith only [hlogqg]
        have h2 : -Real.log g = Real.log (g⁻¹) := (Real.log_inv g).symm
        norm_num; linarith only [hlog1536, h1, hlog_invg, h2]
      dsimp only [T]; nlinarith only [hlog192_le, hS20, hE3]
    have hpart2 : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres / 2 := by
      have hsimp : 3 * ((t / (4 : ℝ)) * (T / t) ^ 4) = T ^ 4 / (36 * (ell : ℝ) ^ 3) := by
        dsimp only [t]; field_simp [hell0.ne']; ring
      rw [hsimp]; dsimp only [Bres]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hT4 : T ^ 4 ≤ (14 * (etaMax + 3) * S) ^ 4 :=
        pow_le_pow_left₀ (by linarith only [hT_floor, hetaMax]) hT_hi 4
      have hT4' : T ^ 4 * (100000000 * (8 * etaMax + 24) * 2) ≤
          (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by
        have hnum : (14 * (etaMax + 3) * S) ^ 4 * (100000000 * (8 * etaMax + 24) * 2) =
            (61465600000000 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 := by ring
        have hmul := mul_le_mul_of_nonneg_right hT4
          (by linarith only [hetaMax] : (0 : ℝ) ≤ 100000000 * (8 * etaMax + 24) * 2)
        have hpos : 0 ≤ (etaMax + 3) ^ 5 * S ^ 4 := by positivity
        nlinarith only [hmul, hnum, hpos]
      have hell3 : (1000000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g ^ 3 ≤
          (ell : ℝ) ^ 3 := by
        have hpow := pow_le_pow_left₀ (by positivity) hell_lo 3
        dsimp only [X] at hpow
        simpa [mul_pow, div_pow, ← pow_mul] using hpow
      have hRHS : (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤ g ^ 2 * (36 * (ell : ℝ) ^ 3) := by
        have hmul := mul_le_mul_of_nonneg_left hell3 (by positivity : (0 : ℝ) ≤ 36 * g ^ 2)
        have hsimpR : 36 * g ^ 2 *
            ((1000000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g ^ 3) =
            36 * (1000000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g := by
          field_simp [hg.ne']
        have h1 : (10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4 ≤
            36 * (1000000000000 : ℝ) ^ 3 * (etaMax + 3) ^ 6 * S ^ 6 / g := by
          rw [le_div_iff₀ hg]
          have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
          have hES : (etaMax + 3) ^ 5 * S ^ 4 ≤ (etaMax + 3) ^ 6 * S ^ 6 := by
            have hprod : (1 : ℝ) ≤ (etaMax + 3) * S ^ 2 := by nlinarith only [hE3, hS2]
            have := mul_le_mul_of_nonneg_left hprod
              (by positivity : 0 ≤ (etaMax + 3) ^ 5 * S ^ 4)
            linarith only [this, show (etaMax + 3) ^ 5 * S ^ 4 * ((etaMax + 3) * S ^ 2) =
              (etaMax + 3) ^ 6 * S ^ 6 by ring]
          have hgle : g * ((10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4) ≤
              1 * ((10 ^ 14 : ℝ) * (etaMax + 3) ^ 5 * S ^ 4) :=
            mul_le_mul_of_nonneg_right hg1 (by positivity)
          nlinarith only [hgle, hES, (by positivity : 0 ≤ (etaMax + 3) ^ 6 * S ^ 6)]
        linarith only [h1, hmul, hsimpR]
      exact hT4'.trans hRHS
    linarith only [hpart1, hpart2]
  · intro c0 c1 hc0 hc0_hi hgap
    have hDpos : (0 : ℝ) < (Dc : ℝ) := by
      have : 1 ≤ Dc := by
        dsimp only [Dc]
        exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by dsimp only [k]; positivity) _)
      exact_mod_cast this
    have hden_le : Msoft + xi - c0 ≤ 32 * (ell : ℝ) := by
      linarith only [hM_hi, hxi_one, hc0, hell100R]
    have hden_pos : 0 < Msoft + xi - c0 := by linarith only [hM_lo, hxi_pos, hc0_hi]
    have hratio : g / (64 * (ell : ℝ)) ≤ (c1 - c0) / (Msoft + xi - c0) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith only [hgap, hden_le, hg, hell0]
    have hsqrt : Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ)) ≤
        Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
      have heq : Real.sqrt (g / (64 * (ell : ℝ))) =
          Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ)) := by
        have h1 : g / (64 * (ell : ℝ)) = (g * (ell : ℝ)) / (8 * (ell : ℝ)) ^ 2 := by
          field_simp [hell0.ne']; ring
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      rw [← heq]; exact Real.sqrt_le_sqrt hratio
    have hgell : (1000000 * S) ^ 2 ≤ g * (ell : ℝ) := by
      have h1 : (1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 ≤ g * (ell : ℝ) :=
        (div_le_iff₀ hg).mp hell_lo |>.trans_eq (mul_comm _ _)
      have hE2 : (1 : ℝ) ≤ (etaMax + 3) ^ 2 := by nlinarith only [hE3]
      nlinarith only [h1, hE2, sq_nonneg S]
    have hsqrt_gell : 1000000 * S ≤ Real.sqrt (g * (ell : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000000 * S)]
      exact Real.sqrt_le_sqrt hgell
    have hexp_ge : 500000 * (ell : ℝ) * S ≤
        4 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) := by
      have hk_eq : (k : ℝ) = (ell : ℝ) ^ 2 := by dsimp only [k]; push_cast; rfl
      rw [hk_eq]
      calc 500000 * (ell : ℝ) * S
          = 4 * (ell : ℝ) ^ 2 * ((1000000 * S) / (8 * (ell : ℝ))) := by
            field_simp [hell0.ne']; ring
        _ ≤ 4 * (ell : ℝ) ^ 2 * (Real.sqrt (g * (ell : ℝ)) / (8 * (ell : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsqrt_gell (by positivity)) (by positivity)
        _ ≤ 4 * (ell : ℝ) ^ 2 * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by linarith only [hlog4_le]
    have hrewrite : (Dc : ℝ) ^ 12 *
        (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 =
        Real.exp (Real.log 4 + 12 * Real.log (Dc : ℝ) -
          4 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0))) := by
      have hD12 : (Dc : ℝ) ^ 12 = Real.exp (12 * Real.log (Dc : ℝ)) := by
        rw [← Real.exp_log hDpos, ← Real.exp_nat_mul]; norm_num
      have hsq : (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 =
          Real.exp (Real.log 4 + (-4 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) := by
        rw [mul_pow, ← Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num; ring_nf
      rw [hD12, hsq, ← Real.exp_add]; congr 1; ring
    rw [hrewrite]
    have harg : Real.log 4 + 12 * Real.log (Dc : ℝ) -
        4 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)) ≤ -12 := by
      nlinarith only [hlog4, hlogD, hexp_ge, hell100R, hS20]
    exact (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twelve_lt_tight

end TNLean.MPS.AreaLaw.ALVV
