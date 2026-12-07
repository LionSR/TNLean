/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
import QICLean.Spectral.LowEnergy.ChebyshevViability

/-!
# Cluster bond, tight window losses, and shrinking-buffer asymptotics for the soft merge tree

This module establishes the open-MPO cluster-expansion order and bond bound, the `50×`-tightened
(`1 / 50000`) windowed and perturbation loss bounds, and the unified shrinking-buffer asymptotic
bounds for the fourth-order soft-truncated `Generate` merge-tree calibration of
`SoftLDTreeCalibration.lean` (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D_single = Dc²`).

This supports ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878).

**Scope restriction (running time and lower-estimate convention):** as in `SoftLDTreeCalibration`,
computational running time is outside scope and soft-truncation centers satisfy the one-sided
lower-estimate convention `e_j - 10 ≤ p_j ≤ e_j`. See
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.softLDTree_cluster_order_and_bond`: sharp truncation-order and
  open-MPO member-bond bound `(bond + 2)^k ≤ exp(11 ℓ² (10 log(N + 2) + 101 S) log q)`.
* `TNLean.MPS.AreaLaw.ALVV.soft_window_loss_tight_le`: `1 / 50000` windowed comparison loss at
  resolution `h = g² / (50000 (8 η + 24))`.
* `TNLean.MPS.AreaLaw.ALVV.softWindowPerturbationLoss_tight_le`: `1 / 50000` perturbation loss at
  precision `ξ ≤ g⁴ / (4000000 (M + 8))`.
* `TNLean.MPS.AreaLaw.ALVV.softLDTree_shrinking_asymptotics`: constants `C_D, C_B, C_M > 0`
  depending only on `η_max` yielding the sharp Theorem 5.9 bounds for all `L ≥ 2, q ≥ 2`,
  `0 < μ ≤ η_max`, and `w ≥ μ / (12 log(L + 2))`.
-/

open Matrix

namespace TNLean.MPS.AreaLaw.ALVV

private lemma twenty_le_exp_three_asymp : (20 : ℝ) ≤ Real.exp 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

private lemma log_le_three_mul_of_le_pow_twenty_asymp (x : ℝ) (n : ℕ) (hx : 0 < x)
    (h : x ≤ (20 : ℝ) ^ n) : Real.log x ≤ 3 * (n : ℝ) := by
  rw [Real.log_le_iff_le_exp hx]
  calc x ≤ (20 : ℝ) ^ n := h
    _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) twenty_le_exp_three_asymp n
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma log_q_mul_softLDTreeEll_le_asymp {q : ℕ} {w etaMax : ℝ}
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
    (log_le_three_mul_of_le_pow_twenty_asymp 2000000000000 10 (by norm_num) (by norm_num)).trans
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

private lemma neg_log_clusterBase_ge_tight :
    (1 / 5 : ℝ) ≤ -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) := by
  have hbase : 0 < 2 * (Real.exp (1 / 3 : ℝ) - 1) :=
    mul_pos two_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
  have hexp3 : Real.exp (1 / 3 : ℝ) < 1.4 := by
    have he : Real.exp 1 < (1.4 : ℝ) ^ 3 := by
      linarith only [Real.exp_one_lt_d9, (by norm_num : (2.7182818286 : ℝ) < (1.4 : ℝ) ^ 3)]
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 < (1.4 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; simpa using he
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4) hge 3
    linarith only [hpow, this]
  have hb45 : 2 * (Real.exp (1 / 3 : ℝ) - 1) ≤ 4 / 5 := by linarith only [hexp3]
  have hlog : Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) ≤ Real.log (4 / 5 : ℝ) :=
    Real.log_le_log hbase hb45
  have h45 : Real.log (4 / 5 : ℝ) ≤ -(1 / 5 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
    linarith only [this]
  linarith only [hlog, h45]

/-- Sharp cluster-expansion truncation order and open-MPO member-bond bound for the tightened
fourth-order merge-tree calibration (`m = 4`, `t = 3 ℓ`, `k = ℓ²`).
ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
theorem softLDTree_cluster_order_and_bond {q N : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax) :
    let g := min w 1
    let S := softLDTreeLogScale q g etaMax
    let ell := softLDTreeEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
    let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * 2 ^ 5)))) / (-Real.log base)⌉₊
    let B := ((order ^ 2 * q ^ order) * 2) * 5
    (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S ∧
      (((B + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) := by
  intro g S ell t k Msoft xi base order B
  obtain ⟨hg, hg1, _, hS20, hell100, _, hell_hi, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    -, -, -, -, -⟩ := softLDTree_scalar_calibration hq hw hetaMax
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change etaMax + 34 ≤ Msoft at hM_lo
  change 0 < xi at hxi_pos
  change xi ≤ 1 at hxi_one
  change xi = g ^ 4 / (4000000 * (Msoft + 8)) at hxi_eq
  have hell0 : (0 : ℝ) < (ell : ℝ) := by positivity
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (by norm_num) hqR; linarith only [this, Real.log_two_gt_d9]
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
  have hratio_le : 2 * (t * (2 : ℝ) ^ 5) / xi ≤ (25000000000 : ℝ) * (ell : ℝ) ^ 2 / g ^ 4 := by
    rw [hhw, hxi_eq]
    have hsimp : 2 * (96 * (ell : ℝ)) / (g ^ 4 / (4000000 * (Msoft + 8))) =
        768000000 * (ell : ℝ) * (Msoft + 8) / g ^ 4 := by
      field_simp [hg.ne', (by linarith only [hM_lo, hetaMax] : Msoft + 8 ≠ 0)]; ring
    rw [hsimp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hM8, hell0]
  have hlogqell : Real.log ((q : ℝ) * (ell : ℝ)) ≤ 7 * S :=
    log_q_mul_softLDTreeEll_le_asymp hq hw hetaMax hell_hi hS20
  have hlogell : Real.log (ell : ℝ) ≤ 7 * S :=
    (Real.log_le_log hell0 (by nlinarith only [hqR, hell0])).trans hlogqell
  have hlog_invg : Real.log (g⁻¹) ≤ S := by
    have h1 : g⁻¹ ≤ (q : ℝ) / g := by rw [inv_eq_one_div]; gcongr; linarith only [hqR]
    have hloge : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
    have h2 : Real.log (g⁻¹) ≤ Real.log ((q : ℝ) / g) := Real.log_le_log (by positivity) h1
    dsimp only [S, softLDTreeLogScale]; linarith only [h2, hloge]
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
        Real.log ((25000000000 : ℝ) * (ell : ℝ) ^ 2 / g ^ 4) :=
      Real.log_le_log (by rw [hhw]; positivity) hratio_le
    have h3rhs : Real.log ((25000000000 : ℝ) * (ell : ℝ) ^ 2 / g ^ 4) =
        Real.log (25000000000 : ℝ) + 2 * Real.log (ell : ℝ) - 4 * Real.log g := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    rw [h3rhs] at h3
    have h4 : -Real.log g = Real.log (g⁻¹) := (Real.log_inv g).symm
    have hlog25e9 : Real.log (25000000000 : ℝ) ≤ 24 :=
      (log_le_three_mul_of_le_pow_twenty_asymp 25000000000 8 (by norm_num) (by norm_num)).trans
        (by norm_num)
    linarith only [h1, h2, h3, h4, hlog25e9, hlogell, hlog_invg, hS20]
  have hlogN : Real.log (max 1 ((N : ℝ) ^ 2)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hle : max 1 ((N : ℝ) ^ 2) ≤ ((N : ℝ) + 2) ^ 2 := by
      apply max_le <;> (have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith only [hN0])
    calc Real.log (max 1 ((N : ℝ) ^ 2)) ≤ Real.log (((N : ℝ) + 2) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
  have hbase_neg : (1 / 5 : ℝ) ≤ -Real.log base := neg_log_clusterBase_ge_tight
  have hlogN_pos : (0 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have horder_le : (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S := by
    have hnum_le : Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5))) ≤
        2 * Real.log ((N : ℝ) + 2) + 20 * S := by linarith only [hlogN, hneg_log_inner]
    have hdiv_le : (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base) ≤
        5 * (2 * Real.log ((N : ℝ) + 2) + 20 * S) := by
      rw [div_le_iff₀ (by linarith only [hbase_neg])]
      have hnonneg : 0 ≤ 2 * Real.log ((N : ℝ) + 2) + 20 * S := by linarith only [hlogN_pos, hS20]
      nlinarith only [hnum_le, hbase_neg, hnonneg]
    dsimp only [order]; rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hlogN_pos, hS20]) ?_
    by_cases hpos : 0 ≤ (Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ 5)))) / (-Real.log base)
    · linarith only [(Nat.ceil_lt_add_one hpos).le, hdiv_le, hS20]
    · push Not at hpos
      rw [Nat.ceil_eq_zero.mpr hpos.le, Nat.cast_zero]; linarith only [hlogN_pos, hS20]
  refine ⟨horder_le, ?_⟩
  have horder1 : (1 : ℝ) ≤ (order : ℝ) := by exact_mod_cast le_max_left 1 _
  have hB2_le : ((B + 2 : ℕ) : ℝ) ≤ 12 * (order : ℝ) ^ 2 * (q : ℝ) ^ order := by
    have hBform : ((B + 2 : ℕ) : ℝ) = 10 * (order : ℝ) ^ 2 * (q : ℝ) ^ order + 2 := by
      dsimp only [B]; push_cast; ring
    rw [hBform]
    have hqord : (1 : ℝ) ≤ (q : ℝ) ^ order := one_le_pow₀ (by linarith only [hqR])
    nlinarith only [horder1, hqord]
  have hlogB2 : Real.log ((B + 2 : ℕ) : ℝ) ≤ 11 * (order : ℝ) * Real.log (q : ℝ) := by
    have h12 : Real.log (12 : ℝ) ≤ 3 :=
      (log_le_three_mul_of_le_pow_twenty_asymp 12 1 (by norm_num) (by norm_num)).trans (by norm_num)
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

/-- With tightened window resolution `h = g² / (50000 (8 η + 24))` (`g = min w 1`) and residual
`ρ ≤ h`, the windowed comparison loss is at most `1 / 50000` for every `0 ≤ η' ≤ η`.
Numerical auxiliary to ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient` and `t:alg2`,
lines 1446–1457 and 1869–1878. -/
theorem soft_window_loss_tight_le {w eta eta' rho : ℝ} (hw : 0 < w)
    (heta' : 0 ≤ eta') (hle : eta' ≤ eta) (hrho0 : 0 ≤ rho)
    (hrho : rho ≤ (min w 1) ^ 2 / (50000 * (8 * eta + 24))) :
    let g := min w 1
    let h := g ^ 2 / (50000 * (8 * eta + 24))
    (⌈(eta' + h) / (2 * h)⌉₊ : ℝ) * (rho + h) ^ 2 / (w / 2 + h) ^ 2 ≤ 1 / 50000 := by
  intro g h
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right w 1
  have hgw : g ≤ w := min_le_left w 1
  have heta : 0 ≤ eta := heta'.trans hle
  have hden : 0 < 50000 * (8 * eta + 24) := by positivity
  have hh : 0 < h := div_pos (by positivity) hden
  have hh1 : h ≤ 1 := by
    rw [div_le_one hden]
    have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    linarith only [hg2, heta]
  have hceil : (⌈(eta' + h) / (2 * h)⌉₊ : ℝ) ≤ (eta + h) / (2 * h) + 1 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (eta' + h) / (2 * h))
    have h2 : (eta' + h) / (2 * h) ≤ (eta + h) / (2 * h) :=
      div_le_div_of_nonneg_right (by linarith only [hle]) (by positivity)
    linarith only [h1, h2]
  have hnum : (rho + h) ^ 2 ≤ 4 * h ^ 2 := by nlinarith only [hrho0, hrho, hh]
  have hdenw : g ^ 2 / 4 ≤ (w / 2 + h) ^ 2 := by nlinarith only [hg, hgw, hh]
  have hg2 : 0 < g ^ 2 / 4 := by positivity
  calc (⌈(eta' + h) / (2 * h)⌉₊ : ℝ) * (rho + h) ^ 2 / (w / 2 + h) ^ 2
      ≤ ((eta + h) / (2 * h) + 1) * (4 * h ^ 2) / (g ^ 2 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul hceil hnum (by positivity) (by positivity))
          hg2 hdenw
    _ = (8 * h * eta + 24 * h ^ 2) / g ^ 2 := by field_simp [hg.ne', hh.ne']; ring
    _ ≤ h * (8 * eta + 24) / g ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith only [hh, hh1, heta]
    _ = 1 / 50000 := by
        dsimp only [h]
        field_simp [hg.ne', (by linarith only [heta] : 8 * eta + 24 ≠ 0)]

/-- A tightened precision `ξ ≤ g⁴ / (4000000 (M + 8))` (`g = min w 1`) makes the perturbation loss
at most `1 / 50000` for every declared band ceiling `η_max ≥ 0`, norm ceiling `M ≥ η_max + 34`,
cutoff `|c| ≤ η_max + 34`, and norm `R ≤ M + 2`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient` and `t:alg2`, lines 1446–1457 and 1869–1878. -/
theorem softWindowPerturbationLoss_tight_le {R xi w c M etaMax : ℝ}
    (hw : 0 < w) (hetaMax : 0 ≤ etaMax) (hM : etaMax + 34 ≤ M)
    (hR : R ≤ M + 2) (hc : |c| ≤ etaMax + 34) (hxi : 0 < xi) (hxi1 : xi ≤ 1)
    (hxiw : xi ≤ (min w 1) ^ 4 / (4000000 * (M + 8))) :
    softWindowPerturbationLoss R xi w c ≤ 1 / 50000 := by
  unfold softWindowPerturbationLoss
  set g := min w 1
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right w 1
  have hgw : g ≤ w := min_le_left w 1
  set X := c - min (c - 1) (-(R + xi)) with hX
  have hcabs := abs_le.mp hc
  have hX1 : X ≤ M + etaMax + 37 := by
    rcases min_choice (c - 1) (-(R + xi)) with h | h <;> rw [hX, h] <;>
      linarith only [hcabs.2, hR, hxi1, hM, hetaMax]
  have hX0 : 0 ≤ X := by
    have hmin := min_le_left (c - 1) (-(R + xi))
    rw [hX]; linarith only [hmin]
  have hceil : (⌈X / (2 * xi)⌉₊ : ℝ) ≤ X / (2 * xi) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdenw : g ^ 2 / 4 ≤ (w / 2 + xi) ^ 2 := by nlinarith only [hg, hgw, hxi]
  have hg2 : 0 < g ^ 2 / 4 := by positivity
  calc (⌈X / (2 * xi)⌉₊ : ℝ) * (2 * xi) ^ 2 / (w / 2 + xi) ^ 2
      ≤ (X / (2 * xi) + 1) * (2 * xi) ^ 2 / (g ^ 2 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hceil (by positivity)) hg2 hdenw
    _ = (8 * X * xi + 16 * xi ^ 2) / g ^ 2 := by field_simp [hg.ne', hxi.ne']; ring
    _ ≤ 8 * (M + etaMax + 39) * xi / g ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith only [hX1, hxi, hxi1]
    _ ≤ 8 * (M + etaMax + 39) * (g ^ 4 / (4000000 * (M + 8))) / g ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hxiw (by linarith only [hM, hetaMax])
    _ = (M + etaMax + 39) * g ^ 2 / (500000 * (M + 8)) := by
        have hM8 : M + 8 ≠ 0 := by linarith only [hM, hetaMax]
        field_simp [hg.ne', hM8]; ring
    _ ≤ 1 / 50000 := by
        rw [div_le_div_iff₀ (by linarith only [hM, hetaMax]) (by norm_num)]
        have hg2' : g ^ 2 ≤ 1 := by nlinarith only [hg, hg1]
        have hpos : 0 ≤ M + etaMax + 39 := by linarith only [hM, hetaMax]
        nlinarith only [hg2', hpos, hM, hetaMax]

/-- **Sharp fourth-order asymptotic bounds for low-density merge-tree schedules:** for any
declared band ceiling `η_max ≥ 0`, constants `C_D, C_B, C_M > 0` depending only on `η_max`
simultaneously bound the single-base operator count `D_single = Dc²`, the soft-approximant norm
ceiling `Msoft + xi`, and the open-MPO member bond `(bond + 2)^k` for every chain length `L ≥ 2`,
every local dimension `q ≥ 2`, every `0 < μ ≤ η_max`, and every buffer `w > 0` satisfying
`μ / (12 log(L + 2)) ≤ w` (covering both exact-margin `w = μ / (3 (⌈log₂ L⌉ + 1))` and
source-buffer `w = μ / (3 log L)`). ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient`
(lines 1424–1437) and `t:alg2` (lines 1869–1878). -/
theorem softLDTree_shrinking_asymptotics (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ (L q : ℕ) (μ w : ℝ), 2 ≤ L → 2 ≤ q → 0 < μ → μ ≤ etaMax →
        0 < w → μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w →
        let g := min w 1
        let S := softLDTreeLogScale q g etaMax
        let ell := softLDTreeEll q w etaMax
        let m : ℕ := 4
        let t := 3 * (ell : ℝ)
        let k := ell ^ 2
        let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
        let Dsingle := Dc ^ 2
        let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
        let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
        let heatWeight := t * (2 : ℝ) ^ (m + 1)
        let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
        let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
        let LL := Real.log ((L : ℝ) + 2)
        Real.log (Dsingle : ℝ) ≤ C_D * (LL / μ) * S ^ 3 ∧
          (Dsingle : ℝ) ≤ Real.exp (C_D * (LL / μ) * S ^ 3) ∧
          Msoft + xi ≤ C_M * (LL / μ) * S ^ 2 ∧
          (((bond + 2) ^ k : ℕ) : ℝ) ≤
            Real.exp (C_B * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5) := by
  let K : ℝ := (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * (etaMax + 12)
  refine ⟨1162 * K, 11 * K ^ 2 * 111, 31 * K, by positivity, by positivity, by positivity, ?_⟩
  intro L q μ w hL hq hμ hμMax hw hwlo g S ell m t k Dc Dsingle Msoft xi
    heatWeight clusterBase order bond LL
  obtain ⟨hg, _, _, hS20, hell100, _, hell_hi, _, hM_hi, _, hxi_one, _, _, _, hlogDc, _, _⟩ :=
    softLDTree_scalar_calibration hq hw hetaMax
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change xi ≤ 1 at hxi_one
  change Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S at hlogDc
  have hLL1 : 1 ≤ LL := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((L : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have hLL0 : 0 < LL := by linarith only [hLL1]
  have hinvg : g⁻¹ ≤ (etaMax + 12) * (LL / μ) := by
    rcases min_choice w 1 with h | h
    · change (min w 1)⁻¹ ≤ (etaMax + 12) * (LL / μ)
      rw [h]
      have hwinv : w⁻¹ ≤ 12 * LL / μ := by
        rw [inv_le_iff_one_le_mul₀ hw]
        have := mul_le_mul_of_nonneg_left hwlo (by positivity : 0 ≤ 12 * LL / μ)
        have hcancel : 12 * LL / μ * (μ / (12 * LL)) = 1 := by field_simp [hμ.ne', hLL0.ne']
        linarith only [this, hcancel]
      have h1 : 12 * LL / μ ≤ (etaMax + 12) * (LL / μ) := by
        have hpos : 0 ≤ LL / μ := by positivity
        nlinarith only [hetaMax, hpos, show 12 * LL / μ = 12 * (LL / μ) by ring]
      exact hwinv.trans h1
    · change (min w 1)⁻¹ ≤ (etaMax + 12) * (LL / μ)
      rw [h, inv_one]
      have h1 : 1 ≤ etaMax * (LL / μ) := by
        rw [show etaMax * (LL / μ) = (etaMax / μ) * LL by ring]
        exact one_le_mul_of_one_le_of_one_le ((one_le_div hμ).mpr hμMax) hLL1
      have hpos : 0 ≤ 12 * (LL / μ) := by positivity
      nlinarith only [h1, hpos]
  have hell_L : (ell : ℝ) ≤ K * (LL / μ) * S ^ 2 := by
    calc (ell : ℝ)
        ≤ (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * g⁻¹ := by
          simpa [div_eq_mul_inv] using hell_hi
      _ ≤ (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((etaMax + 12) * (LL / μ)) :=
          mul_le_mul_of_nonneg_left hinvg (by positivity)
      _ = K * (LL / μ) * S ^ 2 := by dsimp only [K]; ring
  have hlogDsingle : Real.log (Dsingle : ℝ) ≤ 1162 * K * (LL / μ) * S ^ 3 := by
    have h1 : Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S := by
      dsimp only [Dsingle]; rw [Nat.cast_pow, Real.log_pow]; norm_num; linarith only [hlogDc]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 1162)) (by linarith only [hS20])
    linarith only [h1, hmul, show 1162 * (K * (LL / μ) * S ^ 2) * S =
      1162 * K * (LL / μ) * S ^ 3 by ring]
  have hDpos : (0 : ℝ) < (Dsingle : ℝ) := by
    have hDc1 : 1 ≤ Dc := by
      dsimp only [Dc]
      exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by dsimp only [k]; positivity) _)
    exact_mod_cast pow_pos hDc1 2
  have hDexp : (Dsingle : ℝ) ≤ Real.exp (1162 * K * (LL / μ) * S ^ 3) := by
    rw [← Real.exp_log hDpos]; exact Real.exp_le_exp.mpr hlogDsingle
  have hMxi : Msoft + xi ≤ 31 * K * (LL / μ) * S ^ 2 := by
    have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    have h1 : Msoft + xi ≤ 31 * (ell : ℝ) := by linarith only [hM_hi, hxi_one, hell100R]
    have h2 := mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 31)
    linarith only [h1, h2, show 31 * (K * (LL / μ) * S ^ 2) = 31 * K * (LL / μ) * S ^ 2 by ring]
  have hbb := (softLDTree_cluster_order_and_bond (N := L - 1) hq hw hetaMax).2
  have hbond : (((bond + 2) ^ k : ℕ) : ℝ) ≤
      Real.exp (11 * K ^ 2 * 111 * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5) := by
    refine hbb.trans (Real.exp_le_exp.mpr ?_)
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    have hlogLm1 : Real.log (((L - 1 : ℕ) : ℝ) + 2) ≤ LL :=
      Real.log_le_log (by positivity) (by
        have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
        linarith only [this])
    have hell2 : (ell : ℝ) ^ 2 ≤ K ^ 2 * (LL ^ 2 / μ ^ 2) * S ^ 4 := by
      have hpow := pow_le_pow_left₀ (by positivity) hell_L 2
      simpa [mul_pow, div_pow, ← pow_mul] using hpow
    have hlin : 10 * Real.log (((L - 1 : ℕ) : ℝ) + 2) + 101 * S ≤ 111 * LL * S := by
      have hS1 : 1 ≤ S := by linarith only [hS20]
      nlinarith only [hlogLm1, hLL1, hS1, hS20]
    have hlogLm1_nn : 0 ≤ Real.log (((L - 1 : ℕ) : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (L - 1)])
    have h1 := mul_le_mul hell2 hlin (by linarith only [hS20, hlogLm1_nn]) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11)) hlogq0
    linarith only [h2, show 11 * (K ^ 2 * (LL ^ 2 / μ ^ 2) * S ^ 4 * (111 * LL * S)) *
        Real.log (q : ℝ) =
      11 * K ^ 2 * 111 * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5 by ring]
  exact ⟨hlogDsingle, hDexp, hMxi, hbond⟩

end TNLean.MPS.AreaLaw.ALVV
