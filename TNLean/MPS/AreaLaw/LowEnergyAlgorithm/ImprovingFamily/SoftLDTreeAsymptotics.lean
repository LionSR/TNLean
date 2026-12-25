/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
public import QICLean.Spectral.LowEnergy.ChebyshevViability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Star.Real

/-!
# Cluster bond, tight window losses, and shrinking-buffer asymptotics

This module establishes the open-MPO cluster-expansion order and bond bound, the shared parameter
summary, the `50×`-tightened (`1 / 50000`) windowed and perturbation loss bounds and scalar window
contraction estimates, and the unified shrinking-buffer asymptotic bounds for the fourth-order
soft-truncated `Generate` merge-tree calibration of `SoftLDTreeCalibration.lean`
(`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D_single = Dc²`).

This supports ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437),
`t:alg1` (lines 1777–1817), and `t:alg2` (lines 1869–1878).

## Main results

* `TNLean.MPS.AreaLaw.ALVV.softLDTree_cluster_order_and_bond`: sharp truncation-order and
  open-MPO member-bond bound `(bond + 2)^k ≤ exp(11 ℓ² (10 log(N + 2) + 101 S) log q)`.
* `TNLean.MPS.AreaLaw.ALVV.softLDTree_parameter_summary`: shared single-base scale, norm, count,
  and member-bond inequalities at chain length `L`.
* `TNLean.MPS.AreaLaw.ALVV.soft_window_loss_tight_le`: `1 / 50000` windowed comparison loss at
  resolution `h = g² / (50000 (8 η + 24))`.
* `TNLean.MPS.AreaLaw.ALVV.softWindowPerturbationLoss_tight_le`: `1 / 50000` perturbation loss at
  precision `ξ ≤ g⁴ / (4000000 (M + 8))`.
* `TNLean.MPS.AreaLaw.ALVV.softLDTree_window_scalar_bounds`: scalar window-loss, perturbation-loss,
  cutoff-separation, and `D_single⁶ Δ < 10⁻⁵` contraction inequalities for `3 w ≤ η ≤ η_max`.
* `TNLean.MPS.AreaLaw.ALVV.softLDTree_shrinking_asymptotics`: constants `C_D, C_B, C_M > 0`
  depending only on `η_max` yielding the sharp Theorem 5.9 bounds for all `L ≥ 2, q ≥ 2`,
  `0 < μ ≤ η_max`, and `w ≥ μ / (12 log(L + 2))`.
-/

@[expose] public section

open Matrix

namespace TNLean.MPS.AreaLaw.ALVV

/-- Sharp cluster-expansion truncation order and open-MPO member-bond bound for the tightened
fourth-order merge-tree calibration (`m = 4`, `t = 3 ℓ`, `k = ℓ²`).
ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
theorem softLDTree_cluster_order_and_bond {q N : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax) :
    let g := min w 1
    let S := fourthOrderLogScale q g etaMax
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
          Real.log (q : ℝ)) :=
  fourthOrder_cluster_order_and_bond_of_scale (C_ell := 1000000000000) (K_xi := 4000000) hq
    (lt_min hw one_pos) (min_le_right _ _) hetaMax (by norm_num) le_rfl (by norm_num) le_rfl

/-- Shared single-base parameter summary (`100 ≤ ℓ`, `2 ≤ Dc`, `2 ≤ D_single = Dc²`, `0 < ξ`,
`log D_single ≤ 1162 ℓ S`, `Msoft + ξ ≤ 31 ℓ`, and open-MPO member bond bound at chain length `L`).
Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines
1424–1437 and 1869–1878. -/
theorem softLDTree_parameter_summary {L q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax) :
    let g := min w 1
    let S := fourthOrderLogScale q g etaMax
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
    100 ≤ ell ∧ 2 ≤ Dc ∧ 2 ≤ Dsingle ∧ 0 < xi ∧
      Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S ∧
      (Dsingle : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) ∧
      Msoft + xi ≤ 31 * (ell : ℝ) ∧
      (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) := by
  intro g S ell m t k Dc Dsingle Msoft xi heatWeight clusterBase order bond
  obtain ⟨_, _, _, _, hell100, _, _, _, hM_hi, hxi_pos, hxi_one, _, _, _, hlogDc, _, _⟩ :=
    softLDTree_scalar_calibration hq hw hetaMax
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change 0 < xi at hxi_pos
  change xi ≤ 1 at hxi_one
  change Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S at hlogDc
  have hell1 : 1 ≤ ell := by omega
  have hk1 : 1 ≤ k := Nat.one_le_pow 2 ell hell1
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
  have hDc2 : 2 ≤ Dc := by
    have hqk : 2 ≤ q * k := by nlinarith only [hq, hk1]
    have hpow : 2 ≤ (q * k) ^ (36 * ell + 4 * (k / ell)) :=
      hqk.trans (Nat.le_self_pow (by omega) _)
    have h1 : 1 ≤ m * k + 1 := Nat.succ_pos _
    dsimp only [Dc]; nlinarith only [h1, hpow]
  have hDsingle2 : 2 ≤ Dsingle := by dsimp only [Dsingle]; nlinarith only [hDc2]
  have hDsingle_pos : (0 : ℝ) < (Dsingle : ℝ) := by exact_mod_cast (by omega : 0 < Dsingle)
  have hlogDsingle : Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S := by
    dsimp only [Dsingle]; rw [Nat.cast_pow, Real.log_pow]; norm_num; linarith only [hlogDc]
  have hDsingle_exp : (Dsingle : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) := by
    rw [← Real.exp_log hDsingle_pos]; exact Real.exp_le_exp.mpr hlogDsingle
  have hMxi : Msoft + xi ≤ 31 * (ell : ℝ) := by linarith only [hM_hi, hxi_one, hell100R]
  have hbond_bound : (((bond + 2) ^ k : ℕ) : ℝ) ≤
      Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
        Real.log (q : ℝ)) := by
    refine (softLDTree_cluster_order_and_bond (N := L - 1) hq hw hetaMax).2.trans
      (Real.exp_le_exp.mpr ?_)
    have hlogN : Real.log (((L - 1 : ℕ) : ℝ) + 2) ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by
        have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
        linarith only [this])
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    gcongr
  exact ⟨hell100, hDc2, hDsingle2, hxi_pos, hlogDsingle, hDsingle_exp, hMxi, hbond_bound⟩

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
        with_reducible_and_instances apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hxiw (by linarith only [hM, hetaMax])
    _ = (M + etaMax + 39) * g ^ 2 / (500000 * (M + 8)) := by
        have hM8 : M + 8 ≠ 0 := by linarith only [hM, hetaMax]
        field_simp [hg.ne', hM8]; ring
    _ ≤ 1 / 50000 := by
        rw [div_le_div_iff₀ (by linarith only [hM, hetaMax]) (by norm_num)]
        have hg2' : g ^ 2 ≤ 1 := by linarith only [hg, hg1, mul_nonneg hg.le (sub_nonneg.2 hg1)]
        have hpos : 0 ≤ M + etaMax + 39 := by linarith only [hM, hetaMax]
        nlinarith only [hg2', hpos, hM, hetaMax]

/-- Pure scalar window-loss, perturbation-loss, cutoff-separation, and strict contraction bounds
for the tightened fourth-order merge-tree calibration in the nontrivial regime `3 w ≤ η ≤ η_max`.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines
1424–1437 and 1869–1878. -/
theorem softLDTree_window_scalar_bounds {q : ℕ} {w etaMax E mu0 cc eta R : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hetaMax : 0 ≤ etaMax)
    (hE4 : E ≤ 4) (hmu30 : -30 ≤ mu0) (hmuE : mu0 ≤ E)
    (hcc0 : 0 ≤ cc) (hcc4 : cc ≤ 4)
    (heta0 : 0 ≤ eta) (hetaMax_le : eta ≤ etaMax) (h3w : 3 * w ≤ eta)
    (hR : R ≤ 3 * (3 * (softLDTreeEll q w etaMax : ℝ)) * (1 + Real.log (4 : ℝ)) +
      4 * (softLDTreeEll q w etaMax : ℝ) + 34 + 2) :
    let g := min w 1
    let ell := softLDTreeEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Dsingle := Dc ^ 2
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
    let Bres := g ^ 2 / (100000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let hwin := g ^ 2 / (50000 * (8 * eta + 24))
    let eta1 := eta - 3 * w
    let eta2 := eta - w / 2
    let rhoH1 := 3 * ((8 * cc) * Real.exp (-(T - eta1 - 3 * cc - 12) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho1 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho2 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let L1 := (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let L2 := (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let c1 := mu0 + eta - w
    let c0 := mu0 + eta - 2 * w + rho1
    0 < xi ∧ 0 < hwin ∧
      (0 ≤ eta1 ∧ 2 * (eta1 + 30 + 3 * cc + 2) ≤ t ∧ 2 * (eta1 + 30 + 3 * cc + 2) ≤ T ∧
        eta1 + 3 * cc + 12 ≤ T) ∧
      (0 ≤ eta2 ∧ 2 * (eta2 + 30 + 3 * cc + 2) ≤ t ∧ 2 * (eta2 + 30 + 3 * cc + 2) ≤ T ∧
        eta2 + 3 * cc + 12 ≤ T) ∧
      0 ≤ L2 ∧ L1 ≤ 1 / 50000 ∧ L2 ≤ 1 / 50000 ∧
      softWindowPerturbationLoss R xi w c1 ≤ 1 / 50000 ∧
      softWindowPerturbationLoss R xi w (c0 - w / 2) ≤ 1 / 50000 ∧
      c0 < c1 ∧ c1 ≤ Msoft + xi ∧
      (Dsingle : ℝ) ^ 6 *
        (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
        1 / 100000 := by
  intro g ell t k Dc Dsingle Msoft xi Bres T hwin eta1 eta2 rhoH1 rho1 rho2 L1 L2 c1 c0
  obtain ⟨hg, hg1, hgw, _, _, _, _, hM_lo, _, hxi_pos, hxi_one, hxi_eq,
    ht_floor, hT_floor, _, hres, hcontr⟩ := softLDTree_scalar_calibration hq hw hetaMax
  change etaMax + 34 ≤ Msoft at hM_lo
  change 0 < xi at hxi_pos
  change xi ≤ 1 at hxi_one
  change xi = g ^ 4 / (4000000 * (Msoft + 8)) at hxi_eq
  change 2 * (etaMax + 44) ≤ t at ht_floor
  change 2 * (etaMax + 44) ≤ T at hT_floor
  have hhwin : 0 < hwin := div_pos (by positivity) (by linarith only [heta0])
  have hU : 2 * (eta + 30 + 3 * cc + 2) ≤ 2 * (etaMax + 44) := by
    linarith only [hetaMax_le, hcc4]
  have hTorig : eta + 3 * cc + 12 ≤ T := by linarith only [hetaMax_le, hcc4, hT_floor, hetaMax]
  have hsmall_win : Bres ≤ hwin := div_le_div_of_nonneg_left (by positivity)
    (by linarith only [heta0]) (by linarith only [hetaMax_le, hetaMax])
  have hsmall_num : Bres ≤ g ^ 2 / 100000000 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hetaMax])
  have hrho1_le : rho1 ≤ Bres :=
    hres _ _ hcc0 hcc4 (by dsimp only [eta1]; linarith only [hetaMax_le, hcc4, hw])
  have hrho2_le : rho2 ≤ Bres :=
    hres _ _ hcc0 hcc4 (by dsimp only [eta2]; linarith only [hetaMax_le, hcc4, hw])
  have hrhoH1_le : rhoH1 ≤ Bres := by
    have harg : -(T - eta1 - 3 * cc - 12) / 8 = -(T - (eta1 + 3 * cc + 12)) / 8 := by ring
    change 3 * ((8 * cc) * Real.exp (-(T - eta1 - 3 * cc - 12) / 8) +
        (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres
    rw [harg]
    exact hres _ _ hcc0 hcc4 (by dsimp only [eta1]; linarith only [hetaMax_le, hetaMax, hcc4, hw])
  have hpow_nn : 0 ≤ (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ) := by
    have hT0 : 0 ≤ T := by linarith only [hT_floor, hetaMax]
    have ht0 : 0 ≤ t := by linarith only [ht_floor, hetaMax]
    positivity
  have hrho1_nn : 0 ≤ rho1 := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
  have hrho2_nn : 0 ≤ rho2 := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
  have hrhoH1_nn : 0 ≤ rhoH1 := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
  have hg2 : g ^ 2 ≤ g := by nlinarith only [hg, hg1]
  have hrho1_num : rho1 ≤ g ^ 2 / 100000000 := hrho1_le.trans hsmall_num
  have hrho1_lt : rho1 < w := by linarith only [hrho1_num, hg2, hg, hgw]
  have hL1 : L1 ≤ 1 / 50000 := soft_window_loss_tight_le hw
    (by dsimp only [eta1]; linarith only [h3w]) (by dsimp only [eta1]; linarith only [hw])
    hrhoH1_nn (hrhoH1_le.trans hsmall_win)
  have hL2 : L2 ≤ 1 / 50000 := soft_window_loss_tight_le hw
    (by dsimp only [eta2]; linarith only [h3w, hw]) (by dsimp only [eta2]; linarith only [hw])
    hrho2_nn (hrho2_le.trans hsmall_win)
  have hP1 : softWindowPerturbationLoss R xi w c1 ≤ 1 / 50000 :=
    softWindowPerturbationLoss_tight_le hw hetaMax hM_lo hR
      (by rw [abs_le]; constructor <;>
        (dsimp only [c1]; linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hetaMax]))
      hxi_pos hxi_one hxi_eq.le
  have hP0 : softWindowPerturbationLoss R xi w (c0 - w / 2) ≤ 1 / 50000 :=
    softWindowPerturbationLoss_tight_le hw hetaMax hM_lo hR
      (by rw [abs_le]; constructor <;>
        (dsimp only [c0];
          linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hrho1_nn, hrho1_lt, hetaMax]))
      hxi_pos hxi_one hxi_eq.le
  have hsep : c0 < c1 := by dsimp only [c0, c1]; linarith only [hrho1_lt]
  have hgap : g / 2 ≤ c1 - c0 := by dsimp only [c0, c1]; linarith only [hrho1_num, hg2, hg, hgw]
  have hend : c1 ≤ Msoft + xi := by
    dsimp only [c1]; linarith only [hmuE, hE4, hetaMax_le, hM_lo, hxi_pos, hw]
  have hstrict : (Dsingle : ℝ) ^ 6 *
      (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
      1 / 100000 := by
    have hD6 : (Dsingle : ℝ) ^ 6 = (Dc : ℝ) ^ 12 := by
      dsimp only [Dsingle]; rw [Nat.cast_pow, ← pow_mul]
    rw [hD6]
    exact hcontr c0 c1 (by dsimp only [c0]; linarith only [hmu30, h3w, hw, hrho1_nn])
      (by dsimp only [c0]; linarith only [hmuE, hE4, hetaMax_le, hw, hrho1_lt]) hgap
  have hL2_nn : 0 ≤ L2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have heta1 : eta1 = eta - 3 * w := rfl
  have heta2 : eta2 = eta - w / 2 := rfl
  clear hres hcontr
  clear_value L1 L2 c1 c0 rho1 rho2 rhoH1 Dsingle Dc xi Msoft hwin T Bres eta1 eta2 t
  refine ⟨hxi_pos, hhwin, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    hL2_nn, hL1, hL2, hP1, hP0, hsep, hend, hstrict⟩
  · linarith only [heta1, h3w]
  · linarith only [heta1, hU, ht_floor, hw]
  · linarith only [heta1, hU, hT_floor, hw]
  · linarith only [heta1, hTorig, hw]
  · linarith only [heta2, h3w, hw]
  · linarith only [heta2, hU, ht_floor, hw]
  · linarith only [heta2, hU, hT_floor, hw]
  · linarith only [heta2, hTorig, hw]

/-- Elementary bounds on the logarithmic scale and the collar length of the merge-tree
calibration, for every local dimension. Auxiliary to ALVV, arXiv:1602.08828v2, Theorems
`t:aisefficient`, `t:aisgaplessefficient` and `t:alg2`, lines 1373–1437 and 1869–1878. -/
theorem softLDTree_scale_bounds {q : ℕ} {w etaMax : ℝ} (hq : 1 ≤ q) (hw : 0 < w)
    (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q (min w 1) etaMax
    20 ≤ S ∧ (softLDTreeEll q w etaMax : ℝ) ≤
      (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * (min w 1)⁻¹ := by
  intro S
  have hg : 0 < min w 1 := lt_min hw one_pos
  have hS20 : 20 ≤ S := by
    have h1 : 0 ≤ Real.log ((q : ℝ) / min w 1) := Real.log_nonneg
      ((one_le_div hg).mpr ((min_le_right w 1).trans (by exact_mod_cast hq)))
    have h2 : 0 ≤ Real.log (etaMax + 3) := Real.log_nonneg (by linarith only [hetaMax])
    dsimp only [S, fourthOrderLogScale]
    linarith only [h1, h2]
  refine ⟨hS20, ?_⟩
  have hbase : 1 ≤ (1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * (min w 1)⁻¹ := by
    have h1 : 1 ≤ (etaMax + 3) ^ 2 := one_le_pow₀ (by linarith only [hetaMax])
    have h2 : 1 ≤ S ^ 2 := one_le_pow₀ (by linarith only [hS20])
    have h3 : 1 ≤ (min w 1)⁻¹ := (one_le_inv₀ hg).mpr (min_le_right w 1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2) h3
  have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hbase)
  change ((⌈(1000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / min w 1⌉₊ : ℕ) : ℝ) ≤ _
  rw [div_eq_mul_inv]
  linarith only [hceil, hbase]

/-- Logarithmic size of the merge-tree calibration at a buffer `w ≥ μ / (12 log(L + 2))`: the
collar length satisfies `ℓ ≤ K (log(L + 2) / μ) S²`, and the logarithm of the member bond is of
order `(log³(L + 2) / μ²) log q S⁵`, with `K = 2 · 10¹² (η_max + 3)² (a + 12)` for any `a ≥ 0`
with `μ ≤ a log(L + 2)`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`, lines 1424–1437 and
1869–1878. -/
theorem softLDTreeEll_shrinking_bounds {L q : ℕ} {μ w etaMax a : ℝ} (hL : 2 ≤ L) (hq : 1 ≤ q)
    (hetaMax : 0 ≤ etaMax) (hμ : 0 < μ) (ha : 0 ≤ a)
    (hμa : μ ≤ a * Real.log ((L : ℝ) + 2)) (hw : 0 < w)
    (hwlo : μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w) :
    let K : ℝ := (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * (a + 12)
    let S := fourthOrderLogScale q (min w 1) etaMax
    let ell := softLDTreeEll q w etaMax
    let LL := Real.log ((L : ℝ) + 2)
    20 ≤ S ∧ (ell : ℝ) ≤ K * (LL / μ) * S ^ 2 ∧
      11 * (ell : ℝ) ^ 2 * (10 * LL + 101 * S) * Real.log (q : ℝ) ≤
        11 * K ^ 2 * 111 * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5 := by
  intro K S ell LL
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hg : 0 < min w 1 := lt_min hw one_pos
  obtain ⟨hS20, hell_hi⟩ := softLDTree_scale_bounds hq hw hetaMax
  change 20 ≤ S at hS20
  have hLL1 : 1 ≤ LL := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (he4.trans h4)
  have hLL0 : 0 < LL := by linarith only [hLL1]
  have hinvg : (min w 1)⁻¹ ≤ (a + 12) * (LL / μ) := by
    have hpos : 0 ≤ LL / μ := by positivity
    rcases min_choice w 1 with h | h
    · have hwinv : w⁻¹ ≤ 12 * (LL / μ) := by
        rw [inv_le_comm₀ hw (by positivity)]
        exact (by field_simp : (12 * (LL / μ))⁻¹ = μ / (12 * LL)).trans_le hwlo
      rw [h]
      linarith only [hwinv, mul_nonneg ha hpos]
    · have h1 : 1 ≤ a * (LL / μ) := by
        rw [← mul_div_assoc]
        exact (one_le_div hμ).mpr hμa
      rw [h, inv_one]
      linarith only [h1, hpos]
  have hell_L : (ell : ℝ) ≤ K * (LL / μ) * S ^ 2 :=
    calc (ell : ℝ)
        ≤ (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((a + 12) * (LL / μ)) :=
          hell_hi.trans (mul_le_mul_of_nonneg_left hinvg (by positivity))
      _ = K * (LL / μ) * S ^ 2 := by dsimp only [K]; ring
  refine ⟨hS20, hell_L, ?_⟩
  have hell2 : (ell : ℝ) ^ 2 ≤ K ^ 2 * (LL ^ 2 / μ ^ 2) * S ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hell_L 2
    simpa [mul_pow, div_pow, ← pow_mul] using hpow
  have hlin : 10 * LL + 101 * S ≤ 111 * LL * S := by nlinarith only [hLL1, hS20]
  have h1 := mul_le_mul hell2 hlin (by linarith only [hS20, hLL0]) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11)) hlogq0
  linarith only [h2, show 11 * (K ^ 2 * (LL ^ 2 / μ ^ 2) * S ^ 4 * (111 * LL * S)) *
      Real.log (q : ℝ) =
    11 * K ^ 2 * 111 * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5 by ring]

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
        let S := fourthOrderLogScale q g etaMax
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
  have hLL1 : 1 ≤ Real.log ((L : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [Real.exp_one_lt_d9, h4])
  obtain ⟨hS20, hell_L, hbb⟩ := softLDTreeEll_shrinking_bounds (q := q) hL (by omega) hetaMax
    hμ hetaMax (hμMax.trans (le_mul_of_one_le_right hetaMax hLL1)) hw hwlo
  obtain ⟨hell100, _, hDsingle2, _, hlogD, _, hM, hbond⟩ :=
    softLDTree_parameter_summary (L := L) hq hw hetaMax
  have hDpos : (0 : ℝ) < (Dsingle : ℝ) := by exact_mod_cast two_pos.trans_le hDsingle2
  have hlogDsingle : Real.log (Dsingle : ℝ) ≤ 1162 * K * (LL / μ) * S ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 1162))
      (by linarith only [hS20] : 0 ≤ S)
    refine hlogD.trans (hmul.trans_eq ?_)
    dsimp only [K, LL]; ring
  refine ⟨hlogDsingle, (Real.log_le_iff_le_exp hDpos).mp hlogDsingle, ?_,
    hbond.trans (Real.exp_le_exp.mpr hbb)⟩
  have h2 := mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 31)
  refine hM.trans (h2.trans_eq ?_)
  dsimp only [K, LL]; ring

end TNLean.MPS.AreaLaw.ALVV
