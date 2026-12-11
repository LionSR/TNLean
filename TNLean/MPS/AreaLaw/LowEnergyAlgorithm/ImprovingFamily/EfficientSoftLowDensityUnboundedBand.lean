/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters
import QICLean.Analysis.Parameter.SoftFamilyCalibration
import QICLean.Analysis.Real.GeometricOrderPolynomialBound

/-!
# Unbounded-band calibration of the efficient soft low-density family

For fixed local dimension `q ≥ 2`, buffer `0 < w ≤ 1`, and any declared band ceiling
`η_max ≥ 0`, adding an explicit band scale `softBandScale η_max` (independent of `q`, `w`,
and the chain length `N`) to the soft-family threshold lifts the `η ≤ 34` cap of
`exists_calibrated_efficient_soft_low_density_family` to every band width `3 w ≤ η ≤ η_max`.
For fixed `w` and `η_max`, one natural scale `u ≥ 2` chosen before `N` supplies the calibrated
family of middle matrix product operators with polynomial member bond, `1 / 200` closeness on
both windows, and `D¹² Δ ≤ 10⁻⁵`.

This lifts the band-width restriction in the calibrated efficient low-density family supporting
ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437.

**Scope restriction (fixed buffer and calibration choice):** for a fixed buffer `0 < w ≤ 1`,
the scale `u` depends on `q`, `w`, and the declared band ceiling `η_max` (not on the chain
length); the shrinking buffer `w = min 1 (μ / (3 log (N + 2)))` is treated separately in
`EfficientSoftLowDensityShrinkingBuffer`. The parameters are a sufficient calibration rather
than the source's fourth-order choice, and the sharp `e^{\tilde O(\log^3 n)}` bond exponent,
the energy estimate within `1 / 2`, and the running time remain open. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.
-/

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- Natural scale floor depending only on the declared band ceiling `η_max ≥ 0`. Any scale
`u ≥ softBandScale η_max` guarantees that `T = u⁹` and `t = 3 u¹⁰` exceed the reverse-residual
floor `2 (η_max + 44)` and that the norm ceiling `M` dominates both `η_max + 34` and
`(8 η_max + 24) exp (η_max / 4)`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def softBandScale (etaMax : ℝ) : ℕ :=
  max 2 ⌈(8 * etaMax + 24) * Real.exp (etaMax / 4) + 2 * etaMax + 88⌉₊

/-- A calibrated residual bound at the floor `156 + 2 g` controls every residual with at most
four crossing terms and floor `V ≤ 2 (η_max + 44)`, up to the band factor `exp (η_max / 4)`.
Numerical auxiliary to ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1446–1457. -/
theorem soft_residual_le_of_band {C V etaMax g T R B : ℝ} (hC4 : C ≤ 4)
    (hetaMax : 0 ≤ etaMax) (hV : V ≤ 2 * (etaMax + 44)) (hg : 0 ≤ g) (hR0 : 0 ≤ R)
    (hB : 3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) + R) ≤ B) :
    3 * ((8 * C) * Real.exp (-(T - V) / 8) + R) ≤ Real.exp (etaMax / 4) * B := by
  have hexp_ge : 1 ≤ Real.exp (etaMax / 4) := Real.one_le_exp (by linarith only [hetaMax])
  have hexp_pos : 0 < Real.exp (etaMax / 4) := Real.exp_pos _
  have harg : -(T - V) / 8 ≤ etaMax / 4 + -(T - 156 - 2 * g) / 8 := by linarith only [hV, hg]
  have he : Real.exp (-(T - V) / 8) ≤
      Real.exp (etaMax / 4) * Real.exp (-(T - 156 - 2 * g) / 8) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr harg
  have hpos := Real.exp_pos (-(T - V) / 8)
  have h1 : (8 * C) * Real.exp (-(T - V) / 8) ≤
      Real.exp (etaMax / 4) * (32 * Real.exp (-(T - 156 - 2 * g) / 8)) := by
    nlinarith only [hC4, hpos, he]
  have h2 : R ≤ Real.exp (etaMax / 4) * R := by nlinarith only [hexp_ge, hR0]
  nlinarith only [h1, h2, hB, hexp_pos]

/-- A precision `ξ ≤ w⁴ / (80000 (M + 8))` makes the perturbation loss at most `1 / 1000` for
every declared band ceiling `η_max ≥ 0`, norm ceiling `M ≥ η_max + 34`, cutoff
`|c| ≤ η_max + 34`, and norm `R ≤ M + 2`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1446–1457. -/
theorem softWindowPerturbationLoss_le_of_band {R xi w c M etaMax : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) (hM : etaMax + 34 ≤ M)
    (hR : R ≤ M + 2) (hc : |c| ≤ etaMax + 34) (hxi : 0 < xi) (hxi1 : xi ≤ 1)
    (hxiw : xi ≤ w ^ 4 / (80000 * (M + 8))) :
    softWindowPerturbationLoss R xi w c ≤ 1 / 1000 := by
  unfold softWindowPerturbationLoss
  set X := c - min (c - 1) (-(R + xi)) with hX
  have hcabs := abs_le.mp hc
  have hX1 : X ≤ M + etaMax + 37 := by
    rcases min_choice (c - 1) (-(R + xi)) with h | h <;> rw [hX, h] <;>
      linarith only [hcabs.2, hR, hxi1, hM, hetaMax]
  have hX0 : 0 ≤ X := by
    have hmin := min_le_left (c - 1) (-(R + xi))
    rw [hX]
    linarith only [hmin]
  have hceil : (⌈X / (2 * xi)⌉₊ : ℝ) ≤ X / (2 * xi) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdenw : w ^ 2 / 4 ≤ (w / 2 + xi) ^ 2 := by nlinarith only [hw, hxi]
  have hw2 : 0 < w ^ 2 / 4 := by positivity
  calc (⌈X / (2 * xi)⌉₊ : ℝ) * (2 * xi) ^ 2 / (w / 2 + xi) ^ 2
      ≤ (X / (2 * xi) + 1) * (2 * xi) ^ 2 / (w ^ 2 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hceil (by positivity))
          hw2 hdenw
    _ = (8 * X * xi + 16 * xi ^ 2) / w ^ 2 := by
        field_simp [hw.ne', hxi.ne']
        ring
    _ ≤ 8 * (M + etaMax + 39) * xi / w ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [hX1, hxi, hxi1]
    _ ≤ 8 * (M + etaMax + 39) * (w ^ 4 / (80000 * (M + 8))) / w ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hxiw (by linarith only [hM, hetaMax])
    _ = (M + etaMax + 39) * w ^ 2 / (10000 * (M + 8)) := by
        have hM8 : M + 8 ≠ 0 := by linarith only [hM, hetaMax]
        field_simp [hw.ne', hM8]
        ring
    _ ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by linarith only [hM, hetaMax]) (by norm_num)]
        have hw2' : w ^ 2 ≤ 1 := by nlinarith only [hw, hw1]
        have hpos : 0 ≤ M + etaMax + 39 := by linarith only [hM, hetaMax]
        nlinarith only [hw2', hpos, hM, hetaMax]

/-- **Calibrated losses for an arbitrary declared band width.** Under the calibrated scalar data
above both the soft-family threshold and the band floor, for every `η_max ≥ 0` and every band
width `3 w ≤ η ≤ η_max`, with window resolution `h = w² / (1000 (8 η + 24))`, all conditions of
the efficient low-density family hold, the residual scales are at most `w² / (2 · 10⁶)` and at
most `h`, both closeness losses are at most `1 / 200`, and `D¹² Δ ≤ 10⁻⁵`. Numerical auxiliary
to ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1446–1457. -/
theorem soft_low_density_calibrated_losses_of_band
    {w eta etaMax mu E t T Msoft xi tau g Cc D R : ℝ} {m k : ℕ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (h3w : 3 * w ≤ eta) (heta : eta ≤ etaMax)
    (hmu30 : -30 ≤ mu) (hmuE : mu ≤ E) (hE4 : E ≤ 4) (hC0 : 0 ≤ Cc) (hC4 : Cc ≤ 4)
    (hgdef : g = w ^ 2 / 2)
    (htfloor : 2 * etaMax + 88 ≤ t) (hTfloor : 2 * etaMax + 88 ≤ T)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (htauM : tau * Msoft ≤ 1)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1)
    (hxidef : xi ≤ tau * g ^ 2 / (20000 * (Msoft + g + 8)))
    (hMband : (8 * etaMax + 24) * Real.exp (etaMax / 4) ≤ Msoft)
    (hM34 : etaMax + 34 ≤ Msoft)
    (hR : 3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) + (t / m) * (T / t) ^ m) ≤
      tau * g / 1000000)
    (hDelta : (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / (Msoft + xi + 4 + g)))) ^ 2 ≤
      1 / (D ^ 12 * Msoft ^ 10))
    (hD0 : 0 < D) (hRn : R ≤ Msoft + 2) :
    let hwin := w ^ 2 / (1000 * (8 * eta + 24))
    let eta1 := eta - 3 * w
    let eta2 := eta - w / 2
    let rhoH1 := 3 * ((8 * Cc) * Real.exp (-(T - eta1 - 3 * Cc - 12) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let rho1 := 3 * ((8 * Cc) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * Cc + 2)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let rho2 := 3 * ((8 * Cc) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * Cc + 2)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let L1 := (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let L2 := (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let c1 := mu + eta - w
    let c0 := mu + eta - 2 * w + rho1
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
    0 < hwin ∧ 2 * (eta + 30 + 3 * Cc + 2) ≤ t ∧ 2 * (eta + 30 + 3 * Cc + 2) ≤ T ∧
      eta + 3 * Cc + 12 ≤ T ∧ rho1 ≤ w ^ 2 / 2000000 ∧ rho1 < w ∧
      2 * (L2 + softWindowPerturbationLoss R xi w c1) ≤ 1 / 200 ∧
      2 * (softWindowPerturbationLoss R xi w (c0 - w / 2) + L1) ≤ 1 / 200 ∧
      D ^ 12 * Delta ≤ 1 / 100000 := by
  intro hwin eta1 eta2 rhoH1 rho1 rho2 L1 L2 c1 c0 Delta
  have hg0 : 0 ≤ g := by rw [hgdef]; positivity
  have hM34' : 34 ≤ Msoft := by linarith only [hM34, hetaMax]
  have hRrem : 0 ≤ (t / (m : ℝ)) * (T / t) ^ m := by
    have hT0 : 0 ≤ T := by linarith only [hTfloor, hetaMax]
    have ht0 : 0 ≤ t := by linarith only [htfloor, hetaMax]
    positivity
  have hrhoN (x : ℝ) : 0 ≤ 3 * ((8 * Cc) * Real.exp x + (t / (m : ℝ)) * (T / t) ^ m) := by
    have h8 := mul_nonneg (by linarith only [hC0] : (0 : ℝ) ≤ 8 * Cc) (Real.exp_pos x).le
    linarith only [h8, hRrem]
  have htau_exp : Real.exp (etaMax / 4) * tau * (8 * etaMax + 24) ≤ 1 := by
    calc Real.exp (etaMax / 4) * tau * (8 * etaMax + 24)
        = tau * ((8 * etaMax + 24) * Real.exp (etaMax / 4)) := by ring
      _ ≤ tau * Msoft := mul_le_mul_of_nonneg_left hMband htau0
      _ ≤ 1 := htauM
  have hscale_band : Real.exp (etaMax / 4) * (tau * g / 1000000) ≤
      w ^ 2 / (2000000 * (8 * etaMax + 24)) := by
    rw [hgdef, le_div_iff₀ (by positivity : 0 < 2000000 * (8 * etaMax + 24))]
    have hmul : Real.exp (etaMax / 4) * tau * (8 * etaMax + 24) * w ^ 2 ≤ 1 * w ^ 2 :=
      mul_le_mul_of_nonneg_right htau_exp (by positivity)
    linarith only [hmul]
  have hrho (V : ℝ) (hV : V ≤ 2 * (etaMax + 44)) :
      3 * ((8 * Cc) * Real.exp (-(T - V) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤
        w ^ 2 / (2000000 * (8 * etaMax + 24)) :=
    (soft_residual_le_of_band hC4 hetaMax hV hg0 hRrem hR).trans hscale_band
  have hden : 0 < 1000 * (8 * eta + 24) := by linarith only [hw, h3w]
  have hhwin : 0 < hwin := div_pos (by positivity) hden
  have hsmall_win : w ^ 2 / (2000000 * (8 * etaMax + 24)) ≤ hwin := by
    apply div_le_div_of_nonneg_left (by positivity) hden
    linarith only [heta, hetaMax]
  have hsmall_num : w ^ 2 / (2000000 * (8 * etaMax + 24)) ≤ w ^ 2 / 2000000 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith only [hetaMax]
  have hrho1_band : rho1 ≤ w ^ 2 / (2000000 * (8 * etaMax + 24)) :=
    hrho _ (by dsimp only [eta1]; linarith only [heta, hw, hC4])
  have hrho1 : rho1 ≤ w ^ 2 / 2000000 := hrho1_band.trans hsmall_num
  have hrho1' : 0 ≤ rho1 := hrhoN _
  have hw2 : w ^ 2 ≤ w := by nlinarith only [hw, hw1]
  have hL1 : L1 ≤ 1 / 1000 := soft_window_loss_le hw hw1
    (by dsimp only [eta1]; linarith only [h3w]) (by dsimp only [eta1]; linarith only [hw])
    (hrhoN _)
    (by
      have hV := hrho (eta1 + 3 * Cc + 12)
        (by dsimp only [eta1]; linarith only [heta, hetaMax, hw, hC4])
      have harg : -(T - eta1 - 3 * Cc - 12) / 8 = -(T - (eta1 + 3 * Cc + 12)) / 8 := by ring
      change 3 * ((8 * Cc) * Real.exp (-(T - eta1 - 3 * Cc - 12) / 8) +
        (t / (m : ℝ)) * (T / t) ^ m) ≤ hwin
      rw [harg]
      exact hV.trans hsmall_win)
  have hL2 : L2 ≤ 1 / 1000 := soft_window_loss_le hw hw1
    (by dsimp only [eta2]; linarith only [h3w, hw]) (by dsimp only [eta2]; linarith only [hw])
    (hrhoN _)
    ((hrho _ (by dsimp only [eta2]; linarith only [heta, hw, hC4])).trans hsmall_win)
  have hxiw : xi ≤ w ^ 4 / (80000 * (Msoft + 8)) := by
    refine hxidef.trans ?_
    have hg2 : g ^ 2 = w ^ 4 / 4 := by rw [hgdef]; ring
    rw [hg2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have h1 : tau * (w ^ 4 * (Msoft + 8)) ≤ 1 * (w ^ 4 * (Msoft + 8)) :=
      mul_le_mul_of_nonneg_right htau1 (mul_nonneg hw4 (by linarith only [hM34']))
    have h2 : 0 ≤ w ^ 4 * g := mul_nonneg hw4 hg0
    nlinarith only [h1, h2]
  have hP1 := softWindowPerturbationLoss_le_of_band (R := R) (c := c1) hw hw1 hetaMax hM34 hRn
    (by
      rw [abs_le]; constructor <;> dsimp only [c1]
      · linarith only [hmu30, h3w, hw, hetaMax]
      · linarith only [hmuE, hE4, heta, hw]) hxi hxi1 hxiw
  have hP0 := softWindowPerturbationLoss_le_of_band (R := R) (c := c0 - w / 2) hw hw1 hetaMax
    hM34 hRn
    (by
      rw [abs_le]; constructor <;> dsimp only [c0]
      · linarith only [hmu30, h3w, hw, hrho1', hetaMax]
      · linarith only [hmuE, hE4, heta, hw, hw1, hrho1, hw2]) hxi hxi1 hxiw
  have hDel : Delta ≤ 1 / (D ^ 12 * Msoft ^ 10) := by
    refine le_trans ?_ hDelta
    rw [hgdef]
    exact soft_low_density_contraction_le hw hw1 hM34' hxi.le (Nat.cast_nonneg k)
      (by dsimp only [c0, c1]; linarith only [hrho1, hw2, hw])
      (by dsimp only [c0]; linarith only [hmu30, h3w, hw, hrho1'])
      (by dsimp only [c0]; linarith only [hmuE, hE4, heta, hM34, hw, hrho1, hw2])
  have hDD : D ^ 12 * Delta ≤ 1 / 100000 := by
    have hM10 : (100000 : ℝ) ≤ Msoft ^ 10 := by
      calc (100000 : ℝ) = (10 : ℝ) ^ 5 := by norm_num
        _ ≤ (10 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ ≤ Msoft ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith only [hM34']) 10
    calc D ^ 12 * Delta ≤ D ^ 12 * (1 / (D ^ 12 * Msoft ^ 10)) :=
          mul_le_mul_of_nonneg_left hDel (by positivity)
      _ = 1 / Msoft ^ 10 := by field_simp [hD0.ne']
      _ ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hM10
  refine ⟨hhwin, by linarith only [heta, hC4, htfloor], by linarith only [heta, hC4, hTfloor],
    by linarith only [heta, hC4, hTfloor, hetaMax], hrho1, by linarith only [hrho1, hw2, hw],
    by linarith only [hL2, hP1], by linarith only [hL1, hP0], hDD⟩

private lemma tau_mul_le_one_of_one_le {D M : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    (1 / (D ^ 24 * M ^ 10)) * M ≤ 1 := by
  have hden : M ≤ D ^ 24 * M ^ 10 := by
    have hM0 : 0 ≤ M := by linarith only [hM]
    calc M = 1 * 1 * M := by ring
      _ ≤ D ^ 24 * M ^ 9 * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (one_le_pow₀ hD) (one_le_pow₀ hM) (by positivity) (by positivity)) hM0
      _ = D ^ 24 * M ^ 10 := by ring
  rw [one_div_mul_eq_div, div_le_one (by positivity)]
  exact hden

private lemma card_four_crossings_le (N a b ell : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card ≤ 4 := by
  calc (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card
      ≤ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ).card :=
        Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val + 1)
          (fun i hi ↦ by simpa using hi)
          (fun i _ j _ hij ↦ Fin.ext (by simpa using hij))
    _ ≤ 4 := Finset.card_le_four

private lemma exists_soft_bond_poly_of_scale (q u : ℕ) (hq : 2 ≤ q) (hu : 2 ≤ u)
    (xi : ℝ) (hxi : 0 < xi) :
    ∃ Cpoly ppoly : ℕ, 1 ≤ Cpoly ∧ ∀ N : ℕ,
      let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / ((3 * ((u ^ 10 : ℕ) : ℝ)) * 2 ^ (u ^ 10 + 1))))) /
        (-Real.log base)⌉₊
      let B := ((order ^ 2 * q ^ order) * 2) * (u ^ 10 + 1)
      (B + 2) ^ (u ^ 16) ≤ Cpoly * (N + 1) ^ ppoly := by
  have hbase := TNLean.MPS.AreaLaw.softHeat_base_bounds
  have hu0 : (0 : ℝ) < (u ^ 10 : ℕ) := by exact_mod_cast pow_pos (by omega : 0 < u) 10
  obtain ⟨Cpoly, ppoly, hCpoly, hGeom⟩ := Real.exists_geometric_order_polynomial_bound
    (2 * (Real.exp (1 / 3 : ℝ) - 1)) (3 * ((u ^ 10 : ℕ) : ℝ) * 2 ^ (u ^ 10 + 1)) xi
    hbase.1 hbase.2 (by positivity) hxi q (by omega) (u ^ 10 + 1) (u ^ 16)
  refine ⟨Cpoly, ppoly, hCpoly, ?_⟩
  intro N base order B
  have hGeomN := hGeom N
  change (2 * (u ^ 10 + 1) * order ^ 2 * q ^ order) ^ (2 * u ^ 16) ≤
    Cpoly * (N + 1) ^ ppoly at hGeomN
  have horder : 1 ≤ order := le_max_left _ _
  have hB2 : 2 ≤ B := by
    have h3 : 1 ≤ order ^ 2 * q ^ order :=
      Nat.mul_le_mul (one_le_pow₀ horder) (one_le_pow₀ (by omega))
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul (by omega : 2 ≤ (order ^ 2 * q ^ order) * 2) (Nat.succ_pos (u ^ 10))
  have hBform : B = 2 * (u ^ 10 + 1) * order ^ 2 * q ^ order := by dsimp only [B]; ring
  have hBstep : (B + 2) ^ (u ^ 16) ≤ B ^ (2 * u ^ 16) := by
    calc (B + 2) ^ (u ^ 16) ≤ (B * B) ^ (u ^ 16) := Nat.pow_le_pow_left (by nlinarith only [hB2]) _
      _ = (B ^ 2) ^ (u ^ 16) := by rw [pow_two]
      _ = B ^ (2 * u ^ 16) := (pow_mul B 2 _).symm
  exact hBstep.trans (hBform ▸ hGeomN)

open Classical in
/-- **Threshold-calibrated efficient soft improving family for arbitrary band width.** For any
local dimension `q ≥ 2`, buffer `0 < w ≤ 1`, declared band ceiling `η_max ≥ 0`, and natural
scale `u` above both `softFamilyThreshold q (w² / 2) 24 10 10` and `softBandScale η_max`,
every chain of length `N + 1` admits one family of middle matrix product operators chosen before
all bulk estimates and every band width `3 w ≤ η ≤ η_max`, with `1 / 200` closeness on both
windows and `D¹² Δ ≤ 10⁻⁵`. No gap is assumed. Corrected version of ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem calibrated_efficient_soft_low_density_family_of_threshold
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) (u : ℕ)
    (hthr : Real.softFamilyThreshold q (w ^ 2 / 2) 24 10 10 ≤ (u : ℝ))
    (hband : softBandScale etaMax ≤ u) :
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
    2 ≤ u ∧ 1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ 0 < xi ∧
      ∀ (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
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
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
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
                  ∃ mu : ℝ, -30 ≤ mu ∧ mu ≤ E ∧
                    ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                      let C := (crossings.card : ℝ)
                      let eta1 := eta - 3 * w
                      let rho1 := 3 * ((8 * C) *
                        Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                        (t / (m : ℝ)) * (T / t) ^ m)
                      let c1 := mu + eta - w
                      let c0 := mu + eta - 2 * w + rho1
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
  intro ell m t k T Dc Mc tau g xi
  have hu : 2 ≤ u := (le_max_left 2 _).trans hband
  have hcal := Real.soft_family_calibration_of_threshold q hq (w ^ 2 / 2) (by positivity)
    24 10 10 u hu hthr
  obtain ⟨hell, hm, hk, _htfloor, _hTfloor, _hT0, hD1, hM1, htau, htau1,
    hxi, hxi1, _hO, hR, hDelta⟩ := hcal
  have huband : (8 * etaMax + 24) * Real.exp (etaMax / 4) + 2 * etaMax + 88 ≤ (u : ℝ) := by
    have h1 : ⌈(8 * etaMax + 24) * Real.exp (etaMax / 4) + 2 * etaMax + 88⌉₊ ≤ u :=
      (le_max_right 2 _).trans hband
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have huT : (u : ℝ) ≤ T := by
    simpa only [T, pow_one] using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 9)
  have hut : (u : ℝ) ≤ t := by
    have hu10 : (u : ℝ) ≤ (u : ℝ) ^ 10 := by
      simpa only [pow_one] using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 10)
    have h0 : 0 ≤ (u : ℝ) ^ 10 := by positivity
    change (u : ℝ) ≤ 3 * ((u ^ 10 : ℕ) : ℝ)
    push_cast
    linarith only [hu10, h0]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hMs : 3 * t ≤ Mc := by
    have hell0 : 0 ≤ (ell : ℝ) := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    dsimp only [Mc]
    nlinarith only [mul_nonneg ht0 hlogm, hell0]
  have hband_pos : 0 ≤ (8 * etaMax + 24) * Real.exp (etaMax / 4) := by positivity
  have hTband : 2 * etaMax + 88 ≤ T := by linarith only [huband, huT, hband_pos]
  have htband : 2 * etaMax + 88 ≤ t := by linarith only [huband, hut, hband_pos]
  have hMband : (8 * etaMax + 24) * Real.exp (etaMax / 4) ≤ Mc := by
    linarith only [huband, hut, hMs, hetaMax]
  have hM34 : etaMax + 34 ≤ Mc := by linarith only [huband, hut, hMs, hband_pos, hetaMax]
  have htauM : tau * Mc ≤ 1 :=
    tau_mul_le_one_of_one_le (by exact_mod_cast hD1) hM1
  refine ⟨hu, hell, hm, hk, hxi, ?_⟩
  intro N a b hab hb Φ h0 h1 resultType
  unfold resultType
  intro Msoft D Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig split Tm heatWeight clusterBase order bond
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
    exists_efficient_soft_low_density_family q ell m k t xi hq hell hm hk le_rfl hxi
      N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hGhat, hError, hNorm, mu, hmu30, hmuE, hwins⟩ := hcenter p hpl hpu
  refine ⟨hGhat, hError, hNorm, mu, hmu30, hmuE, ?_⟩
  intro eta h3w heta Cc eta1 rho1 c1 c0 Thi Tlo Delta
  have hC4 : Cc ≤ 4 := by
    change ((crossings.card : ℕ) : ℝ) ≤ 4
    exact_mod_cast card_four_crossings_le N a b ell
  have hC0 : 0 ≤ Cc := Nat.cast_nonneg _
  have hGnorm : ‖G‖ ≤ Msoft + 2 := by
    linarith only [norm_le_norm_add_norm_sub' G Ghat, hNorm, hError, hxi1]
  have hD0 : (0 : ℝ) < D := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD1)
  obtain ⟨hhwin, hUt, hUT, hTo, hrho1, hrho1w, hlo1, hlo0, hDD⟩ :=
    soft_low_density_calibrated_losses_of_band (eta := eta) (etaMax := etaMax)
      (mu := mu) (E := E) (R := ‖G‖) (D := (D : ℝ)) (Cc := Cc) (m := m) (k := k)
      hw hw1 hetaMax h3w heta hmu30 hmuE hE4 hC0 hC4 rfl htband hTband htau.le htau1 htauM
      hxi hxi1 (min_le_right _ _) hMband hM34 hR hDelta hD0 hGnorm
  obtain ⟨hTlo, hHi, hLo, hview⟩ := hwins eta T _ w hhwin hw h3w hUt hUT hTo hrho1w
  exact ⟨hrho1, by convert hTlo using 0, hHi.of_le hlo1, hLo.of_le hlo0, hDD, hview⟩

open Classical in
/-- **Calibrated efficient soft improving family for an arbitrary declared band width.** For
fixed local dimension `q ≥ 2`, buffer `0 < w ≤ 1`, and any declared band ceiling `η_max ≥ 0`,
one natural scale `u ≥ 2` and a polynomial member-bond ceiling are chosen before the chain
length. For every chain, every bulk estimate, and every band width `3 w ≤ η ≤ η_max`, the two
windows of the represented approximant bracket the original bands at `E + η` and `E + η - 3 w`
with losses at most `1 / 200`, and the family improves viability between them with
`D¹² Δ ≤ 10⁻⁵`. No gap is assumed. Corrected version of ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_calibrated_efficient_soft_low_density_family_of_band
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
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
      ∃ Cpoly ppoly : ℕ, 1 ≤ Cpoly ∧ 1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ 0 < xi ∧
        (∀ N : ℕ,
          let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
            Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / (-Real.log base)⌉₊
          let B := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          (B + 2) ^ k ≤ Cpoly * (N + 1) ^ ppoly) ∧
        ∀ (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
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
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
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
                  ∃ mu : ℝ, -30 ≤ mu ∧ mu ≤ E ∧
                    ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                      let C := (crossings.card : ℝ)
                      let eta1 := eta - 3 * w
                      let rho1 := 3 * ((8 * C) *
                        Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                        (t / (m : ℝ)) * (T / t) ^ m)
                      let c1 := mu + eta - w
                      let c0 := mu + eta - 2 * w + rho1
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
  let u := max (softBandScale etaMax) ⌈Real.softFamilyThreshold q (w ^ 2 / 2) 24 10 10⌉₊
  have hband : softBandScale etaMax ≤ u := le_max_left _ _
  have hthr : Real.softFamilyThreshold q (w ^ 2 / 2) 24 10 10 ≤ (u : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨hu, hell, hm, hk, hxi, hfam⟩ :=
    calibrated_efficient_soft_low_density_family_of_threshold q hq w hw hw1 etaMax hetaMax u
      hthr hband
  obtain ⟨Cpoly, ppoly, hCpoly, hpolyb⟩ := exists_soft_bond_poly_of_scale q u hq hu _ hxi
  exact ⟨u, hu, Cpoly, ppoly, hCpoly, hell, hm, hk, hxi, hpolyb, hfam⟩

end TNLean.MPS.AreaLaw.ALVV
