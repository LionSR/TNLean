/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Entropy.Cut.RegionalViability
import QICLean.Spectral.LowEnergy.RitzGroundSpaceCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FrustrationFreeImprovingFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.BalancedIntervalTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds

/-!
# Half-scale frustration-free parameters and improving family for the printed `D s²` node bound

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, runs the merge tree with the
frustration-free improving family of Theorem `t:aisff`, lines 1580–1609, to obtain per-node
dimension `D s²`. Applying whole rounds of a `D²`-sized family incurs an odd-round factor-`D`
overhead (`merge_rounds_lt_of_odd`).

This module couples the outer scale `(ℓ, D)` (`A = 2 A₀ + 2`, `ℓ = ⌈A u² / g⌉₊`,
`D = (d ℓ²)^{22 ℓ}`) with the half-scale `(ℓ', D')` (`ℓ' = ⌈A₀ u² / g⌉₊`,
`D' = (d ℓ'²)^{22 ℓ'}`) built from `Real.exists_dg_scalar_parameters 720 0`:

* `2 ℓ' ≤ ℓ ≤ 3 ℓ'`, so every long interval of length greater than `4 ℓ` has length greater than
  `4 ℓ'` and `D'² ≤ D`, giving a half-scale frustration-free improving family of at most `D'² ≤ D`
  operators whose cutwise operator Schmidt rank is at most `(d² + 4)^{ℓ'² + 1} ≤ (d² + 4)^{ℓ² + 1}`;
* `D⁶ ≤ D'³⁶`, so evaluating the half-scale Chebyshev tradeoff at `9 · (160 ℓ') = 1440 ℓ'` gives
  `D⁶ Δ' ≤ 10⁻⁵`.

**Local fix (norm of the replaced chain and bond dimension):** the half-scale improving family is
constructed by the three-region Chebyshev filter of Theorem `t:aisff`, whose untruncated windows
give norm up to `4 ℓ' + 6` and cutwise operator Schmidt rank at most
`(d² + 4)^{ℓ'² + 1} ≤ (d² + 4)^{ℓ² + 1}`. See `docs/paper-gaps/alvv16_ff_truncated_norm.tex`.

**Local fix (viability boundary):** the improvement `Δ'^k / (1 - δ)²` is stated for viability error
`δ < 1`, where it is defined; see
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.
-/

open ManyBody (interval)
open Matrix
open scoped InnerProductSpace TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- Scalar parameter coupling between the outer scale `(ℓ, D)` and the half-scale `(ℓ', D')` for
the frustration-free improving family: taking `A₀` from `Real.exists_dg_scalar_parameters 720 0`
and setting `A = 2 A₀ + 2` gives `2 ℓ' ≤ ℓ ≤ 3 ℓ'`, `D'² ≤ D`, the standard logarithmic bounds on
`D` and `(d² + 4)^{ℓ² + 1}`, and the single-base Chebyshev budget `D⁶ Δ' ≤ 10⁻⁵` at
`Δ' = 4 exp(-4 ℓ'² √((4 g / 5) / (160 ℓ')))`. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem `t:aisff`, lines 1580–1609, and Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ff_half_scale_scalar_parameters :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (d : ℕ) (g : ℝ), 2 ≤ d → 0 < g → g ≤ 1 →
      let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
      let ℓ : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (d * ℓ ^ 2) ^ (22 * ℓ)
      ∃ ℓ' : ℕ,
        let D' : ℕ := (d * ℓ' ^ 2) ^ (22 * ℓ')
        let Δ' : ℝ := 4 * Real.exp (-(4 * (ℓ' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (160 * ℓ'))))
        21 ≤ ℓ' ∧ 21 ≤ ℓ ∧ 2 * ℓ' ≤ ℓ ∧ ℓ ≤ 3 * ℓ' ∧ 2 ≤ D ∧ D' ^ 2 ≤ D ∧
        Real.log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g * u ^ 3 ∧
        Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (A + 1) ^ 2 / g ^ 2 * u ^ 5 ∧
        0 < Δ' ∧ (D : ℝ) ^ 6 * Δ' ≤ 1 / 100000 := by
  obtain ⟨A₀, hA₀1, hA₀21, -, -, hall⟩ :=
    Real.exists_dg_scalar_parameters 720 0 (by norm_num)
  refine ⟨2 * A₀ + 2, by linarith only [hA₀1], ?_⟩
  intro d g hd hg hg1 u ℓ D
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hdR]
  have hd1 : (1 : ℝ) ≤ d := by linarith only [hdR]
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogd, hlogg]
  have hu2g : 1 ≤ u ^ 2 / g := by
    rw [le_div_iff₀ hg]
    nlinarith only [hu1, hg, hg1]
  obtain ⟨hlower', hupper', hscale', -, -, htrade', -⟩ := hall d g hd hg hg1
  let ℓ' : ℕ := ⌈A₀ * u ^ 2 / g⌉₊
  let D' : ℕ := (d * ℓ' ^ 2) ^ (22 * ℓ')
  let Δ' : ℝ := 4 * Real.exp (-(4 * (ℓ' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (160 * ℓ'))))
  refine ⟨ℓ', ?_⟩
  have hℓ'21 : 21 ≤ ℓ' := by
    exact_mod_cast (hA₀21.trans hscale' : (21 : ℝ) ≤ (ℓ' : ℝ))
  have hℓLower : (2 * A₀ + 2) * u ^ 2 / g ≤ (ℓ : ℝ) := Nat.le_ceil _
  have h2ℓ'R : (2 * ℓ' : ℝ) ≤ (ℓ : ℝ) := by
    calc (2 * ℓ' : ℝ) ≤ 2 * ((A₀ + 1) * u ^ 2 / g) := by linarith only [hupper']
      _ = (2 * A₀ + 2) * u ^ 2 / g := by ring
      _ ≤ (ℓ : ℝ) := hℓLower
  have h2ℓ' : 2 * ℓ' ≤ ℓ := by exact_mod_cast h2ℓ'R
  have hℓ21 : 21 ≤ ℓ := by omega
  have hℓUpper : (ℓ : ℝ) ≤ ((2 * A₀ + 2) + 1) * u ^ 2 / g := by
    have hlt : (ℓ : ℝ) < (2 * A₀ + 2) * u ^ 2 / g + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsplit : ((2 * A₀ + 2) + 1) * u ^ 2 / g = (2 * A₀ + 2) * u ^ 2 / g + u ^ 2 / g := by
      ring
    linarith only [hlt, hu2g, hsplit]
  have hℓ3R : (ℓ : ℝ) ≤ 3 * (ℓ' : ℝ) := by
    calc (ℓ : ℝ) ≤ ((2 * A₀ + 2) + 1) * u ^ 2 / g := hℓUpper
      _ ≤ (3 * A₀) * u ^ 2 / g := by
            apply div_le_div_of_nonneg_right _ hg.le
            nlinarith only [hA₀21, hu1]
      _ = 3 * (A₀ * u ^ 2 / g) := by ring
      _ ≤ 3 * (ℓ' : ℝ) := by linarith only [hlower']
  have hℓ3 : ℓ ≤ 3 * ℓ' := by exact_mod_cast hℓ3R
  have hbase' : 2 ≤ d * ℓ' ^ 2 := by
    have : 1 ≤ ℓ' ^ 2 := Nat.one_le_pow 2 ℓ' (by omega)
    nlinarith only [hd, this]
  have hbase : 2 ≤ d * ℓ ^ 2 := by
    have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow 2 ℓ (by omega)
    nlinarith only [hd, this]
  have hD2 : 2 ≤ D := Nat.one_lt_pow (by omega : 22 * ℓ ≠ 0) (by omega)
  have hD'sq : D' ^ 2 ≤ D := by
    calc D' ^ 2 = (d * ℓ' ^ 2) ^ (22 * ℓ' * 2) := by
            dsimp only [D']
            rw [← pow_mul]
      _ ≤ (d * ℓ ^ 2) ^ (22 * ℓ' * 2) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) 2)) _
      _ ≤ (d * ℓ ^ 2) ^ (22 * ℓ) :=
            Nat.pow_le_pow_right (by omega) (by omega)
  have hD6 : D ^ 6 ≤ D' ^ 36 := by
    have h9 : d * ℓ ^ 2 ≤ (d * ℓ' ^ 2) ^ 2 := by
      have hℓsq : ℓ ^ 2 ≤ 9 * ℓ' ^ 2 := by nlinarith only [hℓ3]
      have hdℓ : 9 ≤ d * ℓ' ^ 2 := by nlinarith only [hd, hℓ'21]
      calc d * ℓ ^ 2 ≤ d * (9 * ℓ' ^ 2) := Nat.mul_le_mul_left d hℓsq
        _ = 9 * (d * ℓ' ^ 2) := by ring
        _ ≤ (d * ℓ' ^ 2) * (d * ℓ' ^ 2) := Nat.mul_le_mul_right _ hdℓ
        _ = (d * ℓ' ^ 2) ^ 2 := by ring
    calc D ^ 6 = (d * ℓ ^ 2) ^ (22 * ℓ * 6) := by
            dsimp only [D]
            rw [← pow_mul]
      _ ≤ ((d * ℓ' ^ 2) ^ 2) ^ (22 * ℓ * 6) := Nat.pow_le_pow_left h9 _
      _ = (d * ℓ' ^ 2) ^ (2 * (22 * ℓ * 6)) := by rw [← pow_mul]
      _ ≤ (d * ℓ' ^ 2) ^ (22 * ℓ' * 36) :=
            Nat.pow_le_pow_right (by omega) (by omega)
      _ = D' ^ 36 := by dsimp only [D']; rw [pow_mul]
  -- Logarithmic upper bound on `D`.
  have hlogD : Real.log (D : ℝ) ≤
      22 * ((2 * A₀ + 2) + 1) * (6 + 2 * Real.log ((2 * A₀ + 2) + 1)) / g * u ^ 3 := by
    set C : ℝ := 2 * A₀ + 2
    have hC1 : 1 ≤ C + 1 := by linarith only [hA₀1]
    have hCpos : 0 < C + 1 := by linarith only [hC1]
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith only [hu1])
    have hlogℓ : Real.log (ℓ : ℝ) ≤ Real.log (C + 1) + 2 * Real.log u + Real.log (1 / g) := by
      calc Real.log (ℓ : ℝ) ≤ Real.log ((C + 1) * u ^ 2 / g) :=
              Real.log_le_log hℓpos hℓUpper
        _ = Real.log ((C + 1) * u ^ 2 * (1 / g)) := by rw [div_eq_mul_one_div]
        _ = Real.log (C + 1) + 2 * Real.log u + Real.log (1 / g) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul hCpos.ne' (by positivity), Real.log_pow]
              ring
    have hlogbase : Real.log ((d : ℝ) * (ℓ : ℝ) ^ 2) ≤ (6 + 2 * Real.log (C + 1)) * u := by
      have hlogC0 : 0 ≤ Real.log (C + 1) := Real.log_nonneg hC1
      rw [Real.log_mul hd0.ne' (by positivity), Real.log_pow]
      push_cast
      have hsum : Real.log (d : ℝ) + 2 * Real.log (ℓ : ℝ) ≤
          2 * Real.log (C + 1) + 6 * u - 4 := by
        have h1 : Real.log (d : ℝ) + 2 * Real.log (1 / g) ≤ 2 * u := by
          dsimp only [u]; linarith only [hlogd, hlogg]
        linarith only [hlogℓ, hlogu, h1]
      nlinarith only [hsum, hlogC0, hu1]
    have hlogD_eq : Real.log (D : ℝ) = (22 * (ℓ : ℝ)) * Real.log ((d : ℝ) * (ℓ : ℝ) ^ 2) := by
      dsimp only [D]
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlogD_eq]
    have hnonneg : 0 ≤ 6 + 2 * Real.log (C + 1) := by
      have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg hC1
      linarith only [hlogC]
    calc (22 * (ℓ : ℝ)) * Real.log ((d : ℝ) * (ℓ : ℝ) ^ 2)
        ≤ (22 * ((C + 1) * u ^ 2 / g)) * ((6 + 2 * Real.log (C + 1)) * u) :=
            mul_le_mul (by linarith only [hℓUpper]) hlogbase
              (Real.log_nonneg (by
                have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
                  have : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
                  nlinarith only [this]
                nlinarith only [hd1, this]))
              (by positivity)
      _ = 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 := by ring
  -- Logarithmic upper bound on the operator Schmidt rank bound `(d² + 4)^{ℓ² + 1}`.
  have hlogBond : Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤
      4 * ((2 * A₀ + 2) + 1) ^ 2 / g ^ 2 * u ^ 5 := by
    have hlogBase : Real.log ((d : ℝ) ^ 2 + 4) ≤ 2 * u := by
      have h4 : (d : ℝ) ^ 2 + 4 ≤ 2 * (d : ℝ) ^ 2 := by nlinarith only [hdR]
      calc Real.log ((d : ℝ) ^ 2 + 4) ≤ Real.log (2 * (d : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h4
        _ = Real.log 2 + 2 * Real.log (d : ℝ) := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
              push_cast
              ring
        _ ≤ 2 * u := by
              have h2 := Real.log_two_lt_d9
              dsimp only [u]
              linarith only [h2, hlogg]
    have hℓ1R : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
    set X : ℝ := ((2 * A₀ + 2) + 1) * u ^ 2 / g
    have hsq : (ℓ : ℝ) ^ 2 + 1 ≤ 2 * X ^ 2 := by nlinarith only [hℓ1R, hℓUpper]
    have hcast : (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) = ((d : ℝ) ^ 2 + 4) ^ (ℓ ^ 2 + 1) := by
      push_cast
      ring
    rw [hcast, Real.log_pow]
    have hlog0 : 0 ≤ Real.log ((d : ℝ) ^ 2 + 4) := Real.log_nonneg (by nlinarith only [hdR])
    calc ((ℓ ^ 2 + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) ^ 2 + 4)
        ≤ (2 * X ^ 2) * (2 * u) := by
          push_cast
          exact mul_le_mul hsq hlogBase hlog0 (by positivity)
      _ = 4 * ((2 * A₀ + 2) + 1) ^ 2 / g ^ 2 * u ^ 5 := by
          dsimp only [X]
          field_simp
          ring
  -- Single-base Chebyshev budget `D⁶ · Δ' ≤ 10⁻⁵` from `htrade'` at `1440 ℓ' = 2 · 720 ℓ'`.
  have hbudget : (D : ℝ) ^ 6 * Δ' ≤ 1 / 100000 := by
    have hℓ'pos : (0 : ℝ) < ℓ' := by exact_mod_cast (show 0 < ℓ' by omega)
    have htr := htrade' (1440 * (ℓ' : ℝ)) (by positivity) (le_of_eq (by ring))
    have hsqrt : Real.sqrt ((4 * g / 5) / (160 * (ℓ' : ℝ))) =
        3 * Real.sqrt ((4 * g / 5) / (1440 * (ℓ' : ℝ))) := by
      have hdiv : (4 * g / 5) / (160 * (ℓ' : ℝ)) = 9 * ((4 * g / 5) / (1440 * (ℓ' : ℝ))) := by
        field_simp [hℓ'pos.ne']
        ring
      rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show Real.sqrt 9 = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    set E' : ℝ := 4 * (ℓ' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (1440 * (ℓ' : ℝ)))
    have hexp : Δ' ≤ (4 * Real.exp (-E')) ^ 3 := by
      have harg : -(4 * (ℓ' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (160 * (ℓ' : ℝ)))) =
          3 * (-E') := by
        rw [hsqrt]; dsimp only [E']; ring
      dsimp only [Δ']
      rw [harg, mul_pow, ← Real.exp_nat_mul]
      push_cast
      have : (0 : ℝ) < Real.exp (3 * -E') := Real.exp_pos _
      linarith only [this]
    have hD6R : (D : ℝ) ^ 6 ≤ ((D' : ℝ) ^ 12) ^ 3 := by
      have hcast : ((D ^ 6 : ℕ) : ℝ) ≤ ((D' ^ 36 : ℕ) : ℝ) := by exact_mod_cast hD6
      push_cast at hcast
      calc (D : ℝ) ^ 6 ≤ (D' : ℝ) ^ 36 := hcast
        _ = ((D' : ℝ) ^ 12) ^ 3 := by rw [← pow_mul]
    calc (D : ℝ) ^ 6 * Δ'
        ≤ ((D' : ℝ) ^ 12) ^ 3 * (4 * Real.exp (-E')) ^ 3 :=
            mul_le_mul hD6R hexp (by positivity) (by positivity)
      _ = ((D' : ℝ) ^ 12 * (4 * Real.exp (-E'))) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ (1 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) htr 3
      _ ≤ 1 / 100000 := by norm_num
  exact ⟨hℓ'21, hℓ21, h2ℓ', hℓ3, hD2, hD'sq, hlogD, hlogBond, by positivity, hbudget⟩

/-- Single-base printed-node round and leaf-dimension arithmetic for the frustration-free tree with
`c = ⌈log_D s⌉` and `count = D^c * s ≤ D * s²`. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem `t:unique`, lines 1829–1855. -/
theorem ff_printed_node_round_bounds {q ℓ : ℕ} {beta : ℝ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    let d := max q 2
    let D := (d * ℓ ^ 2) ^ (22 * ℓ)
    let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
    let c := Nat.clog D s
    let count := D ^ c * s
    2 ≤ D ∧ 2 ≤ s ∧ 1 ≤ c ∧ s ≤ D ^ c ∧ count ≤ D * s ^ 2 ∧
      count * count ≤ D ^ 12 * s ^ 6 ∧ q ^ (4 * ℓ) ≤ count := by
  intro d D s c count
  have hd2 : 2 ≤ d := le_max_right q 2
  have hD : 2 ≤ D := by
    have hbase : 2 ≤ d * ℓ ^ 2 :=
      hd2.trans (by simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))
    exact Nat.one_lt_pow (by omega) (by omega)
  have hs2 : 2 ≤ s := by
    have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have hlogb : 0 ≤ Real.log (1 / beta) :=
      Real.log_nonneg ((one_le_div hbeta).2 hbeta1.le)
    have hceil : 4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)) ≤ (s : ℝ) := Nat.le_ceil _
    have hs2R : (2 : ℝ) ≤ s := by linarith only [hlogD, hlogb, hceil]
    exact_mod_cast hs2R
  obtain ⟨hc1, hsc, hcD⟩ := merge_single_base_rounds_bounds hD hs2
  have hcountPrinted : count ≤ D * s ^ 2 := by
    calc count = D ^ c * s := rfl
      _ ≤ (D * s) * s := Nat.mul_le_mul_right s hcD
      _ = D * s ^ 2 := by ring
  have hcountsq : count * count ≤ D ^ 12 * s ^ 6 := by
    calc count * count ≤ (D * s ^ 2) * (D * s ^ 2) := Nat.mul_le_mul hcountPrinted hcountPrinted
      _ = D ^ 2 * s ^ 4 := by ring
      _ ≤ D ^ 12 * s ^ 6 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (by decide))
          (Nat.pow_le_pow_right (by omega) (by decide))
  have hleaf : q ^ (4 * ℓ) ≤ count := by
    have hqD : q ^ (4 * ℓ) ≤ D :=
      calc q ^ (4 * ℓ) ≤ q ^ (22 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (d * ℓ ^ 2) ^ (22 * ℓ) := Nat.pow_le_pow_left
            ((le_max_left q 2).trans (by
              simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))) _
    calc q ^ (4 * ℓ) ≤ D := hqD
      _ ≤ D ^ c := Nat.le_self_pow (by omega) D
      _ ≤ D ^ c * s := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hD, hs2, hc1, hsc, hcountPrinted, hcountsq, hleaf⟩

/-- Converts a nearest-neighbour interaction with `0 ≤ hᵢ ≤ 1`, unique ground state `Γ` at
energy `0`, and spectral gap `γ` into a projector interaction with the same kernel `ℂ ∙ Γ` and
quadratic-form gap `min γ 1`. -/
private theorem exists_supportProj_interaction {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {γ : ℝ} (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΓ : Φ.hamiltonian *ᵥ Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) :
    ∃ ΦP : ManyBody.BondInteraction L q,
      (∀ i, IsStarProjection (ΦP.term i)) ∧
      LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        ΦP.hamiltonian).toLinearMap = ℂ ∙ Γ ∧
      ∀ y ∈ (LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        ΦP.hamiltonian).toLinearMap)ᗮ,
        min γ 1 * ‖y‖ ^ 2 ≤ Complex.re ⟪y,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) ΦP.hamiltonian y⟫_ℂ := by
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hkerΓ := ker_toEuclideanCLM_eq_span_singleton Γ hΓ huniq
  have hgapQ : ∀ y ∈ (LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Fin L → Fin q) Φ.hamiltonian).toLinearMap)ᗮ,
      γ * ‖y‖ ^ 2 ≤ Complex.re ⟪y,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) Φ.hamiltonian y⟫_ℂ :=
    fun y hy ↦ hH.mul_norm_sq_le_re_inner_of_spectral_gap hgap y fun z hz ↦
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.mpr hz) hy
  have hpsd (i : Fin (L - 1)) : (Φ.term i).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (h0 i)
  let P : Fin (L - 1) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun i ↦ (hpsd i).supportProj
  have hPp : ∀ i, IsStarProjection (P i) := fun i ↦
    (hpsd i).isHermitian.isStarProjection_supportProj
  have hPs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (P i)
      (interval L i.val (i.val + 2)) := by
    intro i
    have hmem := ManyBody.cfc_mem_supportedOperators
      (fun x : ℝ ↦ if x ≠ 0 then 1 else 0) (Φ.mem i)
    rw [← (hpsd i).isHermitian.supportProj_eq_cfc] at hmem
    exact hmem
  let ΦP : ManyBody.BondInteraction L q := ⟨P, hPs⟩
  have hΦP : ΦP.hamiltonian = ∑ i, P i := rfl
  have hΦ : Φ.hamiltonian = ∑ i, Φ.term i := rfl
  have hzero (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (x : EuclideanSpace ℂ (Fin L → Fin q)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) X x = 0 ↔ X *ᵥ x.ofLp = 0 := by
    rw [← WithLp.ofLp_eq_zero, Matrix.ofLp_toEuclideanCLM]
  have hkerP : LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      ΦP.hamiltonian).toLinearMap = ℂ ∙ Γ := by
    rw [← hkerΓ, hΦP, hΦ]
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hzero, hzero]
    exact Matrix.PosSemidef.sum_supportProj_mulVec_eq_zero_iff hpsd x.ofLp
  have hle : Φ.hamiltonian ≤ ΦP.hamiltonian := by
    rw [hΦP, hΦ]
    exact Finset.sum_le_sum fun i _ ↦
      (hpsd i).le_supportProj_of_norm_le_one
        ((CStarAlgebra.norm_le_one_iff_of_nonneg (Φ.term i) (h0 i)).mpr (h1 i))
  refine ⟨ΦP, hPp, hkerP, fun y hy ↦ ?_⟩
  rw [hkerP, ← hkerΓ] at hy
  have hform : Complex.re ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      Φ.hamiltonian y⟫_ℂ ≤ Complex.re ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        ΦP.hamiltonian y⟫_ℂ := by
    have hpos :=
      ContinuousLinearMap.le_def.mp (Matrix.toEuclideanCLM_le_toEuclideanCLM_iff.mpr hle)
    have := hpos.re_inner_nonneg_right y
    simp only [_root_.sub_apply, inner_sub_right, map_sub] at this
    change 0 ≤ RCLike.re _ - RCLike.re _ at this
    simp only [RCLike.re_to_complex] at this
    linarith
  exact ((mul_le_mul_of_nonneg_right (min_le_left γ 1) (sq_nonneg _)).trans (hgapQ y hy)).trans
    hform

/-- Identification of the exterior-first tensor isometry of `exists_long_frustrationFree_family`
with `Entropy.regionTensorCoordinates`. -/
private theorem exteriorFirst_eq_regionTensorCoordinates {L q : ℕ} (I : Finset (Fin L)) :
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) I).trans
          (Equiv.prodComm (I → Fin q) ({v // v ∉ I} → Fin q)))).trans
      ((EuclideanSpace.basisFun ({v // v ∉ I} → Fin q) ℂ).tensorProduct
        (EuclideanSpace.basisFun (I → Fin q) ℂ)).repr.symm).trans
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ ({v // v ∉ I} → Fin q))
        (EuclideanSpace ℂ (I → Fin q))) =
    Entropy.regionTensorCoordinates q I :=
  (Entropy.regionTensorCoordinates_eq_exteriorFirst q I).symm

/-- **The half-scale frustration-free improving family in region coordinates on long intervals.**
Under the hypotheses of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, with local
dimension `q ≥ 2` and universal constant `A ≥ 1`, let `g = min γ 1`, `d = max q 2`,
`u = 1 + log d + log (1 / g)`, `ℓ = ⌈A u² / g⌉₊`, and `D = (d ℓ²)^{22 ℓ}`. On every long interval
`J` of length greater than `4 ℓ`, the half-scale construction at `(ℓ', D')` produces `N ≤ D'² ≤ D`
operators `W j` on `J` and `Δ > 0` with `D⁶ Δ ≤ 10⁻⁵`, each of cutwise operator Schmidt rank at
most `(d² + 4)^{ℓ'² + 1} ≤ (d² + 4)^{ℓ² + 1}`, such that `k`-fold word images improve every
`δ`-viable subspace (`δ < 1`) for `ℂ Γ` in region-first coordinates to error `Δ^k / (1 - δ)²`.

ALVV, arXiv:1602.08828v2, Theorem `t:aisff`, lines 1580–1609, coupled at half scale for the
single-base merge of Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ff_half_scale_improving_family_regionTensorCoordinates :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (L q : ℕ), 2 ≤ q →
      ∀ (Φ : ManyBody.BondInteraction L q),
        (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
      ∀ γ : ℝ, 0 < γ → ∀ Γ : EuclideanSpace ℂ (Fin L → Fin q),
      let H := Φ.hamiltonian
      H *ᵥ Γ.ofLp = 0 →
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
      (∀ z ∈ spectrum ℝ H, z = 0 ∨ γ ≤ z) →
      let g := min γ 1
      let d := max q 2
      let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
      let ℓ : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (d * ℓ ^ 2) ^ (22 * ℓ)
      let width := 4 * ℓ
      21 ≤ ℓ ∧ 2 ≤ D ∧
      Real.log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g * u ^ 3 ∧
      Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (A + 1) ^ 2 / g ^ 2 * u ^ 5 ∧
      ∀ J : LongIntervalIndex L width,
        let I := interval L J.val.1 J.val.2
        let G := (ℂ ∙ Γ).map (Entropy.regionTensorCoordinates q I).toLinearEquiv.toLinearMap
        let cut : ℕ → Finset ↥I := fun c ↦
          Finset.univ.filter fun v : ↥I ↦ (v : Fin L) ∈ interval L 0 c
        ∃ (N : ℕ) (W : Fin N → Matrix (I → Fin q) (I → Fin q) ℂ) (Δ : ℝ),
          N ≤ D ∧ 0 < Δ ∧ (D : ℝ) ^ 6 * Δ ≤ 1 / 100000 ∧
          (∀ j c, operatorSchmidtRank ((W j).reindex
            (ManyBody.cutEquiv (fun _ ↦ Fin q) (cut c))
            (ManyBody.cutEquiv (fun _ ↦ Fin q) (cut c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
          ∀ (k : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (I → Fin q))) (δ : ℝ),
            Submodule.IsViable δ S G → δ < 1 →
            Submodule.IsViable (Δ ^ k / (1 - δ) ^ 2)
              (⨆ w : Fin k → Fin N, S.map ((List.ofFn fun j ↦
                Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I → Fin q) (W (w j))).prod :
                  EuclideanSpace ℂ (I → Fin q) →ₗ[ℂ]
                    EuclideanSpace ℂ (I → Fin q))) G := by
  obtain ⟨A, hA, hparams⟩ := exists_ff_half_scale_scalar_parameters
  refine ⟨A, hA, ?_⟩
  intro L q hq Φ h0 h1 γ hγ Γ H hΓ huniq hgap g d u ℓ D width
  have hd2 : 2 ≤ d := le_max_right q 2
  have hdq : q = d := (max_eq_left hq).symm
  have hg : 0 < g := lt_min hγ one_pos
  have hg1 : g ≤ 1 := min_le_right γ 1
  obtain ⟨ℓ', hℓ'21, hℓ21, h2ℓ', -, hD2, hD'sq, hlogD, hlogBond, hΔ'pos, hbudget⟩ :=
    hparams d g hd2 hg hg1
  refine ⟨hℓ21, hD2, hlogD, hlogBond, ?_⟩
  obtain ⟨ΦP, hPp, hkerP, hgapP⟩ := exists_supportProj_interaction Φ h0 h1 Γ hΓ huniq hgap
  intro J I G cut
  have hℓ'le : ℓ' ≤ ℓ := by
    dsimp only [ℓ, u] at h2ℓ' ⊢
    omega
  have hlong' : 4 * ℓ' < J.val.2 - J.val.1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hℓ'le) J.property.2.2
  obtain ⟨-, -, hab, hb, -, -, -, -, -, -, -, hsub, hcollar⟩ :=
    inward_effective_cuts L ℓ' J.val.1 J.val.2 (by omega) J.property.1 J.property.2.1 hlong'
  obtain ⟨N, W, hN', hrank', himprove⟩ := exists_long_frustrationFree_family L q J.val.1 J.val.2
    ℓ' _ _ d hdq hq (by omega) hab hb hsub hcollar ΦP hPp g hg hg1 hgapP (ℂ ∙ Γ) hkerP
  refine ⟨N, W, 4 * Real.exp (-(4 * (ℓ' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (160 * ℓ')))),
    hN'.trans hD'sq, hΔ'pos, hbudget, ?_, ?_⟩
  · intro j c
    have hpow : (d ^ 2 + 4) ^ (ℓ' ^ 2 + 1) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1) := by
      refine Nat.pow_le_pow_right (Nat.add_pos_right _ (by decide)) ?_
      have : ℓ' ^ 2 ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ'le 2
      omega
    exact (hrank' j c).trans hpow
  · rw [exteriorFirst_eq_regionTensorCoordinates I] at himprove
    exact himprove

end TNLean.MPS.AreaLaw.ALVV
