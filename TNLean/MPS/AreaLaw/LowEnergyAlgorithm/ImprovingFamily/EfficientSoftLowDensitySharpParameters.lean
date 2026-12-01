/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters

/-!
# Sharp decoupled parameter calibration for the efficient soft low-density family

Decoupling the soft-truncation parameters `(m, t, T)`, the window length `ℓ`, the filter degree
`k = ℓ²`, and the cluster-approximation precision `ξ` removes the gapped single-parameter
`τ = (D²⁴ M¹⁰)⁻¹` coupling used in `EfficientSoftLowDensityParameters`. For arbitrary local
dimension `q ≥ 2`, buffer `0 < w ≤ 1`, and declared band ceiling `η_max ≥ 0`, setting
* residual budget `B_res = w² / (1000 (8 η_max + 24))`,
* cutoff `T = 2 η_max + 88 + 8 log (192 / B_res) = O(η_max + log (1 / w))`,
* soft order `m = max 2 ⌈log (18 T / B_res)⌉₊ = O(log (η_max + 3) + log (1 / w))`,
* scale `t = 3 T = O(η_max + log (1 / w))` (satisfying `3 m ≤ t` and `T / t = 1 / 3`),
* window length `ℓ = max ⌈M_base⌉₊ ⌈(40960 (log q + log (1 / w) + 1))² / w⌉₊`,
* filter degree `k = ℓ²`, and
* precision `ξ = w⁴ / (80000 (M_soft + 8))`

simultaneously controls all windowed residual losses by `1 / 1000`, both norm-perturbation
losses by `1 / 1000` (giving `1 / 200` closeness on both windows), the strict Chebyshev
contraction `D¹² Δ < 10⁻⁵`, and the cluster truncation order
`O(log (N + 2) + log (η_max + 3) + log q + log (1 / w))`.

**Local fix (decoupled parameters and soft order):** the source's fourth-order truncation
`t' = 4` is replaced by the logarithmic order `m = O(log (η_max + 3) + log (1 / w))` so that
the corrected Taylor tail `(t / m) (T / t) ^ m` meets the residual budget `B_res` while keeping
`t = 3 T` and the cluster order logarithmic in `N + 2`, `1 / w`, `q`, and `η_max + 3`. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.
-/

open Matrix

namespace TNLean.MPS.AreaLaw.ALVV

/-- Residual budget `w² / (1000 (8 η_max + 24))` matching the window resolution at band ceiling
`η_max`. Numerical auxiliary to ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`,
lines 1424–1457. -/
noncomputable def sharpSoftResidualBudget (w etaMax : ℝ) : ℝ :=
  w ^ 2 / (1000 * (8 * etaMax + 24))

/-- Soft-truncation barrier cutoff `T = 2 η_max + 88 + 8 log (192 / B_res)` making the
exponential barrier tail equal to half the residual budget. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1457. -/
noncomputable def sharpSoftCutoff (w etaMax : ℝ) : ℝ :=
  2 * etaMax + 88 + 8 * Real.log (192 / sharpSoftResidualBudget w etaMax)

/-- Logarithmic soft-truncation order `m = max 2 ⌈log (18 T / B_res)⌉₊` making the Taylor
tail at `t = 3 T` at most half the residual budget. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1457. -/
noncomputable def sharpSoftOrder (w etaMax : ℝ) : ℕ :=
  max 2 ⌈Real.log (18 * sharpSoftCutoff w etaMax / sharpSoftResidualBudget w etaMax)⌉₊

/-- Window length `ℓ` balancing `M_base = 3 t (1 + log m) + 34` against the Chebyshev
contraction scale `(40960 (log q + log w⁻¹ + 1))² / w`. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1457. -/
noncomputable def sharpSoftWindowLength (q : ℕ) (w etaMax : ℝ) : ℕ :=
  let T := sharpSoftCutoff w etaMax
  let m := sharpSoftOrder w etaMax
  let t := 3 * T
  let Mbase := 3 * t * (1 + Real.log (m : ℝ)) + 34
  let A := Real.log (q : ℝ) + Real.log w⁻¹ + 1
  max ⌈Mbase⌉₊ ⌈(40960 * A) ^ 2 / w⌉₊

private lemma log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma one_le_log_add_three {etaMax : ℝ} (hetaMax : 0 ≤ etaMax) :
    1 ≤ Real.log (etaMax + 3) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (etaMax + 3) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_three, hetaMax])

private lemma sharpSoftResidualBudget_bounds {w etaMax : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let Bres := sharpSoftResidualBudget w etaMax
    0 < Bres ∧ Bres ≤ w ^ 2 / 24000 ∧ Bres ≤ w / 24000 ∧ Bres ≤ 1 / 24000 ∧
      192 / Bres = 1536000 * (etaMax + 3) * (w⁻¹) ^ 2 ∧ 1 < 192 / Bres ∧
      Real.log (192 / Bres) ≤ 21 + Real.log (etaMax + 3) + 2 * Real.log w⁻¹ := by
  intro Bres
  have hden : 0 < 1000 * (8 * etaMax + 24) := by positivity
  have hBpos : 0 < Bres := div_pos (by positivity) hden
  have hB2 : Bres ≤ w ^ 2 / 24000 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hetaMax])
  have hw2 : w ^ 2 ≤ w := by nlinarith only [hw, hw1]
  have hBw : Bres ≤ w / 24000 := hB2.trans (by linarith only [hw2])
  have hB1 : Bres ≤ 1 / 24000 := hBw.trans (by linarith only [hw1])
  have hratio : 192 / Bres = 1536000 * (etaMax + 3) * (w⁻¹) ^ 2 := by
    dsimp only [Bres, sharpSoftResidualBudget]
    field_simp [hw.ne', (show (8 * etaMax + 24 : ℝ) ≠ 0 by linarith only [hetaMax])]
    ring
  have hgt : 1 < 192 / Bres := (lt_div_iff₀ hBpos).mpr (by linarith only [hB1])
  have hlog : Real.log (192 / Bres) ≤ 21 + Real.log (etaMax + 3) + 2 * Real.log w⁻¹ := by
    rw [hratio, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1536 : Real.log (1536000 : ℝ) ≤ 21 := by
      calc Real.log (1536000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 21) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 21 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 21 := by linarith only [log_two_le_one]
    norm_num only [Nat.cast_ofNat]
    linarith only [h1536]
  exact ⟨hBpos, hB2, hBw, hB1, hratio, hgt, hlog⟩

private lemma sharpSoftCutoff_bounds {w etaMax : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let T := sharpSoftCutoff w etaMax
    2 * etaMax + 88 ≤ T ∧ 88 ≤ T ∧
      T ≤ 10 * etaMax + 272 + 16 * Real.log w⁻¹ ∧
      T ≤ 91 * (etaMax + 3) + 16 * Real.log w⁻¹ ∧
      T ≤ 100 * (etaMax + 3) * w⁻¹ := by
  intro T
  obtain ⟨-, -, -, -, -, hgt, hlog⟩ := sharpSoftResidualBudget_bounds hw hw1 hetaMax
  have hlog0 : 0 < Real.log (192 / sharpSoftResidualBudget w etaMax) := Real.log_pos hgt
  have hfloor : 2 * etaMax + 88 ≤ T := by dsimp only [T, sharpSoftCutoff]; linarith only [hlog0]
  have h88 : 88 ≤ T := by linarith only [hfloor, hetaMax]
  have hlogE : Real.log (etaMax + 3) ≤ etaMax + 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hetaMax] : 0 < etaMax + 3)]
  have hTlin : T ≤ 10 * etaMax + 272 + 16 * Real.log w⁻¹ := by
    dsimp only [T, sharpSoftCutoff]; linarith only [hlog, hlogE]
  have hT91 : T ≤ 91 * (etaMax + 3) + 16 * Real.log w⁻¹ := by linarith only [hTlin, hetaMax]
  have h1w : 1 + Real.log w⁻¹ ≤ w⁻¹ := by
    linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hw)]
  have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
  have hT100 : T ≤ 100 * (etaMax + 3) * w⁻¹ := by nlinarith only [hT91, h1w, hlogw0, hetaMax]
  exact ⟨hfloor, h88, hTlin, hT91, hT100⟩

private lemma sharpSoftOrder_bounds {w etaMax : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let Bres := sharpSoftResidualBudget w etaMax
    let T := sharpSoftCutoff w etaMax
    let m := sharpSoftOrder w etaMax
    2 ≤ m ∧ Real.log (18 * T / Bres) ≤ (m : ℝ) ∧ (m : ℝ) ≤ T ∧
      (m : ℝ) ≤ 25 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := by
  intro Bres T m
  obtain ⟨hBpos, -, -, hB1, -, -, -⟩ := sharpSoftResidualBudget_bounds hw hw1 hetaMax
  obtain ⟨-, h88, -, -, hT100⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  have hTpos : 0 < T := by linarith only [h88]
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmlog : Real.log (18 * T / Bres) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h18gt : 1 < 18 * T / Bres := (lt_div_iff₀ hBpos).mpr (by linarith only [hB1, h88])
  have h18log0 : 0 ≤ Real.log (18 * T / Bres) := (Real.log_pos h18gt).le
  have hmT : (m : ℝ) ≤ T := by
    have hsplit : 18 * T / Bres = (3 * T / 32) * (192 / Bres) := by
      field_simp [hBpos.ne']; ring
    have hlogsplit : Real.log (18 * T / Bres) =
        Real.log (3 * T / 32) + Real.log (192 / Bres) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    have hlogT : Real.log (3 * T / 32) ≤ 3 * T / 32 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hX : Real.log (192 / Bres) ≤ T / 8 - 11 := by
      have hdef : T = 2 * etaMax + 88 + 8 * Real.log (192 / Bres) := rfl
      linarith only [hdef, hetaMax]
    have hceil : (⌈Real.log (18 * T / Bres)⌉₊ : ℝ) ≤ T := by
      linarith only [(Nat.ceil_lt_add_one h18log0).le, hlogsplit, hlogT, hX, h88]
    dsimp only [m, sharpSoftOrder]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨by norm_num only [Nat.cast_ofNat]; linarith only [h88], hceil⟩
  have hm_up : (m : ℝ) ≤ 25 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := by
    have h18bound : 18 * T / Bres ≤ (2 : ℝ) ^ 24 * (etaMax + 3) ^ 2 * (w⁻¹) ^ 3 := by
      have heq : 18 * T / Bres = 144000 * (etaMax + 3) * T * (w⁻¹) ^ 2 := by
        dsimp only [Bres, sharpSoftResidualBudget]
        field_simp [hw.ne', (show (8 * etaMax + 24 : ℝ) ≠ 0 by linarith only [hetaMax])]
        ring
      rw [heq]
      have hstep : 144000 * (etaMax + 3) * T * (w⁻¹) ^ 2 ≤
          144000 * (etaMax + 3) * (100 * (etaMax + 3) * w⁻¹) * (w⁻¹) ^ 2 := by gcongr
      have hconst : (14400000 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
      have hpow0 : 0 ≤ (etaMax + 3) ^ 2 * (w⁻¹) ^ 3 := by positivity
      calc 144000 * (etaMax + 3) * T * (w⁻¹) ^ 2
          ≤ 14400000 * ((etaMax + 3) ^ 2 * (w⁻¹) ^ 3) := by linarith only [hstep]
        _ ≤ (2 : ℝ) ^ 24 * ((etaMax + 3) ^ 2 * (w⁻¹) ^ 3) :=
            mul_le_mul_of_nonneg_right hconst hpow0
        _ = (2 : ℝ) ^ 24 * (etaMax + 3) ^ 2 * (w⁻¹) ^ 3 := by ring
    have hlog18 : Real.log (18 * T / Bres) ≤
        24 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := by
      have h1 := Real.log_le_log (by positivity) h18bound
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at h1
      norm_num only [Nat.cast_ofNat] at h1
      linarith only [h1, log_two_le_one]
    have hlogE0 : 0 ≤ Real.log (etaMax + 3) := (one_le_log_add_three hetaMax).trans' zero_le_one
    have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
    dsimp only [m, sharpSoftOrder]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨by norm_num only [Nat.cast_ofNat]; linarith only [hlogE0, hlogw0],
      by linarith only [(Nat.ceil_lt_add_one h18log0).le, hlog18]⟩
  exact ⟨hm2, hmlog, hmT, hm_up⟩

private lemma sharpSoft_residual_le {w etaMax : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let Bres := sharpSoftResidualBudget w etaMax
    let T := sharpSoftCutoff w etaMax
    let m := sharpSoftOrder w etaMax
    let t := 3 * T
    3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m) ≤ Bres := by
  intro Bres T m t
  obtain ⟨hBpos, -, -, -, -, -, -⟩ := sharpSoftResidualBudget_bounds hw hw1 hetaMax
  obtain ⟨-, h88, -, -, -⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  obtain ⟨hm2, hmlog, -, -⟩ := sharpSoftOrder_bounds hw hw1 hetaMax
  have hTpos : 0 < T := by linarith only [h88]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hpart1 : 3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8)) = Bres / 2 := by
    have harg : -(T - (2 * etaMax + 88)) / 8 = -Real.log (192 / Bres) := by
      dsimp only [T, sharpSoftCutoff]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  have hratio : T / t = 1 / 3 := by dsimp only [t]; field_simp [hTpos.ne']
  have htm : t / (m : ℝ) ≤ 3 * T := by dsimp only [t]; exact div_le_self (by positivity) hm1
  have hthird : (1 / 3 : ℝ) ^ m ≤ Real.exp (-(m : ℝ)) := by
    have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    calc (1 / 3 : ℝ) ^ m ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
      _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexpm : Real.exp (-(m : ℝ)) ≤ Bres / (18 * T) := by
    calc Real.exp (-(m : ℝ)) ≤ Real.exp (-Real.log (18 * T / Bres)) :=
          Real.exp_le_exp.mpr (by linarith only [hmlog])
      _ = Bres / (18 * T) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hpart2 : 3 * ((t / (m : ℝ)) * (T / t) ^ m) ≤ Bres / 2 := by
    rw [hratio]
    calc 3 * ((t / (m : ℝ)) * (1 / 3 : ℝ) ^ m)
        ≤ 3 * ((3 * T) * (Bres / (18 * T))) := by gcongr; exact hthird.trans hexpm
      _ = Bres / 2 := by field_simp [hTpos.ne']; ring
  linarith only [hpart1, hpart2]

private lemma sharpSoft_mbase_and_ell_bounds {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let T := sharpSoftCutoff w etaMax
    let m := sharpSoftOrder w etaMax
    let t := 3 * T
    let Mbase := 3 * t * (1 + Real.log (m : ℝ)) + 34
    let A := Real.log (q : ℝ) + Real.log w⁻¹ + 1
    let ell := sharpSoftWindowLength q w etaMax
    1 ≤ A ∧ 826 ≤ Mbase ∧ Mbase ≤ (ell : ℝ) ∧ (40960 * A) ^ 2 ≤ w * (ell : ℝ) ∧
      Mbase ≤ 8000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) ∧
      (ell : ℝ) ≤ 2000000000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) ∧
      Real.log (ell : ℝ) ≤ 32 + 2 * Real.log (etaMax + 3) + 2 * Real.log q + 3 * Real.log w⁻¹ := by
  intro T m t Mbase A ell
  obtain ⟨-, h88, -, hT91, -⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  obtain ⟨hm2, -, -, hm_up⟩ := sharpSoftOrder_bounds hw hw1 hetaMax
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
  have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hlogq, hlogw0]
  have hApos : 0 < A := zero_lt_one.trans_le hA1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hMbase826 : 826 ≤ Mbase := by dsimp only [Mbase, t]; nlinarith only [h88, hlogm0]
  have hMbase_ell : Mbase ≤ (ell : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hwell : (40960 * A) ^ 2 ≤ w * (ell : ℝ) := by
    have h1 : (40960 * A) ^ 2 / w ≤ (ell : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact ((div_le_iff₀ hw).mp h1).trans_eq (mul_comm _ _)
  set E_val := etaMax + 3
  set E_log := Real.log E_val
  have hEval3 : 3 ≤ E_val := by dsimp only [E_val]; linarith only [hetaMax]
  have hElog1 : 1 ≤ E_log := one_le_log_add_three hetaMax
  have hElog_le : E_log ≤ E_val := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hEval3] : 0 < E_val)]
  have hwinv1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
  have hlogm_le : 1 + Real.log (m : ℝ) ≤ 7 * E_log + Real.log A := by
    have hm32 : (m : ℝ) ≤ 32 * E_log * A := by
      have hlogwA : Real.log w⁻¹ ≤ A := by dsimp only [A]; linarith only [hlogq]
      nlinarith only [hm_up, hElog1, hA1, hlogwA]
    have h1 := Real.log_le_log (zero_lt_one.trans_le hm1) hm32
    rw [Real.log_mul (by positivity) hApos.ne', Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog32 : Real.log (32 : ℝ) ≤ 5 := by
      calc Real.log (32 : ℝ) = Real.log ((2 : ℝ) ^ 5) := by norm_num
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 5 := by linarith only [log_two_le_one]
    have hllE : Real.log E_log ≤ E_log := by
      linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hElog1)]
    linarith only [h1, hlog32, hllE, hElog1]
  have hlogA_le : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos hApos]
  have hcross1 : E_val * Real.log A ≤ E_val * E_log + A ^ 2 := by
    rcases le_total A E_val with hAE | hEA
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hApos hAE) (by positivity : 0 ≤ E_val)
      nlinarith only [h1, sq_nonneg A]
    · have h1 : E_val * Real.log A ≤ A * A :=
        mul_le_mul hEA hlogA_le (Real.log_nonneg hA1) hApos.le
      nlinarith only [h1, show 0 ≤ E_val * E_log by positivity]
  have hcross2 : A * E_log ≤ E_val * E_log + A ^ 2 := by
    rcases le_total A E_val with hAE | hEA
    · have h1 := mul_le_mul_of_nonneg_right hAE (by positivity : 0 ≤ E_log)
      nlinarith only [h1, sq_nonneg A]
    · have h1 : A * E_log ≤ A * A :=
        mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) hEA).trans hlogA_le) hApos.le
      nlinarith only [h1, show 0 ≤ E_val * E_log by positivity]
  have hMbase_up : Mbase ≤ 8000 * (E_val * E_log + w⁻¹ * A ^ 2) := by
    have hT_A : T ≤ 91 * E_val + 16 * A := by
      have hlogwA : Real.log w⁻¹ ≤ A := by dsimp only [A]; linarith only [hlogq]
      linarith only [hT91, hlogwA]
    have hmul : 9 * T * (1 + Real.log (m : ℝ)) ≤
        9 * (91 * E_val + 16 * A) * (7 * E_log + Real.log A) :=
      mul_le_mul (by linarith only [hT_A]) hlogm_le (by linarith only [hlogm0]) (by positivity)
    have hAlogA : A * Real.log A ≤ A ^ 2 := by nlinarith only [hlogA_le, hApos]
    have hAw : A ^ 2 ≤ w⁻¹ * A ^ 2 := by nlinarith only [hwinv1, sq_nonneg A]
    have hEE1 : 1 ≤ E_val * E_log := by nlinarith only [hEval3, hElog1]
    have hMdef : Mbase = 9 * T * (1 + Real.log (m : ℝ)) + 34 := by dsimp only [Mbase, t]; ring
    rw [hMdef]
    nlinarith only [hmul, hcross1, hcross2, hAlogA, hAw, hEE1]
  have hell_up : (ell : ℝ) ≤ 2000000000 * (E_val * E_log + w⁻¹ * A ^ 2) := by
    have hEE1 : 1 ≤ E_val * E_log := by nlinarith only [hEval3, hElog1]
    have hAw1 : 1 ≤ w⁻¹ * A ^ 2 := by
      nlinarith only [hwinv1, show 1 ≤ A ^ 2 by nlinarith only [hA1]]
    dsimp only [ell, sharpSoftWindowLength]
    rw [Nat.cast_max, max_le_iff]
    constructor
    · have hc := (Nat.ceil_lt_add_one (by linarith only [hMbase826] : 0 ≤ Mbase)).le
      nlinarith only [hc, hMbase_up, hEE1, hAw1]
    · have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (40960 * A) ^ 2 / w)).le
      have heq : (40960 * A) ^ 2 / w = 1677721600 * (w⁻¹ * A ^ 2) := by
        field_simp [hw.ne']; ring
      nlinarith only [hc, heq, hEE1, hAw1]
  have hlogell : Real.log (ell : ℝ) ≤ 32 + 2 * E_log + 2 * Real.log q + 3 * Real.log w⁻¹ := by
    have hprod : (ell : ℝ) ≤ (2 : ℝ) ^ 32 * E_val ^ 2 * w⁻¹ * A ^ 2 := by
      have hEE2 : E_val * E_log ≤ E_val ^ 2 := by nlinarith only [hElog_le, hEval3]
      have hEv1 : 1 ≤ E_val ^ 2 := by nlinarith only [hEval3]
      have hAw1 : 1 ≤ w⁻¹ * A ^ 2 := by
        nlinarith only [hwinv1, show 1 ≤ A ^ 2 by nlinarith only [hA1]]
      have hsum : E_val * E_log + w⁻¹ * A ^ 2 ≤ 2 * (E_val ^ 2 * (w⁻¹ * A ^ 2)) := by
        nlinarith only [hEE2, hEv1, hAw1]
      have hconst : (4000000000 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
      have hpos : 0 ≤ E_val ^ 2 * (w⁻¹ * A ^ 2) := by positivity
      calc (ell : ℝ) ≤ 2000000000 * (E_val * E_log + w⁻¹ * A ^ 2) := hell_up
        _ ≤ 4000000000 * (E_val ^ 2 * (w⁻¹ * A ^ 2)) := by nlinarith only [hsum]
        _ ≤ (2 : ℝ) ^ 32 * (E_val ^ 2 * (w⁻¹ * A ^ 2)) :=
            mul_le_mul_of_nonneg_right hconst hpos
        _ = (2 : ℝ) ^ 32 * E_val ^ 2 * w⁻¹ * A ^ 2 := by ring
    have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hMbase826, hMbase_ell]
    have h1 := Real.log_le_log hell0 hprod
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    have hlogA' : Real.log A ≤ Real.log (q : ℝ) + Real.log w⁻¹ := by
      have h := Real.log_le_sub_one_of_pos hApos; dsimp only [A] at h; linarith only [h]
    linarith only [h1, log_two_le_one, hlogA']
  exact ⟨hA1, hMbase826, hMbase_ell, hwell, hMbase_up, hell_up, hlogell⟩

private lemma sharpSoft_logD_and_contraction {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let T := sharpSoftCutoff w etaMax
    let m := sharpSoftOrder w etaMax
    let t := 3 * T
    let ell := sharpSoftWindowLength q w etaMax
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let xi := w ^ 4 / (80000 * (Msoft + 8))
    1 ≤ (D : ℝ) ∧
      Real.log (D : ℝ) ≤ 83 * (ell : ℝ) * (Real.log (q : ℝ) + Real.log (ell : ℝ)) ∧
      ∀ c0 c1 : ℝ, w / 2 ≤ c1 - c0 → -30 ≤ c0 → c0 < Msoft →
        (D : ℝ) ^ 12 *
          (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
          1 / 100000 := by
  intro T m t ell k Msoft D xi
  obtain ⟨hA1, hMbase826, hMbase_ell, hwell, -, -, -⟩ :=
    sharpSoft_mbase_and_ell_bounds hq hw hw1 hetaMax
  obtain ⟨hm2, -, hmT, -⟩ := sharpSoftOrder_bounds hw hw1 hetaMax
  obtain ⟨-, h88, -, -, -⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  have hell826 : (826 : ℝ) ≤ (ell : ℝ) := hMbase826.trans hMbase_ell
  have hell1 : 1 ≤ ell := by exact_mod_cast (by linarith only [hell826] : (1 : ℝ) ≤ (ell : ℝ))
  have hell0 : (0 : ℝ) < (ell : ℝ) := by linarith only [hell826]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  have hlog2q : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
  have hlogell0 : 0 ≤ Real.log (ell : ℝ) := Real.log_nonneg (by linarith only [hell826])
  have hm_ell : (m : ℝ) ≤ (ell : ℝ) := by
    have hlogm0 : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hT_Mbase : T ≤ 3 * t * (1 + Real.log (m : ℝ)) + 34 := by
      dsimp only [t]; nlinarith only [h88, hlogm0]
    exact hmT.trans (hT_Mbase.trans hMbase_ell)
  have hdiv : k / ell = ell := by
    dsimp only [k]; rw [sq, Nat.mul_div_cancel_left _ (by omega : 0 < ell)]
  have hDform :
      (D : ℝ) = ((m : ℝ) * (ell : ℝ) ^ 2 + 1) * ((q : ℝ) * (ell : ℝ) ^ 2) ^ (40 * ell) := by
    dsimp only [D]; rw [hdiv, show 36 * ell + 4 * ell = 40 * ell by ring]; dsimp only [k]
    push_cast; rfl
  have hD1 : 1 ≤ (D : ℝ) := by
    rw [hDform]
    exact one_le_mul_of_one_le_of_one_le
      (by linarith only [show 0 ≤ (m : ℝ) * (ell : ℝ) ^ 2 by positivity])
      (one_le_pow₀ (by nlinarith only [hqR, hell826]))
  have hDpos : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans_le hD1
  have hlogD : Real.log (D : ℝ) ≤ 83 * (ell : ℝ) * (Real.log (q : ℝ) + Real.log (ell : ℝ)) := by
    have hfirst : Real.log ((m : ℝ) * (ell : ℝ) ^ 2 + 1) ≤
        Real.log 2 + 3 * Real.log (ell : ℝ) := by
      have hle : (m : ℝ) * (ell : ℝ) ^ 2 + 1 ≤ 2 * (ell : ℝ) ^ 3 := by
        nlinarith only [hm_ell, hell826]
      calc Real.log ((m : ℝ) * (ell : ℝ) ^ 2 + 1)
          ≤ Real.log (2 * (ell : ℝ) ^ 3) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + 3 * Real.log (ell : ℝ) := by
            rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hell0.ne'), Real.log_pow]
            norm_num only [Nat.cast_ofNat]
    have hlogD_eq : Real.log (D : ℝ) = Real.log ((m : ℝ) * (ell : ℝ) ^ 2 + 1) +
        40 * (ell : ℝ) * (Real.log (q : ℝ) + 2 * Real.log (ell : ℝ)) := by
      rw [hDform, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul hq0.ne' (pow_ne_zero 2 hell0.ne'), Real.log_pow]
      push_cast; ring
    rw [hlogD_eq]
    have h1 : Real.log 2 + 3 * Real.log (ell : ℝ) ≤
        (ell : ℝ) * (Real.log (q : ℝ) + 3 * Real.log (ell : ℝ)) := by
      nlinarith only [hlog2q, hlogell0, hell826, hlogq0]
    nlinarith only [hfirst, h1, hlogq0, hlogell0, hell826]
  refine ⟨hD1, hlogD, ?_⟩
  intro c0 c1 hsep hc0 hc0M
  have hMsoft_le : Msoft ≤ 5 * (ell : ℝ) := by dsimp only [Msoft]; linarith only [hMbase_ell]
  have hMsoft826 : 826 ≤ Msoft := by dsimp only [Msoft]; linarith only [hMbase826, hell826]
  have hxi0 : 0 < xi := by dsimp only [xi]; positivity
  have hxi1 : xi ≤ 1 := by
    dsimp only [xi]
    rw [div_le_one (by linarith only [hMsoft826])]
    linarith only [pow_le_one₀ hw.le hw1 (n := 4), hMsoft826]
  have hden_pos : 0 < Msoft + xi - c0 := by linarith only [hc0M, hxi0]
  have hden_le : Msoft + xi - c0 ≤ 6 * (ell : ℝ) := by
    linarith only [hMsoft_le, hxi1, hc0, hell826]
  have hratio : w / (12 * (ell : ℝ)) ≤ (c1 - c0) / (Msoft + xi - c0) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith only [hsep, hden_le, hw]
  set S := 4 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0))
  have hS_ge : (ell : ℝ) * Real.sqrt (w * (ell : ℝ)) ≤ S := by
    have hsq1 : (ell : ℝ) * Real.sqrt (w * (ell : ℝ)) ≤
        4 * ((ell : ℝ) ^ 2) * Real.sqrt (w / (12 * (ell : ℝ))) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hcalc : (4 * (ell : ℝ) ^ 2) ^ 2 * (w / (12 * (ell : ℝ))) =
          (4 / 3 : ℝ) * (w * (ell : ℝ) ^ 3) := by field_simp [hell0.ne']; ring
      rw [hcalc]; nlinarith only [hw, pow_pos hell0 3]
    have hsq2 : 4 * ((ell : ℝ) ^ 2) * Real.sqrt (w / (12 * (ell : ℝ))) ≤ S := by
      dsimp only [S, k]; push_cast
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by positivity)
    exact hsq1.trans hsq2
  set X := w * (ell : ℝ)
  set A := Real.log (q : ℝ) + Real.log w⁻¹ + 1
  have hXpos : 0 < X := mul_pos hw hell0
  have hsqrtX : 40960 * A ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt hwell; rwa [Real.sqrt_sq (by positivity)] at h1
  have hlogX_step : 1024 * Real.log X ≤ Real.sqrt X / 4 + 26624 := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt X / 8192)
    rw [Real.log_div (Real.sqrt_pos.mpr hXpos).ne' (by norm_num), Real.log_sqrt hXpos.le] at hlog
    have hlog8192 : Real.log (8192 : ℝ) ≤ 13 := by
      calc Real.log (8192 : ℝ) = Real.log ((2 : ℝ) ^ 13) := by norm_num
        _ = 13 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 13 := by linarith only [log_two_le_one]
    linarith only [hlog, hlog8192]
  have h1024_lt : 1024 * (Real.log (q : ℝ) + Real.log (ell : ℝ)) < Real.sqrt X := by
    have hlogell_split : Real.log (ell : ℝ) = Real.log w⁻¹ + Real.log X := by
      have hid : (ell : ℝ) = w⁻¹ * X := by dsimp only [X]; field_simp [hw.ne']
      rw [hid, Real.log_mul (inv_pos.mpr hw).ne' hXpos.ne']
    rw [hlogell_split,
      show Real.log (q : ℝ) + (Real.log w⁻¹ + Real.log X) = A - 1 + Real.log X by
        dsimp only [A]; ring]
    linarith only [hlogX_step, hsqrtX, hA1]
  have hlog400k : Real.log (400000 : ℝ) < 19 * Real.log (q : ℝ) := by
    calc Real.log (400000 : ℝ) < Real.log ((2 : ℝ) ^ 19) :=
          Real.log_lt_log (by norm_num) (by norm_num)
      _ = 19 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 19 * Real.log (q : ℝ) := by linarith only [hlog2q]
  have hstrict_log : 12 * Real.log (D : ℝ) + Real.log (400000 : ℝ) < S := by
    have h1 : 12 * Real.log (D : ℝ) + Real.log (400000 : ℝ) <
        1024 * (ell : ℝ) * (Real.log (q : ℝ) + Real.log (ell : ℝ)) := by
      have h19 : 19 * Real.log (q : ℝ) ≤ 19 * (ell : ℝ) * Real.log (q : ℝ) := by
        nlinarith only [hlogq0, hell826]
      nlinarith only [hlogD, hlog400k, h19, hlogq0, hlogell0, hell826]
    have h2 : 1024 * (ell : ℝ) * (Real.log (q : ℝ) + Real.log (ell : ℝ)) <
        (ell : ℝ) * Real.sqrt X := by
      have := mul_lt_mul_of_pos_left h1024_lt hell0; linarith only [this]
    exact h1.trans (h2.trans_le hS_ge)
  have hexp_lt : (D : ℝ) ^ 12 * 400000 < Real.exp S := by
    have h1 := Real.exp_lt_exp.mpr hstrict_log
    rw [Real.exp_add, show (12 : ℝ) * Real.log (D : ℝ) = ((12 : ℕ) : ℝ) * Real.log (D : ℝ) by
      norm_num, Real.exp_nat_mul, Real.exp_log hDpos, Real.exp_log (by norm_num)] at h1
    exact h1
  have hDelta_eq :
      (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 =
        4 * (Real.exp S)⁻¹ := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 2; dsimp only [S]; ring
  rw [hDelta_eq]
  have hSpos : 0 < Real.exp S := Real.exp_pos S
  calc (D : ℝ) ^ 12 * (4 * (Real.exp S)⁻¹)
      = ((D : ℝ) ^ 12 * 400000) / (100000 * Real.exp S) := by field_simp [hSpos.ne']; ring
    _ < Real.exp S / (100000 * Real.exp S) := div_lt_div_of_pos_right hexp_lt (by positivity)
    _ = 1 / 100000 := by field_simp [hSpos.ne']

private lemma sharpSoft_cluster_order_and_bond {q N : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let T := sharpSoftCutoff w etaMax
    let m := sharpSoftOrder w etaMax
    let t := 3 * T
    let ell := sharpSoftWindowLength q w etaMax
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := w ^ 4 / (80000 * (Msoft + 8))
    let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1))))) / d⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    let S := Real.log ((N : ℝ) + 2) + Real.log (etaMax + 3) + Real.log (q : ℝ) +
      Real.log w⁻¹ + 1
    (order : ℝ) ≤ (88 / d + 1) * S ∧
      Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
        (7 * (88 / d + 1) + 50) * (k : ℝ) * Real.log (q : ℝ) * S := by
  intro T m t ell k Msoft xi d order bond S
  have hbase := TNLean.MPS.AreaLaw.softHeat_base_bounds
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hbase.1 hbase.2)
  obtain ⟨-, h88, -, -, hT100⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  obtain ⟨hm2, -, -, hm_up⟩ := sharpSoftOrder_bounds hw hw1 hetaMax
  obtain ⟨-, hMbase826, hMbase_ell, -, -, -, hlogell⟩ :=
    sharpSoft_mbase_and_ell_bounds hq hw hw1 hetaMax
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog2q : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
  have hhalf_logq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans hlog2q
  have hElog1 : 1 ≤ Real.log (etaMax + 3) := one_le_log_add_three hetaMax
  have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hS1 : 1 ≤ S := by dsimp only [S]; linarith only [hL0, hElog1, hhalf_logq, hlogw0]
  have hell826 : (826 : ℝ) ≤ (ell : ℝ) := hMbase826.trans hMbase_ell
  have hMsoft_le : Msoft ≤ 5 * (ell : ℝ) := by dsimp only [Msoft]; linarith only [hMbase_ell]
  have hMsoft826 : 826 ≤ Msoft := by dsimp only [Msoft]; linarith only [hMbase826, hell826]
  have hxi0 : 0 < xi := by dsimp only [xi]; positivity
  have hxi1 : xi ≤ 1 := by
    dsimp only [xi]
    rw [div_le_one (by linarith only [hMsoft826])]
    linarith only [pow_le_one₀ hw.le hw1 (n := 4), hMsoft826]
  let W := t * (2 : ℝ) ^ (m + 1)
  have hW1 : 1 ≤ W := by
    dsimp only [W, t]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h88]) (one_le_pow₀ (by norm_num))
  have hW0 : 0 < W := zero_lt_one.trans_le hW1
  have hlogW : Real.log W ≤ 35 + 3 * Real.log (etaMax + 3) + 4 * Real.log w⁻¹ := by
    have ht_up : t ≤ (2 : ℝ) ^ 9 * (etaMax + 3) * w⁻¹ := by
      dsimp only [t]
      have hpos : 0 ≤ (etaMax + 3) * w⁻¹ := by positivity
      calc 3 * T ≤ 300 * ((etaMax + 3) * w⁻¹) := by linarith only [hT100]
        _ ≤ (2 : ℝ) ^ 9 * ((etaMax + 3) * w⁻¹) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = (2 : ℝ) ^ 9 * (etaMax + 3) * w⁻¹ := by ring
    have hlogt : Real.log t ≤ 9 + Real.log (etaMax + 3) + Real.log w⁻¹ := by
      calc Real.log t ≤ Real.log ((2 : ℝ) ^ 9 * (etaMax + 3) * w⁻¹) :=
            Real.log_le_log (by dsimp only [t]; linarith only [h88]) ht_up
        _ = 9 * Real.log 2 + Real.log (etaMax + 3) + Real.log w⁻¹ := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            norm_num only [Nat.cast_ofNat]
        _ ≤ 9 + Real.log (etaMax + 3) + Real.log w⁻¹ := by linarith only [log_two_le_one]
    have hm1_log2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤
        26 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := by
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 26 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := by
        push_cast; linarith only [hm_up]
      calc ((m + 1 : ℕ) : ℝ) * Real.log 2
          ≤ (26 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹) * 1 :=
            mul_le_mul hm1_le log_two_le_one (Real.log_nonneg (by norm_num)) (by positivity)
        _ = 26 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ := mul_one _
    dsimp only [W]
    rw [Real.log_mul (by dsimp only [t]; linarith only [h88]) (by positivity), Real.log_pow]
    linarith only [hlogt, hm1_log2]
  have hlog_xi_inv :
      Real.log xi⁻¹ ≤ 51 + 2 * Real.log (etaMax + 3) + 2 * Real.log (q : ℝ) + 7 * Real.log w⁻¹ := by
    have hinv_le : xi⁻¹ ≤ (2 : ℝ) ^ 19 * (ell : ℝ) * (w⁻¹) ^ 4 := by
      have heq : xi⁻¹ = 80000 * (Msoft + 8) * (w⁻¹) ^ 4 := by
        dsimp only [xi]; field_simp [hw.ne', (show Msoft + 8 ≠ 0 by linarith only [hMsoft826])]
      rw [heq]
      have hM8 : Msoft + 8 ≤ 6 * (ell : ℝ) := by linarith only [hMsoft_le, hell826]
      have hpos : 0 ≤ (ell : ℝ) * (w⁻¹) ^ 4 := by positivity
      calc 80000 * (Msoft + 8) * (w⁻¹) ^ 4
          ≤ 480000 * ((ell : ℝ) * (w⁻¹) ^ 4) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM8
              (by norm_num : (0 : ℝ) ≤ 80000)) (by positivity : 0 ≤ (w⁻¹) ^ 4)
            linarith only [this]
        _ ≤ (2 : ℝ) ^ 19 * ((ell : ℝ) * (w⁻¹) ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = (2 : ℝ) ^ 19 * (ell : ℝ) * (w⁻¹) ^ 4 := by ring
    calc Real.log xi⁻¹ ≤ Real.log ((2 : ℝ) ^ 19 * (ell : ℝ) * (w⁻¹) ^ 4) :=
          Real.log_le_log (inv_pos.mpr hxi0) hinv_le
      _ = 19 * Real.log 2 + Real.log (ell : ℝ) + 4 * Real.log w⁻¹ := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by linarith only [hell826]),
            Real.log_pow, Real.log_pow]
          norm_num only [Nat.cast_ofNat]
      _ ≤ 51 + 2 * Real.log (etaMax + 3) + 2 * Real.log (q : ℝ) + 7 * Real.log w⁻¹ := by
          linarith only [log_two_le_one, hlogell]
  have hlog1 : xi / (2 * W) ≤ Real.log (1 + xi / W) := by
    have hxW0 : 0 < xi / W := div_pos hxi0 hW0
    have hxW1 : xi / W ≤ 1 := (div_le_one hW0).mpr (hxi1.trans hW1)
    have h1x : 0 < 1 + xi / W := by positivity
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h
    have hfrac : xi / W / 2 ≤ 1 - (1 + xi / W)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀' h1x]
      nlinarith only [hxW0, hxW1]
    linarith only [h, hfrac, show xi / W / 2 = xi / (2 * W) by ring]
  have hneglog : -Real.log (Real.log (1 + xi / W)) ≤ 1 + Real.log W + Real.log xi⁻¹ := by
    have h1 := Real.log_le_log (by positivity) hlog1
    have h2 : Real.log (xi / (2 * W)) = -Real.log xi⁻¹ - Real.log 2 - Real.log W := by
      rw [Real.log_div hxi0.ne' (by positivity), Real.log_mul (by norm_num) hW0.ne', Real.log_inv]
      ring
    linarith only [h1, h2, log_two_le_one]
  have hlogN : Real.log (max 1 ((N : ℝ) ^ 2)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    calc Real.log (max 1 ((N : ℝ) ^ 2))
        ≤ Real.log (((N : ℝ) + 2) ^ 2) :=
          Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
            (max_le (by nlinarith only [hN0]) (by nlinarith only [hN0]))
      _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
  have hnum : Real.log (max 1 ((N : ℝ) ^ 2)) - Real.log (Real.log (1 + xi / W)) ≤ 88 * S := by
    dsimp only [S]
    linarith only [hlogN, hneglog, hlogW, hlog_xi_inv, hL0, hElog1, hhalf_logq, hlogw0]
  have hord : (order : ℝ) ≤ (88 / d + 1) * S := by
    have hquot : (Real.log (max 1 ((N : ℝ) ^ 2)) - Real.log (Real.log (1 + xi / W))) / d ≤
        (88 / d) * S := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum hd.le
    have hceil_le : (⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / W))) / d⌉₊ : ℝ) ≤ (88 / d + 1) * S := by
      by_cases hy : 0 ≤ (Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / W))) / d
      · linarith only [(Nat.ceil_lt_add_one hy).le, hquot, hS1]
      · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hy), Nat.cast_zero]; positivity
    dsimp only [order]
    change ((max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / d⌉₊ : ℕ) : ℝ) ≤ (88 / d + 1) * S
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    exact ⟨by nlinarith only [hS1, show 0 < 88 / d by positivity], hceil_le⟩
  refine ⟨hord, ?_⟩
  have hord1 : 1 ≤ order := le_max_left _ _
  have hord0 : (0 : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : 0 < order)
  have hB2 : 2 ≤ bond := by
    have h3 : 1 ≤ order ^ 2 * q ^ order :=
      Nat.mul_le_mul (one_le_pow₀ hord1) (one_le_pow₀ (by omega))
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul (by omega : 2 ≤ (order ^ 2 * q ^ order) * 2) (Nat.succ_pos m)
  have hBpos : (0 : ℝ) < (bond : ℝ) := by exact_mod_cast (by omega : 0 < bond)
  have hB2_le : ((bond + 2 : ℕ) : ℝ) ≤ 2 * (bond : ℝ) := by
    exact_mod_cast (by omega : bond + 2 ≤ 2 * bond)
  have hBcast : (bond : ℝ) = ((order : ℝ) ^ 2 * (q : ℝ) ^ order) * 2 * ((m : ℝ) + 1) := by
    dsimp only [bond]; push_cast; ring
  have hlogB : Real.log ((bond + 2 : ℕ) : ℝ) ≤
      (7 * (88 / d + 1) + 50) * Real.log (q : ℝ) * S := by
    have hstep1 : Real.log ((bond + 2 : ℕ) : ℝ) ≤ Real.log (2 * (bond : ℝ)) :=
      Real.log_le_log (by positivity) hB2_le
    have hstep2 : Real.log (2 * (bond : ℝ)) =
        2 * Real.log 2 + 2 * Real.log (order : ℝ) + (order : ℝ) * Real.log (q : ℝ) +
          Real.log ((m : ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) hBpos.ne', hBcast,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]; ring
    have hlogord : Real.log (order : ℝ) ≤ (order : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hord0]
    have hlogm1 : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ) + 1)]
    have hm_S : (m : ℝ) ≤ 25 * S := by
      dsimp only [S]; linarith only [hm_up, hL0, hElog1, hhalf_logq, hlogw0]
    have hm_qS : Real.log ((m : ℝ) + 1) ≤ 50 * Real.log (q : ℝ) * S := by
      nlinarith only [hlogm1, hm_S, hhalf_logq, hS1]
    have hord_q : 2 * Real.log 2 + 2 * Real.log (order : ℝ) + (order : ℝ) * Real.log (q : ℝ) ≤
        7 * (order : ℝ) * Real.log (q : ℝ) := by
      have hordR1 : (1 : ℝ) ≤ (order : ℝ) := by exact_mod_cast hord1
      nlinarith only [hlog2q, hlogord, hhalf_logq, hordR1]
    have hord_qS : 7 * (order : ℝ) * Real.log (q : ℝ) ≤
        7 * (88 / d + 1) * Real.log (q : ℝ) * S := by
      have := mul_le_mul_of_nonneg_right hord (by linarith only [hhalf_logq] : 0 ≤ Real.log (q : ℝ))
      nlinarith only [this]
    linarith only [hstep1, hstep2, hord_q, hord_qS, hm_qS]
  rw [Nat.cast_pow, Real.log_pow]
  calc (k : ℝ) * Real.log ((bond + 2 : ℕ) : ℝ)
      ≤ (k : ℝ) * ((7 * (88 / d + 1) + 50) * Real.log (q : ℝ) * S) :=
        mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg k)
    _ = (7 * (88 / d + 1) + 50) * (k : ℝ) * Real.log (q : ℝ) * S := by ring

/-- **Sharp decoupled parameters for the efficient soft low-density family.** For arbitrary
local dimension `q ≥ 2`, buffer `0 < w ≤ 1`, and declared band ceiling `η_max ≥ 0`, the
decoupled choice `(ℓ, m, k, t, T, ξ)` satisfies `3 m ≤ t`, `k = ℓ²`, `T = O(η_max + log w⁻¹)`,
`m = O(log (η_max + 3) + log w⁻¹)`, the residual bound `B_res = w² / (1000 (8 η_max + 24))`,
the perturbation precision `ξ = w⁴ / (80000 (M_soft + 8))`, the sharp norm and count bounds,
the strict Chebyshev contraction `D¹² Δ < 10⁻⁵`, and the logarithmic cluster order and
middle-MPO bond bound for every chain length `N`. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1457. -/
theorem exists_sharp_soft_low_density_parameters (q : ℕ) (hq : 2 ≤ q)
    (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ (ell m k : ℕ) (t T xi : ℝ),
      let Bres := sharpSoftResidualBudget w etaMax
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let A := Real.log (q : ℝ) + Real.log w⁻¹ + 1
      let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
      1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ k = ell ^ 2 ∧
        3 * (m : ℝ) ≤ t ∧ t = 3 * T ∧
        2 * etaMax + 88 ≤ T ∧ 2 * etaMax + 88 ≤ t ∧ etaMax + 34 ≤ Msoft ∧
        0 < xi ∧ xi ≤ 1 ∧ xi = w ^ 4 / (80000 * (Msoft + 8)) ∧
        T ≤ 10 * etaMax + 272 + 16 * Real.log w⁻¹ ∧
        (m : ℝ) ≤ 25 + 2 * Real.log (etaMax + 3) + 3 * Real.log w⁻¹ ∧
        3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8) +
          (t / (m : ℝ)) * (T / t) ^ m) ≤ Bres ∧
        (ell : ℝ) ≤ 2000000000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) ∧
        Msoft + xi ≤ 12000000000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) ∧
        1 ≤ (D : ℝ) ∧
        Real.log (D : ℝ) ≤ 6000000000000 *
          ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) *
          (Real.log (etaMax + 3) + A) ∧
        (∀ c0 c1 : ℝ, w / 2 ≤ c1 - c0 → -30 ≤ c0 → c0 < Msoft →
          (D : ℝ) ^ 12 *
            (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
            1 / 100000) ∧
        ∀ N : ℕ,
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
            Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1))))) / d⌉₊
          let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          let S := Real.log ((N : ℝ) + 2) + Real.log (etaMax + 3) + Real.log (q : ℝ) +
            Real.log w⁻¹ + 1
          (order : ℝ) ≤ (88 / d + 1) * S ∧
            Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
              (7 * (88 / d + 1) + 50) * (k : ℝ) * Real.log (q : ℝ) * S := by
  let T := sharpSoftCutoff w etaMax
  let m := sharpSoftOrder w etaMax
  let t := 3 * T
  let ell := sharpSoftWindowLength q w etaMax
  let k := ell ^ 2
  let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
  let xi := w ^ 4 / (80000 * (Msoft + 8))
  refine ⟨ell, m, k, t, T, xi, ?_⟩
  intro Bres Msoft' D A d
  obtain ⟨hTfloor, h88, hTlin, -, -⟩ := sharpSoftCutoff_bounds hw hw1 hetaMax
  obtain ⟨hm2, -, hmT, hm_up⟩ := sharpSoftOrder_bounds hw hw1 hetaMax
  obtain ⟨hA1, hMbase826, hMbase_ell, -, -, hell_up, hlogell⟩ :=
    sharpSoft_mbase_and_ell_bounds hq hw hw1 hetaMax
  obtain ⟨hD1, hlogD83, hcontr⟩ := sharpSoft_logD_and_contraction hq hw hw1 hetaMax
  have hell826 : (826 : ℝ) ≤ (ell : ℝ) := hMbase826.trans hMbase_ell
  have hell1 : 1 ≤ ell := by exact_mod_cast (by linarith only [hell826] : (1 : ℝ) ≤ (ell : ℝ))
  have hk1 : 1 ≤ k := one_le_pow₀ hell1
  have hMsoft_le : Msoft' ≤ 5 * (ell : ℝ) := by dsimp only [Msoft']; linarith only [hMbase_ell]
  have hMsoft826 : 826 ≤ Msoft' := by dsimp only [Msoft']; linarith only [hMbase826, hell826]
  have hMsoft_band : etaMax + 34 ≤ Msoft' := by
    have hlogm0 : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hT_Mbase : T ≤ 3 * t * (1 + Real.log (m : ℝ)) + 34 := by
      dsimp only [t]; nlinarith only [h88, hlogm0]
    have h1 : 3 * t * (1 + Real.log (m : ℝ)) + 34 ≤ Msoft' := by
      dsimp only [Msoft']; linarith only [hell826]
    linarith only [hTfloor, hetaMax, hT_Mbase, h1]
  have hxi0 : 0 < xi := by dsimp only [xi]; positivity
  have hxi1 : xi ≤ 1 := by
    dsimp only [xi]
    rw [div_le_one (by linarith only [hMsoft826])]
    linarith only [pow_le_one₀ hw.le hw1 (n := 4), hMsoft826]
  have hMxi : Msoft' + xi ≤
      12000000000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) := by
    have h1 : Msoft' + xi ≤ 6 * (ell : ℝ) := by linarith only [hMsoft_le, hxi1, hell826]
    linarith only [h1, hell_up]
  have hlogD_sharp : Real.log (D : ℝ) ≤ 6000000000000 *
      ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) *
      (Real.log (etaMax + 3) + A) := by
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
    have hElog1 : 1 ≤ Real.log (etaMax + 3) := one_le_log_add_three hetaMax
    have hfac : Real.log (q : ℝ) + Real.log (ell : ℝ) ≤ 35 * (Real.log (etaMax + 3) + A) := by
      dsimp only [A] at hA1 ⊢; linarith only [hlogell, hlogq0, hlogw0, hElog1]
    have hlog_nn : 0 ≤ Real.log (q : ℝ) + Real.log (ell : ℝ) :=
      add_nonneg hlogq0 (Real.log_nonneg (by linarith only [hell826]))
    have h1 := mul_le_mul hell_up hfac hlog_nn (by positivity)
    have hprod_nn : 0 ≤ ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) *
        (Real.log (etaMax + 3) + A) := by positivity
    nlinarith only [hlogD83, h1, hprod_nn]
  refine ⟨hell1, hm2, hk1, rfl, by dsimp only [t]; linarith only [hmT], rfl,
    hTfloor, by dsimp only [t]; linarith only [hTfloor, h88], hMsoft_band,
    hxi0, hxi1, rfl, hTlin, hm_up, sharpSoft_residual_le hw hw1 hetaMax,
    hell_up, hMxi, hD1, hlogD_sharp, hcontr, ?_⟩
  intro N
  exact sharpSoft_cluster_order_and_bond hq hw hw1 hetaMax

/-- **Window losses and strict contraction from the sharp decoupled parameters.** Under the
scalar inequalities of `exists_sharp_soft_low_density_parameters`, for every band width
`3 w ≤ η ≤ η_max`, every `-30 ≤ μ ≤ E ≤ 4`, every crossing count `0 ≤ C ≤ 4`, and any
perturbation bound `≤ 1 / 1000` on `|c| ≤ η_max + 34`, the window resolution
`h = w² / (1000 (8 η + 24))` makes both closeness losses at most `1 / 200` and satisfies the
strict contraction `D¹² Δ < 10⁻⁵`. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1446–1457. -/
theorem sharp_soft_low_density_losses
    {w eta etaMax mu E t T Msoft xi Cc D R : ℝ} {m k : ℕ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (h3w : 3 * w ≤ eta) (heta : eta ≤ etaMax)
    (hmu30 : -30 ≤ mu) (hmuE : mu ≤ E) (hE4 : E ≤ 4) (hC0 : 0 ≤ Cc) (hC4 : Cc ≤ 4)
    (htfloor : 2 * etaMax + 88 ≤ t) (hTfloor : 2 * etaMax + 88 ≤ T)
    (hMband : etaMax + 34 ≤ Msoft)
    (hR : 3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m) ≤ sharpSoftResidualBudget w etaMax)
    (hPert : ∀ c : ℝ, |c| ≤ etaMax + 34 → softWindowPerturbationLoss R xi w c ≤ 1 / 1000)
    (hcontr : ∀ c0 c1 : ℝ, w / 2 ≤ c1 - c0 → -30 ≤ c0 → c0 < Msoft →
      D ^ 12 * (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
        1 / 100000) :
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
      eta + 3 * Cc + 12 ≤ T ∧ rho1 ≤ sharpSoftResidualBudget w etaMax ∧ rho1 < w ∧
      2 * (L2 + softWindowPerturbationLoss R xi w c1) ≤ 1 / 200 ∧
      2 * (softWindowPerturbationLoss R xi w (c0 - w / 2) + L1) ≤ 1 / 200 ∧
      D ^ 12 * Delta < 1 / 100000 := by
  intro hwin eta1 eta2 rhoH1 rho1 rho2 L1 L2 c1 c0 Delta
  obtain ⟨-, -, hBw, -, -, -, -⟩ := sharpSoftResidualBudget_bounds hw hw1 hetaMax
  have hRrem : 0 ≤ (t / (m : ℝ)) * (T / t) ^ m := by
    have hT0 : 0 ≤ T := by linarith only [hTfloor, hetaMax]
    have ht0 : 0 ≤ t := by linarith only [htfloor, hetaMax]
    positivity
  have hrhoN (x : ℝ) : 0 ≤ 3 * ((8 * Cc) * Real.exp x + (t / (m : ℝ)) * (T / t) ^ m) := by
    have h8 := mul_nonneg (by linarith only [hC0] : (0 : ℝ) ≤ 8 * Cc) (Real.exp_pos x).le
    linarith only [h8, hRrem]
  have hrho (V : ℝ) (hV : V ≤ 2 * etaMax + 88) :
      3 * ((8 * Cc) * Real.exp (-(T - V) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤
        sharpSoftResidualBudget w etaMax :=
    soft_residual_le_of_floor_le hC4 hV hR
  have hden : 0 < 1000 * (8 * eta + 24) := by linarith only [hw, h3w]
  have hhwin : 0 < hwin := div_pos (by positivity) hden
  have hB_le_hwin : sharpSoftResidualBudget w etaMax ≤ hwin :=
    div_le_div_of_nonneg_left (by positivity) hden (by linarith only [heta])
  have hrho1 : rho1 ≤ sharpSoftResidualBudget w etaMax :=
    hrho _ (by dsimp only [eta1]; linarith only [heta, hw, hC4])
  have hrho1' : 0 ≤ rho1 := hrhoN _
  have hrho1_half : rho1 ≤ w / 2 := hrho1.trans (hBw.trans (by linarith only [hw]))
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
      exact hV.trans hB_le_hwin)
  have hL2 : L2 ≤ 1 / 1000 := soft_window_loss_le hw hw1
    (by dsimp only [eta2]; linarith only [h3w, hw]) (by dsimp only [eta2]; linarith only [hw])
    (hrhoN _)
    ((hrho _ (by dsimp only [eta2]; linarith only [heta, hw, hC4])).trans hB_le_hwin)
  have hP1 := hPert c1 (by
    rw [abs_le]; constructor <;> dsimp only [c1]
    · linarith only [hmu30, h3w, hw, hetaMax]
    · linarith only [hmuE, hE4, heta, hw])
  have hP0 := hPert (c0 - w / 2) (by
    rw [abs_le]; constructor <;> dsimp only [c0]
    · linarith only [hmu30, h3w, hw, hrho1', hetaMax]
    · linarith only [hmuE, hE4, heta, hw, hrho1_half])
  have hDD : D ^ 12 * Delta < 1 / 100000 :=
    hcontr c0 c1 (by dsimp only [c0, c1]; linarith only [hrho1_half])
      (by dsimp only [c0]; linarith only [hmu30, h3w, hw, hrho1'])
      (by dsimp only [c0]; linarith only [hmuE, hE4, heta, hMband, hw, hrho1_half])
  refine ⟨hhwin, by linarith only [heta, hC4, htfloor], by linarith only [heta, hC4, hTfloor],
    by linarith only [heta, hC4, hTfloor, hetaMax], hrho1, by linarith only [hrho1_half, hw],
    by linarith only [hL2, hP1], by linarith only [hL1, hP0], hDD⟩

end TNLean.MPS.AreaLaw.ALVV
