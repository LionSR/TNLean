/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QICLean.Analysis.Real.LogRankRounding
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentTruncationParameters

/-!
# Parameters for normalized ground-state approximation

The truncation threshold and the integer window are chosen before the
Hamiltonian and the target vector. The fourth-root window bound is retained
through the filter estimate and the logarithm of its polynomial-family count.
These estimates support ALVV, arXiv:1602.08828v2, Theorem 4.9, proof line 1080.

**Local fix (parameter choice):** The independent scales correct the printed
nonuniform prescription; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.

It also contains the following results.

* `Real.log_polynomial_family_count`, `Real.log_polynomial_family_count_le_of_window`: the
  logarithm of the count `(q ell²)^{22 ell}` and its bound from a bound on the window.
* `Real.sharp_rate_mono`, `Real.sharp_rate_le_four_mul`, `Real.log_ceil_exp_sharp_rate_le`:
  monotonicity and doubling of the rate `K (X + c x^{3/4} u) (1 + log x)`, and the logarithm of the
  integer rank factor obtained from it by rounding.
* `Real.log_one_div_low_density_gap_param`, `Real.low_density_sharp_rate_le_of_gap`: inside a
  spectral gap, the low-density rate at window `g / 2` is a fixed multiple of the gapped rate.
-/

@[expose] public section

section SharpApproximationParameters

section

namespace Real

/-- Squaring the elementary Chebyshev bound gives the numerical error used
by the viable-space enlargement. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem 4.2, item 3, and the proof of Theorem 4.9, line 1080. -/
theorem squared_chebyshev_error_eq (ell gap R : ℝ) :
    (2 * exp (-2 * ell ^ 2 * sqrt (gap / R))) ^ 2 =
      4 * exp (-4 * ell ^ 2 * sqrt (gap / R)) := by
  rw [mul_pow, ← exp_natCast_mul]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num]
  congr 2
  ring

/-- A logarithmic accuracy variable at least sixteen makes the squared
filter error at most one eighth of the requested error. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 4.9, proof line 1080. -/
theorem squared_chebyshev_error_le_accuracy
    (ell gap R a delta : ℝ) (hdelta : 0 < delta) (ha : 16 ≤ a)
    (haccuracy : log (1 / delta) ≤ a)
    (hexponent : a ≤ ell ^ 2 * sqrt (gap / R)) :
    (2 * exp (-2 * ell ^ 2 * sqrt (gap / R))) ^ 2 ≤ delta / 8 := by
  rw [squared_chebyshev_error_eq]
  have hexp : exp (-a) ≤ delta := by
    have hlog : -a ≤ log delta := by
      rw [one_div, log_inv] at haccuracy
      linarith only [haccuracy]
    simpa only [exp_log hdelta] using exp_le_exp.mpr hlog
  have hsmall : 4 * exp (-3 * a) ≤ 1 / 8 := by
    rw [show -3 * a = -(3 * a) by ring, exp_neg]
    change 4 / exp (3 * a) ≤ 1 / 8
    apply (div_le_iff₀ (exp_pos _)).2
    have he := add_one_le_exp (3 * a)
    nlinarith only [he, ha]
  calc
    _ ≤ 4 * exp (-4 * a) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hexponent]))
        (by norm_num)
    _ = (4 * exp (-3 * a)) * exp (-a) := by
      rw [show -4 * a = -3 * a + -a by ring, exp_add]
      ring
    _ ≤ (1 / 8) * delta :=
      mul_le_mul hsmall hexp (exp_nonneg _) (by norm_num)
    _ = delta / 8 := by ring

end Real

end

end SharpApproximationParameters

section SharpRankCount

/-!
## Logarithmic counts at the independent approximation scales

The exact polynomial-family count is estimated without replacing its
fourth-root window by the coarser entropy scale. These estimates support
ALVV, arXiv:1602.08828v2, Theorem 4.9, proof line 1080.
-/

namespace Real

/-- The logarithm of the polynomial-family count `(m n²)^{22 n}`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:ais`, lines 1010–1024. -/
theorem log_polynomial_family_count {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    log (((m * n ^ 2) ^ (22 * n) : ℕ) : ℝ) =
      22 * (n : ℝ) * (log (m : ℝ) + 2 * log (n : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  rw [log_pow, log_mul hm0 (pow_ne_zero 2 hn0), log_pow]
  push_cast
  ring

/-- If the window satisfies `ell ≤ K s a` with `K, s, a ≥ 1`, then its polynomial-family count has
logarithm at most `44 (1 + log K) W (1 + log q + log s) (1 + log a)` for every `W ≥ ell`: the
accuracy variable `a` enters only through `W` and one factor `1 + log a`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 4.9, proof line 1080. -/
theorem log_polynomial_family_count_le_of_window {q ell : ℕ} {K s a W : ℝ}
    (hq : 1 ≤ q) (hell : 1 ≤ ell) (hK : 1 ≤ K) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hcoarse : (ell : ℝ) ≤ K * s * a) (hW : (ell : ℝ) ≤ W) :
    log (((q * ell ^ 2) ^ (22 * ell) : ℕ) : ℝ) ≤
      44 * (1 + log K) * W * (1 + log (q : ℝ) + log s) * (1 + log a) := by
  have hell0 : (0 : ℝ) < ell := by exact_mod_cast hell
  have hlogell : log (ell : ℝ) ≤ log K + log s + log a := by
    have h := log_le_log hell0 hcoarse
    rwa [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have hlogK : 0 ≤ log K := log_nonneg hK
  have hlogs : 0 ≤ log s := log_nonneg hs
  have hloga : 0 ≤ log a := log_nonneg ha
  have hbase : log (q : ℝ) + 2 * log (ell : ℝ) ≤
      2 * (1 + log K) * (1 + log (q : ℝ) + log s) * (1 + log a) := by
    have h1 : 0 ≤ (log (q : ℝ) + log s) * log a := by positivity
    have h2 : 0 ≤ log K * (log (q : ℝ) + log s + log a + (log (q : ℝ) + log s) * log a) := by
      positivity
    linarith only [hlogell, hlogq, h1, h2]
  rw [log_polynomial_family_count hq hell]
  calc
    _ ≤ 22 * W * (2 * (1 + log K) * (1 + log (q : ℝ) + log s) * (1 + log a)) :=
      mul_le_mul (by linarith only [hW]) hbase
        (add_nonneg hlogq (mul_nonneg zero_le_two (log_nonneg (by exact_mod_cast hell))))
        (by linarith only [hell0, hW])
    _ = _ := by ring

/-- Monotonicity of the logarithmic rank rate `x ↦ K (X + c x^{3/4} u) (1 + log x)` on `[1, ∞)`.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem 4.9, proof line 1080. -/
theorem sharp_rate_mono {K X c u x y : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    K * (X + c * x ^ (3 / 4 : ℝ) * u) * (1 + log x) ≤
      K * (X + c * y ^ (3 / 4 : ℝ) * u) * (1 + log y) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogx : 0 ≤ log x := log_nonneg hx
  gcongr

/-- At most doubling the argument of the logarithmic rank rate at most quadruples it. Auxiliary to
ALVV, arXiv:1602.08828v2, Theorem 4.9, proof line 1080. -/
theorem sharp_rate_le_four_mul {K X c u x y : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ 2 * x) :
    K * (X + c * y ^ (3 / 4 : ℝ) * u) * (1 + log y) ≤
      4 * (K * (X + c * x ^ (3 / 4 : ℝ) * u) * (1 + log x)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlogx : 0 ≤ log x := log_nonneg hx
  have hlogy : 0 ≤ log y := log_nonneg hy
  have hpow : y ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
    refine (rpow_le_rpow (by linarith only [hy]) hyx (by norm_num)).trans ?_
    rw [mul_rpow (by norm_num) hx0.le]
    gcongr
    exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hlog : 1 + log y ≤ 2 * (1 + log x) := by
    have h := log_le_log (by linarith only [hy]) hyx
    rw [log_mul (by norm_num) hx0.ne'] at h
    linarith only [h, hlogx, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc _ ≤ K * (2 * X + c * (2 * x ^ (3 / 4 : ℝ)) * u) * (2 * (1 + log x)) := by
        gcongr
        linarith only [hX]
    _ = _ := by ring

/-- Rounding the exponential of the logarithmic rank rate at `y ≤ 2 x` up to an integer costs at
most the constant `4 K + 1` in the rate at `x`. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem 4.9, proof lines 1080–1086. -/
theorem log_ceil_exp_sharp_rate_le {K X c u x y : ℝ} (hK : 0 ≤ K) (hX : 1 ≤ X) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ 2 * x) :
    1 ≤ ⌈exp (K * (X + c * y ^ (3 / 4 : ℝ) * u) * (1 + log y))⌉₊ ∧
      log (⌈exp (K * (X + c * y ^ (3 / 4 : ℝ) * u) * (1 + log y))⌉₊ : ℝ) ≤
        (4 * K + 1) * (X + c * x ^ (3 / 4 : ℝ) * u) * (1 + log x) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hlogy : 0 ≤ log y := log_nonneg hy
  obtain ⟨hB, hlog⟩ := log_ceil_exp_le_add_one
    (K * (X + c * y ^ (3 / 4 : ℝ) * u) * (1 + log y)) (by positivity)
  have hprod : 1 ≤ (X + c * x ^ (3 / 4 : ℝ) * u) * (1 + log x) :=
    one_le_mul_of_one_le_of_one_le
      (hX.trans (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (log_nonneg hx))
  exact ⟨hB, by linarith only [hlog, hprod, sharp_rate_le_four_mul hK hX0 hc hu hx hy hyx]⟩


/-- With window and deficit `g / 2`, the low-density local parameter is `g / 24`, so its
logarithmic cost exceeds `log (1 / g)` by at most `5`. -/
theorem log_one_div_low_density_gap_param {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    min (min (g / 2) (g / 2 / 2) / 6) 1 = g / 24 ∧
      0 ≤ log (1 / g) ∧
      log (1 / min (min (g / 2) (g / 2 / 2) / 6) 1) = log 24 + log (1 / g) ∧
      0 ≤ log (24 : ℝ) ∧ log (24 : ℝ) ≤ 5 := by
  have hgL : min (min (g / 2) (g / 2 / 2) / 6) 1 = g / 24 := by
    rw [min_eq_right (show g / 2 / 2 ≤ g / 2 by linarith only [hg]),
      min_eq_left (show g / 2 / 2 / 6 ≤ 1 by linarith only [hg, hg1])]
    ring
  refine ⟨hgL, log_nonneg (by rw [le_div_iff₀ hg]; linarith only [hg1]), ?_,
    log_nonneg (by norm_num), ?_⟩
  · rw [hgL, show 1 / (g / 24) = 24 * (1 / g) by field_simp, log_mul (by norm_num) (by positivity)]
  · have h32 : log (32 : ℝ) = 5 * log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 24) (by norm_num : (24 : ℝ) ≤ 32), h32,
      (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]

/-- **The low-density rate inside a gap.** With window and deficit `g / 2`, where
`g = min γ 1`, the sharp low-density rate is at most a fixed multiple of the sharp rate of
the gapped ground space, once its accuracy parameter `aL` is at most `2 a`: its local
parameters exceed the gapped ones by additive constants. This lets the gapped approximation
theorems of ALVV, arXiv:1602.08828v2, Theorem 4.9, lines 1048–1085, follow from the
low-density ones, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem low_density_sharp_rate_le_of_gap {q : ℕ} (hq : 1 ≤ q) {g K aL a : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hK : 0 ≤ K) (ha : 1 ≤ a) (haL1 : 1 ≤ aL) (haL : aL ≤ 2 * a) :
    let gL := min (min (g / 2) (g / 2 / 2) / 6) 1
    let uL := 1 + log (q : ℝ) + log (1 / gL) + log (1 + g / 2)
    let u := 1 + log (q : ℝ) + log (1 / g)
    K * (uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * aL ^ (3 / 4 : ℝ) * uL) *
        (1 + log aL) ≤
      32956 * K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + log a) := by
  intro gL uL u
  obtain ⟨hgL, hinv, hinvL, hlog24', hlog24⟩ := log_one_div_low_density_gap_param hg hg1
  replace hgL : gL = g / 24 := hgL
  replace hinvL : log (1 / gL) = log 24 + log (1 / g) := hinvL
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have heta0 : 0 ≤ log (1 + g / 2) := log_nonneg (by linarith only [hg])
  have heta1 : log (1 + g / 2) ≤ 1 :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hg1])
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hinv]
  have huL1 : 1 ≤ uL := by dsimp only [uL]; linarith only [hlogq, hinvL, hinv, hlog24', heta0]
  have huL : uL ≤ 7 * u := by
    dsimp only [uL, u]; rw [hinvL]; linarith only [hlog24, heta1, hlogq, hinv]
  have hcL : (1 / gL) ^ (1 / 4 : ℝ) ≤ 24 * (1 / g) ^ (1 / 4 : ℝ) := by
    rw [hgL, show 1 / (g / 24) = 24 * (1 / g) by field_simp,
      mul_rpow (by norm_num) (by positivity)]
    gcongr
    calc (24 : ℝ) ^ (1 / 4 : ℝ) ≤ 24 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 24 := rpow_one 24
  have hu3 : u ≤ u ^ 3 / g := by
    rw [le_div_iff₀ hg]
    calc u * g ≤ u * 1 := mul_le_mul_of_nonneg_left hg1 (by linarith only [hu1])
      _ ≤ u ^ 3 := by
        simpa only [mul_one, pow_one] using pow_le_pow_right₀ hu1 (by norm_num : 1 ≤ 3)
  have hX : uL ^ 3 / gL + g / 2 * uL ≤ 8239 * (u ^ 3 / g) := by
    have hcube : uL ^ 3 ≤ (7 * u) ^ 3 := pow_le_pow_left₀ (by linarith only [huL1]) huL 3
    have h1 : uL ^ 3 / gL ≤ 8232 * (u ^ 3 / g) := by
      rw [hgL, show uL ^ 3 / (g / 24) = 24 * (uL ^ 3 / g) by field_simp]
      calc 24 * (uL ^ 3 / g) ≤ 24 * ((7 * u) ^ 3 / g) := by gcongr
        _ = 8232 * (u ^ 3 / g) := by ring
    have h2 : g / 2 * uL ≤ 7 * (u ^ 3 / g) := by
      have : g / 2 * uL ≤ uL := by nlinarith only [hg1, huL1, hg]
      linarith only [this, huL, hu3]
    linarith only [h1, h2]
  have hcu : (1 / gL) ^ (1 / 4 : ℝ) * uL ≤ 168 * ((1 / g) ^ (1 / 4 : ℝ) * u) := by
    calc (1 / gL) ^ (1 / 4 : ℝ) * uL ≤ (24 * (1 / g) ^ (1 / 4 : ℝ)) * (7 * u) :=
          mul_le_mul hcL huL (by linarith only [huL1]) (by positivity)
      _ = 168 * ((1 / g) ^ (1 / 4 : ℝ) * u) := by ring
  have hX0 : 0 ≤ uL ^ 3 / gL + g / 2 * uL := by
    have : 0 ≤ uL := by linarith only [huL1]
    have : 0 < gL := hgL ▸ by positivity
    positivity
  have hfour := sharp_rate_le_four_mul (X := uL ^ 3 / gL + g / 2 * uL)
    (c := (1 / gL) ^ (1 / 4 : ℝ)) (u := uL) (x := a) (y := aL) hK hX0 (by positivity)
    (by linarith only [huL1]) ha haL1 haL
  have ha34 : 0 ≤ a ^ (3 / 4 : ℝ) := by positivity
  have hinner : uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL ≤
      8239 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) := by
    have : (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL =
        a ^ (3 / 4 : ℝ) * ((1 / gL) ^ (1 / 4 : ℝ) * uL) := by ring
    rw [this]
    nlinarith only [hX, mul_le_mul_of_nonneg_left hcu ha34, ha34,
      mul_nonneg ha34 (by positivity : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) * u)]
  have hlog : 0 ≤ 1 + log a := by linarith only [log_nonneg ha]
  calc _ ≤ 4 * (K * (uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL) *
        (1 + log a)) := hfour
    _ ≤ 4 * (K * (8239 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u)) *
        (1 + log a)) := by gcongr
    _ = _ := by ring

end Real

end SharpRankCount
