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
* `Real.sharp_polynomial_family_log_count`, `Real.sharp_approximation_log_rank_budget`: logarithmic
  counts at the independent approximation scales.
* `Real.sharp_rate_mono`, `Real.sharp_rate_le_four_mul`, `Real.log_ceil_exp_sharp_rate_le`:
  monotonicity and doubling of the rate `K (X + c x^{3/4} u) (1 + log x)`, and the logarithm of the
  integer rank factor obtained from it by rounding.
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

/-- One universal scalar choice gives both physical truncation accuracy and
an improving error proportional to the requested approximation accuracy.
The independent window retains the powers in ALVV, arXiv:1602.08828v2,
Theorem 4.9, proof line 1080. -/
theorem exists_sharp_approximation_scalar_parameters :
    ∃ C : ℝ, 21 ≤ C ∧
      ∀ g delta : ℝ, 0 < g → g ≤ 1 → 0 < delta → delta ≤ 1 →
      let a := 16 + log (1 / g) + log (1 / delta)
      let t := C * a
      ∃ ell : ℕ, 1 ≤ ell ∧
      (ell : ℝ) ≤ 8 / (4 * g / 5) +
        (7 * C) ^ (1 / 4 : ℝ) * (1 / (4 * g / 5)) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ∧
      21 ≤ t ∧
      (288 * exp (11 / 8)) * exp (-(t - g) / 8) ≤ delta * g / 1000000 ∧
      ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * exp (-2 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R))) ^ 2 ≤ delta / 8 := by
  obtain ⟨C, hC, hthreshold⟩ := exists_independent_truncation_threshold_constant
  refine ⟨C, hC, ?_⟩
  intro g delta hg hg1 hdelta hdelta1 a t
  let u := 1 + log (1 / g) + log (1 / delta)
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).2 hg1)
  have hlogdelta : 0 ≤ log (1 / delta) := log_nonneg ((one_le_div hdelta).2 hdelta1)
  have ha : 16 ≤ a := by dsimp only [a]; linarith only [hlogg, hlogdelta]
  have hau : u ≤ a := by dsimp only [a, u]; linarith only []
  have hCu : C * u ≤ t := by
    change C * u ≤ C * a
    exact mul_le_mul_of_nonneg_left hau (by linarith only [hC])
  obtain ⟨ht, htail⟩ := hthreshold g delta hg hg1 hdelta hdelta1
  have htail' : (288 * exp (11 / 8)) * exp (-(t - g) / 8) ≤
      delta * g / 1000000 := by
    refine le_trans ?_ htail
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -(t - g) / 8 ≤ -(C * u - g) / 8
    linarith only [hCu]
  obtain ⟨ell, hell, hbound, hfilter⟩ :=
    exists_quarter_power_truncation_filter_scale C (4 * g / 5) a
      (by linarith only [hC]) (by linarith only [hg]) (by linarith only [hg1])
      (by linarith only [ha])
  refine ⟨ell, hell, hbound, ht.trans hCu, htail', ?_⟩
  intro R hR hRbudget
  exact squared_chebyshev_error_le_accuracy (ell : ℝ) (4 * g / 5) R a delta
    hdelta ha (by dsimp only [a]; linarith only [hlogg]) (hfilter R hR hRbudget)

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

/-- The logarithm of the actual polynomial-family count retains the
quarter-power gap and three-quarter-power accuracy terms of its window.
The additional factor is logarithmic in the logarithmic accuracy variable.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem 4.9, proof line 1080. -/
theorem sharp_polynomial_family_log_count
    (q ell : ℕ) (g a b : ℝ) (hq : 1 ≤ q) (hell : 1 ≤ ell)
    (hg : 0 < g) (hg1 : g ≤ 1) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hwindow : (ell : ℝ) ≤ 10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) :
    let u := 1 + log (q : ℝ) + log (1 / g)
    log (((q * ell ^ 2) ^ (22 * ell) : ℕ) : ℝ) ≤
      44 * (1 + log (11 + b)) *
        (10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) *
        u * (1 + log a) := by
  have hinv : 1 ≤ 1 / g := (one_le_div hg).2 hg1
  have hinvpos : 0 < 1 / g := one_div_pos.mpr hg
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hrootg : (1 / g) ^ (1 / 4 : ℝ) ≤ 1 / g := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hinv (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hroota : a ^ (3 / 4 : ℝ) ≤ a := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le ha (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hproduct : (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤ (1 / g) * a :=
    mul_le_mul hrootg hroota (rpow_nonneg hapos.le _) hinvpos.le
  have hcoarse : (ell : ℝ) ≤ (11 + b) * (1 / g) * a := by
    calc
      (ell : ℝ) ≤ 10 / g + b *
          ((1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) := by
        simpa only [mul_assoc] using hwindow
      _ ≤ 10 / g + b * ((1 / g) * a) :=
        by linarith only [mul_le_mul_of_nonneg_left hproduct hb]
      _ = 10 * (1 / g) + b * ((1 / g) * a) := by ring
      _ ≤ (11 + b) * (1 / g) * a := by
        have hten := mul_le_mul_of_nonneg_left ha (show 0 ≤ 10 * (1 / g) by positivity)
        nlinarith only [hten, mul_nonneg hinvpos.le hapos.le]
  exact log_polynomial_family_count_le_of_window hq hell (by linarith only [hb]) hinv ha
    hcoarse hwindow

/-- A bootstrap count and the independent polynomial count give a logarithmic
rank budget with coefficient one on the logarithm of the target dimension.
The only additional accuracy factor is `1 + log a`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 4.9, fixed-cut rank estimate. -/
theorem sharp_approximation_log_rank_budget
    (r D0 q ell : ℕ) (g a K0 b : ℝ)
    (hr : 1 ≤ r) (hD0 : 1 ≤ D0) (hq : 1 ≤ q) (hell : 1 ≤ ell)
    (hg : 0 < g) (hg1 : g ≤ 1) (ha : 1 ≤ a) (hK0 : 0 ≤ K0) (hb : 0 ≤ b)
    (hwindow : (ell : ℝ) ≤ 10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ))
    (hbootstrap : log (D0 : ℝ) ≤ K0 / g *
      (1 + log (q : ℝ) + log (1 / g)) ^ 3) :
    let u := 1 + log (q : ℝ) + log (1 / g)
    let D1 : ℕ := (q * ell ^ 2) ^ (22 * ell)
    log ((r * D0 ^ 24 * D1 ^ 2 : ℕ) : ℝ) ≤ log (r : ℝ) +
      (24 * K0 + 88 * (1 + log (11 + b)) * (11 + b)) *
        (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + log a) := by
  intro u D1
  let X := u ^ 3 / g
  let Y := (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u
  let P := 1 + log a
  let kappa := 44 * (1 + log (11 + b))
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).2 hg1)
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hloga : 0 ≤ log a := log_nonneg ha
  have hP : 1 ≤ P := by dsimp only [P]; linarith only [hloga]
  have hkappa : 0 ≤ kappa := by
    have hlogb : 0 ≤ log (11 + b) := log_nonneg (by linarith only [hb])
    dsimp only [kappa]
    positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hucube : u ≤ u ^ 3 := by
    have hu2 : 1 ≤ u ^ 2 := by nlinarith only [hu]
    nlinarith only [mul_le_mul_of_nonneg_left hu2 hu0]
  have huX : u / g ≤ X := div_le_div_of_nonneg_right hucube hg.le
  have hcount : log (D1 : ℝ) ≤ kappa *
      (10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) * u * P :=
    sharp_polynomial_family_log_count q ell g a b hq hell hg hg1 ha hb hwindow
  have hD1pos : (0 : ℝ) < (D1 : ℝ) := by
    dsimp only [D1]
    exact_mod_cast (by positivity : 0 < (q * ell ^ 2) ^ (22 * ell))
  change log (D0 : ℝ) ≤ K0 / g * u ^ 3 at hbootstrap
  clear_value D1 u
  have hcountpoly :
      (10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) * u ≤
        (11 + b) * (X + Y) := by
    calc
      _ = 10 * (u / g) + b * Y := by dsimp only [Y]; ring
      _ ≤ 10 * X + b * Y := by linarith only [huX]
      _ ≤ (11 + b) * (X + Y) := by
        linarith only [hX, hY, mul_nonneg hb hX]
  have hcountgrow : 2 * log (D1 : ℝ) ≤
      2 * kappa * (11 + b) * (X + Y) * P := by
    have hscale := mul_le_mul_of_nonneg_left hcountpoly hkappa
    have hscaleP := mul_le_mul_of_nonneg_right hscale (zero_le_one.trans hP)
    linarith only [hcount, hscaleP]
  have hXgrow : X ≤ (X + Y) * P := by
    exact (le_add_of_nonneg_right hY).trans (le_mul_of_one_le_right (add_nonneg hX hY) hP)
  have hbasegrow : 24 * log (D0 : ℝ) ≤ 24 * K0 * (X + Y) * P := by
    have hbase : log (D0 : ℝ) ≤ K0 * X := by
      calc
        _ ≤ K0 / g * u ^ 3 := hbootstrap
        _ = K0 * X := by dsimp only [X]; ring
    have hscale := mul_le_mul_of_nonneg_left hXgrow hK0
    linarith only [hbase, hscale]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hD0pos : (0 : ℝ) < (D0 : ℝ) := Nat.cast_pos.mpr hD0
  have hidentity : log ((r * D0 ^ 24 * D1 ^ 2 : ℕ) : ℝ) =
      log (r : ℝ) + 24 * log (D0 : ℝ) + 2 * log (D1 : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [log_mul (mul_pos hrpos (pow_pos hD0pos 24)).ne' (pow_pos hD1pos 2).ne',
      log_mul hrpos.ne' (pow_pos hD0pos 24).ne', log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
  rw [hidentity]
  calc
    _ ≤ log (r : ℝ) + 24 * K0 * (X + Y) * P +
        2 * kappa * (11 + b) * (X + Y) * P := by
      linarith only [hbasegrow, hcountgrow]
    _ = _ := by dsimp only [X, Y, P, kappa]; ring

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


/-- **The low-density rate inside a gap.** With window and deficit `g / 2`, where
`g = min γ 1`, the sharp low-density rate is at most a fixed multiple of the sharp rate of
the gapped ground space: its local parameters exceed the gapped ones by additive constants.
This lets the gapped approximation theorems of ALVV, arXiv:1602.08828v2, Theorem 4.9,
lines 1048–1085, follow from the low-density ones, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem low_density_sharp_rate_le_of_gap {q : ℕ} (hq : 1 ≤ q) {g δ K : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K) :
    let gL := min (min (g / 2) (g / 2 / 2) / 6) 1
    let uL := 1 + log (q : ℝ) + log (1 / gL) + log (1 + g / 2)
    let aL := 16 + log (1 / gL) + log (2 / δ) + log (1 + g / 2)
    let u := 1 + log (q : ℝ) + log (1 / g)
    let a := 16 + log (1 / g) + log (1 / δ)
    K * (uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * aL ^ (3 / 4 : ℝ) * uL) *
        (1 + log aL) ≤
      32956 * K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + log a) := by
  intro gL uL aL u a
  have hgL : gL = g / 24 := by
    simp only [gL]
    rw [min_eq_right (show g / 2 / 2 ≤ g / 2 by linarith only [hg]),
      min_eq_left (show g / 2 / 2 / 6 ≤ 1 by linarith only [hg, hg1])]
    ring
  have hlog2 : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog2' : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hlog24 : log 24 ≤ 5 := by
    have h32 : log (32 : ℝ) = 5 * log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 24) (by norm_num : (24 : ℝ) ≤ 32), h32,
      hlog2]
  have hinvL : log (1 / gL) = log 24 + log (1 / g) := by
    rw [hgL, show 1 / (g / 24) = 24 * (1 / g) by field_simp, log_mul (by norm_num) (by positivity)]
  have hinv : 0 ≤ log (1 / g) := log_nonneg (by rw [le_div_iff₀ hg]; linarith only [hg1])
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  have heta0 : 0 ≤ log (1 + g / 2) := log_nonneg (by linarith only [hg])
  have heta1 : log (1 + g / 2) ≤ 1 :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hg1])
  have h2δ : log (2 / δ) = log 2 + log (1 / δ) := by
    rw [show 2 / δ = 2 * (1 / δ) by ring, log_mul (by norm_num) (by positivity)]
  have hδlog : 0 ≤ log (1 / δ) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith only [hδ1])
  have hlog24' : 0 ≤ log (24 : ℝ) := log_nonneg (by norm_num)
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hinv]
  have huL1 : 1 ≤ uL := by dsimp only [uL]; linarith only [hlogq, hinvL, hinv, hlog24', heta0]
  have huL : uL ≤ 7 * u := by
    dsimp only [uL, u]; rw [hinvL]; linarith only [hlog24, heta1, hlogq, hinv]
  have ha : 16 ≤ a := by dsimp only [a]; linarith only [hinv, hδlog]
  have haL1 : 1 ≤ aL := by
    dsimp only [aL]; rw [hinvL, h2δ]; linarith only [hlog24', hinv, hlog2', hδlog, heta0]
  have haL : aL ≤ 2 * a := by
    dsimp only [aL, a]; rw [hinvL, h2δ]
    linarith only [hlog24, hlog2, heta1, hinv, hδlog]
  have hgL0 : 0 < gL := hgL ▸ by positivity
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
    have hc0 : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) := by positivity
    calc (1 / gL) ^ (1 / 4 : ℝ) * uL ≤ (24 * (1 / g) ^ (1 / 4 : ℝ)) * (7 * u) :=
          mul_le_mul hcL huL (by linarith only [huL1]) (by positivity)
      _ = 168 * ((1 / g) ^ (1 / 4 : ℝ) * u) := by ring
  have hX0 : 0 ≤ uL ^ 3 / gL + g / 2 * uL := by
    have : 0 ≤ uL := by linarith only [huL1]
    positivity
  have hfour := sharp_rate_le_four_mul (X := uL ^ 3 / gL + g / 2 * uL)
    (c := (1 / gL) ^ (1 / 4 : ℝ)) (u := uL) (x := a) (y := aL) hK hX0 (by positivity)
    (by linarith only [huL1]) (by linarith only [ha]) haL1 haL
  have hlog : 0 ≤ 1 + log a := by linarith only [log_nonneg (by linarith only [ha] : (1 : ℝ) ≤ a)]
  have ha34 : 0 ≤ a ^ (3 / 4 : ℝ) := by positivity
  have hinner : uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL ≤
      8239 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) := by
    have : (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL =
        a ^ (3 / 4 : ℝ) * ((1 / gL) ^ (1 / 4 : ℝ) * uL) := by ring
    rw [this]
    nlinarith only [hX, mul_le_mul_of_nonneg_left hcu ha34, ha34,
      mul_nonneg ha34 (by positivity : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) * u)]
  calc _ ≤ 4 * (K * (uL ^ 3 / gL + g / 2 * uL + (1 / gL) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * uL) *
        (1 + log a)) := hfour
    _ ≤ 4 * (K * (8239 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u)) *
        (1 + log a)) := by gcongr
    _ = _ := by ring

end Real

end SharpRankCount
