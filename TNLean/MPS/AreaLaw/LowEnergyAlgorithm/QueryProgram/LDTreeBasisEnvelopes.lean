/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters

/-!
# Constant word-length power and uniform basis log-bound envelopes for the ALVV merge tree

This module proves three foundational scalar envelopes for the quasipolynomial query-cost analysis
of the ALVV low-density algorithm (`LL = log(L + 2)`):

- `clog_softLDGenerateCount_s_le`: proves that under polynomial low density
  `rG ≤ C_r (L + 1)^{p_r}` and shrinking buffer `w ≤ μ / (3 log L)`, the word-length power
  `Nat.clog D s` is bounded by an explicit constant `P` independent of `L` because
  `D = softLDGenerateCount q w etaLD ≥ 2^(72 ℓ)` grows faster than any fixed polynomial in `L`.
- `uniformLDBasisLogBound_le_quasipoly`: proves the uniform `O(LL² * (log(LL + 2))⁴)` bound on
  `uniformLDBasisLogBound`, covering both the merge-tree reference bond `Dref` and the Step 3
  reference bond `Dref1`.
- `fourthOrderLogScale_le_mul_log_log`: bounds the fourth-order soft-`Generate` logarithmic scale
  `fourthOrderLogScale q (min w 1) etaLD` by `cS * log(LL + 2)` whenever `μ / (12 LL) ≤ w`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ElementaryLogExpBounds

/-- For `L ≥ 2`, `1 ≤ log (L + 2)`. -/
theorem one_le_log_add_two {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)

/-- For `L ≥ 2`, `1 ≤ log (log (L + 2) + 2)`. -/
theorem one_le_log_log_add_two {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log (Real.log ((L : ℝ) + 2) + 2) := by
  have hLL := one_le_log_add_two hL
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hLL])

/-- Adding two exponential envelopes adds at most `1` to the larger exponent coefficient when
`1 ≤ Q`. -/
theorem add_le_exp_of_le_exp {a b c1 c2 Q : ℝ} (hQ : 1 ≤ Q)
    (ha : a ≤ Real.exp (c1 * Q)) (hb : b ≤ Real.exp (c2 * Q)) :
    a + b ≤ Real.exp ((1 + max c1 c2) * Q) := by
  have h1 : a ≤ Real.exp (max c1 c2 * Q) :=
    ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have h2 : b ≤ Real.exp (max c1 c2 * Q) :=
    hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
  have h2e : (2 : ℝ) ≤ Real.exp Q :=
    (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hQ)
  calc a + b ≤ 2 * Real.exp (max c1 c2 * Q) := by linarith only [h1, h2]
    _ ≤ Real.exp Q * Real.exp (max c1 c2 * Q) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp ((1 + max c1 c2) * Q) := by rw [← Real.exp_add]; congr 1; ring

/-- An upper bound on a natural number, together with its nonnegativity. -/
theorem natCast_nonneg_le {n : ℕ} {b : ℝ} (h : (n : ℝ) ≤ b) : 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ b :=
  ⟨n.cast_nonneg, h⟩

/-- Products of two-sided bounds: if `0 ≤ a ≤ b` and `0 ≤ c ≤ d` then `0 ≤ a * c ≤ b * d`.
Carrying both inequalities avoids proving nonnegativity again for every factor. -/
theorem mul_nonneg_le {a b c d : ℝ} (h : 0 ≤ a ∧ a ≤ b) (k : 0 ≤ c ∧ c ≤ d) :
    0 ≤ a * c ∧ a * c ≤ b * d :=
  ⟨mul_nonneg h.1 k.1, mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

/-- Powers of two-sided bounds: if `0 ≤ a ≤ b` then `0 ≤ a ^ n ≤ b ^ n`. -/
theorem pow_nonneg_le {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b) (n : ℕ) : 0 ≤ a ^ n ∧ a ^ n ≤ b ^ n :=
  ⟨pow_nonneg h.1 n, pow_le_pow_left₀ h.1 h.2 n⟩

/-- Multiplying two exponential envelopes adds their exponent coefficients. -/
theorem mul_le_exp_of_le_exp {a b c1 c2 Q : ℝ} (hb0 : 0 ≤ b)
    (ha : a ≤ Real.exp (c1 * Q)) (hb : b ≤ Real.exp (c2 * Q)) :
    a * b ≤ Real.exp ((c1 + c2) * Q) := by
  calc a * b ≤ Real.exp (c1 * Q) * Real.exp (c2 * Q) :=
        mul_le_mul ha hb hb0 (Real.exp_pos _).le
    _ = Real.exp ((c1 + c2) * Q) := by rw [← Real.exp_add]; congr 1; ring

/-- Raising an exponential envelope to a natural power multiplies its exponent coefficient. -/
theorem pow_le_exp_of_le_exp {a c Q : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (c * Q)) (k : ℕ) :
    a ^ k ≤ Real.exp (((k : ℝ) * c) * Q) := by
  calc a ^ k ≤ (Real.exp (c * Q)) ^ k := pow_le_pow_left₀ ha0 ha k
    _ = Real.exp (((k : ℝ) * c) * Q) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Taking `Nat.ceil` of a nonnegative exponential envelope increases the exponent coefficient by at
most `1` when `0 ≤ c` and `1 ≤ Q`. -/
theorem ceil_le_exp_of_le_exp {x c Q : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hQ : 1 ≤ Q)
    (h : x ≤ Real.exp (c * Q)) :
    ((Nat.ceil x : ℕ) : ℝ) ≤ Real.exp ((1 + c) * Q) := by
  have h1 : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ Real.exp (0 * Q) := by simp
  have h3 := add_le_exp_of_le_exp hQ h h2
  rw [max_eq_left hc] at h3
  exact h1.trans h3

private lemma half_log_add_two_le_log {L : ℕ} (hL : 2 ≤ L) :
    Real.log ((L : ℝ) + 2) / 2 ≤ Real.log (L : ℝ) := by
  have hsq : (L : ℝ) + 2 ≤ (L : ℝ) ^ 2 := by
    exact_mod_cast (show L + 2 ≤ L ^ 2 by nlinarith only [hL])
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]

private lemma rpow_quarter_three_quarters_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) ≤ x + y := by
  have hm : 0 ≤ max x y := le_trans hx (le_max_left x y)
  calc x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ)
      ≤ (max x y) ^ (1 / 4 : ℝ) * (max x y) ^ (3 / 4 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hx (le_max_left x y) (by norm_num))
          (Real.rpow_le_rpow hy (le_max_right x y) (by norm_num))
          (Real.rpow_nonneg hy _) (Real.rpow_nonneg hm _)
    _ = max x y := by
        by_cases h0 : max x y = 0
        · simp [h0]
        · rw [← Real.rpow_add (lt_of_le_of_ne hm (Ne.symm h0))]; norm_num
    _ ≤ x + y := max_le (by linarith only [hy]) (by linarith only [hx])

end ElementaryLogExpBounds

section BasisEnvelopes

/-- **Constant word-length power `Nat.clog D s ≤ P` independent of `L`.** Because the fourth-order
soft-`Generate` cardinality satisfies `D ≥ 2^(72 ℓ)` with
`ℓ ≥ 1 / w ≥ 3 log L / μ ≥ (3 / (2 μ)) LL`,
`log D ≥ (54 / μ) LL` grows at least linearly in `LL = log(L + 2)`, whereas `log s` grows linearly
in `LL` plus `log(log D)` under polynomial low density `rG ≤ C_r (L + 1)^{p_r}` and `β = 1 / L²`.
Hence `Nat.clog D s` is bounded by an explicit constant independent of `L`. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
theorem clog_softLDGenerateCount_s_le {L q rG : ℕ} {etaLD μ w C_r : ℝ} {p_r : ℕ}
    (hL : 2 ≤ L) (hq : 2 ≤ q) (hLD : 0 < etaLD) (hμ : 0 < μ) (hw : 0 < w)
    (hw_hi : w ≤ μ / (3 * Real.log (L : ℝ))) (hCr : 1 ≤ C_r) (hrG1 : 1 ≤ rG)
    (hrG : (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r) :
    let D := softLDGenerateCount q w etaLD
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
    Nat.clog D s ≤
      Nat.ceil ((12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * (μ / 54) + 2) := by
  intro D s
  let LL := Real.log ((L : ℝ) + 2)
  have hLL1 : 1 ≤ LL := one_le_log_add_two hL
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogL_lo : LL / 2 ≤ Real.log (L : ℝ) := half_log_add_two_le_log hL
  let ell := softLDTreeEll q w etaLD
  obtain ⟨_, _, _, hS20, hell100, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    softLDTree_scalar_calibration hq hw hLD.le
  have hg_pos : 0 < min w 1 := lt_min hw zero_lt_one
  have hell_lo : 1 / w ≤ (ell : ℝ) := by
    have h1 : (1 : ℝ) / w ≤ 1 / min w 1 := one_div_le_one_div_of_le hg_pos (min_le_left w 1)
    have h2 : 1 / min w 1 ≤ (1000000000000 : ℝ) * (etaLD + 3) ^ 2 *
        (fourthOrderLogScale q (min w 1) etaLD) ^ 2 / min w 1 := by
      rw [div_le_div_iff_of_pos_right hg_pos]
      have hSsq : (1 : ℝ) ≤ (fourthOrderLogScale q (min w 1) etaLD) ^ 2 :=
        one_le_pow₀ (by linarith only [hS20])
      have hesq : (1 : ℝ) ≤ (etaLD + 3) ^ 2 := one_le_pow₀ (by linarith only [hLD])
      nlinarith only [hSsq, hesq]
    exact h1.trans (h2.trans (Nat.le_ceil _))
  have hD_pow : 2 ^ (72 * ell) ≤ D := by
    have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hDc : 2 ^ (36 * ell) ≤
        (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) := by
      have hbase : 2 ≤ q * ell ^ 2 := by nlinarith only [hq, hk1]
      calc 2 ^ (36 * ell) ≤ (q * ell ^ 2) ^ (36 * ell) := Nat.pow_le_pow_left hbase _
        _ ≤ (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
        _ ≤ (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
            Nat.le_mul_of_pos_left _ (by omega)
    calc 2 ^ (72 * ell) = (2 ^ (36 * ell)) ^ 2 := by rw [← pow_mul]; ring_nf
      _ ≤ D := Nat.pow_le_pow_left hDc 2
  have hD2 : 2 ≤ D := (Nat.le_self_pow (by omega) 2).trans hD_pow
  have hlogD_lo : 54 * LL / μ ≤ Real.log (D : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlogD1 : (72 * (ell : ℝ)) * Real.log 2 ≤ Real.log (D : ℝ) := by
      have hcast : ((2 : ℝ) ^ (72 * ell)) ≤ (D : ℝ) := by exact_mod_cast hD_pow
      have h := Real.log_le_log (by positivity) hcast
      rwa [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    have h36 : 36 * (ell : ℝ) ≤ Real.log (D : ℝ) := by
      nlinarith only [hlogD1, hlog2, Nat.cast_nonneg (α := ℝ) ell]
    have hinvw : 3 * (LL / 2) / μ ≤ 1 / w := by
      calc 3 * (LL / 2) / μ ≤ 3 * Real.log (L : ℝ) / μ := by gcongr
        _ = 1 / (μ / (3 * Real.log (L : ℝ))) := by field_simp [hμ.ne', hlogL_pos.ne']
        _ ≤ 1 / w := one_div_le_one_div_of_le hw hw_hi
    have h54 : 54 * LL / μ = 36 * (3 * (LL / 2) / μ) := by ring
    rw [h54]
    exact (mul_le_mul_of_nonneg_left (hinvw.trans hell_lo) (by norm_num)).trans h36
  have hlogD_pos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le (by positivity) hlogD_lo
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 L (by omega)
  have hs_le : (s : ℝ) ≤ 4097 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) :=
    (Real.viable_node_uniform_sampling_size hD2 hrG1 hbeta0 hbeta1).2.1
  have hlogrG : Real.log (rG : ℝ) ≤ Real.log C_r + (p_r : ℝ) * LL := by
    have hL12 : (L : ℝ) + 1 ≤ (L : ℝ) + 2 := by linarith only []
    have hrG' : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
      hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL12 p_r)
        (by linarith only [hCr]))
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < rG)) hrG'
    rwa [Real.log_mul (by linarith only [hCr]) (by positivity), Real.log_pow] at h
  have hlogB : Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * LL := by
    rw [one_div_one_div, Real.log_pow]
    have : Real.log (L : ℝ) ≤ LL := Real.log_le_log (by positivity) (by linarith only [])
    push_cast; linarith only [this]
  have hlog4097 : Real.log (4097 : ℝ) ≤ 9 := by
    have h := log_le_three_mul_of_le_pow_twenty 4097 3 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hApos : 0 < 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) +
      Real.log (1 / (1 / (L : ℝ) ^ 2)) := by
    have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
    have h2 : 0 ≤ Real.log (1 / (1 / (L : ℝ) ^ 2)) := Real.log_nonneg (by
      rw [one_div_one_div]; exact_mod_cast Nat.one_le_pow 2 L (by omega))
    linarith only [h1, h2, hlogD_pos]
  have hs_pos : (0 : ℝ) < s := by
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
    have hceil : 4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) ≤ (s : ℝ) :=
      Nat.le_ceil _
    nlinarith only [hrGR, hApos, hceil]
  have hlogs : Real.log (s : ℝ) ≤
      (12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * LL + Real.log (D : ℝ) := by
    have h1 := Real.log_le_log hs_pos hs_le
    rw [Real.log_mul (by positivity) hApos.ne',
      Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 := Real.log_le_self hApos.le
    have hCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
    have h3 : (10 + 2 * Real.log C_r) * 1 ≤ (10 + 2 * Real.log C_r) * LL :=
      mul_le_mul_of_nonneg_left hLL1 (by linarith only [hCr_nn])
    linarith only [h1, h2, hlog4097, hlogrG, hlogB, h3]
  let P := Nat.ceil ((12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * (μ / 54) + 2)
  have hLL_D : LL ≤ (μ / 54) * Real.log (D : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogD_lo (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 54))
    have hsimp : μ / 54 * (54 * LL / μ) = LL := by field_simp [hμ.ne']
    linarith only [h, hsimp]
  have hCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
  have hcoeff_nn : 0 ≤ 12 + 2 * Real.log C_r + 2 * (p_r : ℝ) := by positivity
  have hP_ge : (12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * (μ / 54) + 1 ≤ (P : ℝ) := by
    have hceil : (12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * (μ / 54) + 2 ≤ (P : ℝ) := Nat.le_ceil _
    linarith only [hceil]
  have hlog_pow : Real.log (s : ℝ) ≤ Real.log (((D ^ P : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hLL_D hcoeff_nn
    have hmul2 := mul_le_mul_of_nonneg_right hP_ge hlogD_pos.le
    nlinarith only [hlogs, hmul, hmul2]
  have hs_powR : (s : ℝ) ≤ ((D ^ P : ℕ) : ℝ) :=
    (Real.log_le_log_iff hs_pos (by exact_mod_cast pow_pos (by omega : 0 < D) P)).mp hlog_pow
  have hs_pow : s ≤ D ^ P := by exact_mod_cast hs_powR
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < D)).mpr hs_pow

/-- Uniform quasipolynomial bound on `uniformLDBasisLogBound K' L q rInner etaLD v eps` whenever
`1 / v ≤ A_v * LL`, `rInner ≤ C_r * (L + 1)^{p_r}`, and `log (1 / eps) ≤ A_e * LL²`. Covers both
the merge-tree reference bond `Dref` (`v = 3 w`, `eps = 1 / 10000`) and the Step 3 reference bond
`Dref1` (`v = etaLD - c₁ ≥ μ / 2`, `eps = ζ²`). -/
theorem uniformLDBasisLogBound_le_quasipoly {K' etaLD C_r A_v A_e : ℝ} {q p_r : ℕ}
    (hK' : 0 < K') (hLD : 0 < etaLD) (hq : 2 ≤ q) (hCr : 1 ≤ C_r) (hAv : 1 ≤ A_v) (hAe : 1 ≤ A_e) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L rInner : ℕ) (v eps : ℝ), 2 ≤ L → 0 < v → 0 < eps → eps ≤ 1 →
        (rInner : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        1 / v ≤ A_v * Real.log ((L : ℝ) + 2) →
        Real.log (1 / eps) ≤ A_e * (Real.log ((L : ℝ) + 2)) ^ 2 →
        let LL := Real.log ((L : ℝ) + 2)
        uniformLDBasisLogBound K' L q rInner etaLD v eps ≤
          C * LL ^ 2 * (Real.log (LL + 2)) ^ 4 := by
  let C_g : ℝ := 1 + 6 * A_v + 12 / etaLD
  let C_u : ℝ := 2 + Real.log (q : ℝ) + Real.log C_g + Real.log (1 + etaLD)
  let C_a : ℝ := 16 + Real.log C_g + Real.log 2048 + Real.log C_r + (p_r : ℝ) + 3 + A_e +
    Real.log (1 + etaLD)
  let C_la : ℝ := 3 + Real.log C_a
  have hCg1 : 1 ≤ C_g := by
    dsimp only [C_g]; linarith only [hAv, show (0 : ℝ) ≤ 12 / etaLD by positivity]
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogLD_nn : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hCu1 : 1 ≤ C_u := by
    have : 0 ≤ Real.log C_g := Real.log_nonneg hCg1
    dsimp only [C_u]; linarith only [hlogq_nn, this, hlogLD_nn]
  have hCa1 : 1 ≤ C_a := by
    have h1 : 0 ≤ Real.log C_g := Real.log_nonneg hCg1
    have h2 : 0 ≤ Real.log (2048 : ℝ) := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log C_r := Real.log_nonneg hCr
    dsimp only [C_a]; linarith only [h1, h2, h3, hAe, hlogLD_nn, Nat.cast_nonneg (α := ℝ) p_r]
  have hCla1 : 1 ≤ C_la := by
    have : 0 ≤ Real.log C_a := Real.log_nonneg hCa1
    dsimp only [C_la]; linarith only [this]
  let C : ℝ := K' * (C_u ^ 3 * C_g + etaLD * C_u + (C_g + C_a) * C_u) * C_la
  refine ⟨C, by positivity, ?_⟩
  intro L rInner v eps hL hv heps heps1 hrInner hv_lo heps_lo LL
  have hLL1 : 1 ≤ LL := one_le_log_add_two hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_log_add_two hL
  have hLL_le_sq : LL ≤ LL ^ 2 := by nlinarith only [hLL1]
  have hlogLL_le : Real.log LL ≤ Real.log (LL + 2) :=
    Real.log_le_log (by linarith only [hLL1]) (by linarith only [])
  dsimp only [uniformLDBasisLogBound]
  set g := min (min v (etaLD / 2) / 6) 1
  have hg_pos : 0 < g := lt_min (div_pos (lt_min hv (half_pos hLD)) (by norm_num)) zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hinvg_ge1 : 1 ≤ 1 / g := (one_le_div hg_pos).mpr hg1
  have hinvg_le : 1 / g ≤ C_g * LL := by
    have hsplit : 1 / g ≤ 1 + 6 / v + 12 / etaLD := by
      rcases min_cases (min v (etaLD / 2) / 6) 1 with ⟨hge, _⟩ | ⟨hge, _⟩
      · rw [show g = min v (etaLD / 2) / 6 from hge]
        rcases min_cases v (etaLD / 2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, one_div_div]; linarith only [show (0 : ℝ) ≤ 12 / etaLD by positivity]
        · rw [hm, show 1 / (etaLD / 2 / 6) = 12 / etaLD by ring]
          linarith only [show (0 : ℝ) ≤ 6 / v by positivity]
      · rw [show g = 1 from hge, div_one]
        linarith only [show (0 : ℝ) ≤ 6 / v by positivity, show (0 : ℝ) ≤ 12 / etaLD by positivity]
    have h6v : 6 / v ≤ 6 * A_v * LL := by
      have := mul_le_mul_of_nonneg_left hv_lo (by norm_num : (0 : ℝ) ≤ 6)
      linarith only [this, show 6 * (1 / v) = 6 / v by ring]
    dsimp only [C_g]
    nlinarith only [hsplit, h6v, hLL1, show (0 : ℝ) ≤ 12 / etaLD by positivity]
  have hlog_invg : Real.log (1 / g) ≤ Real.log C_g + Real.log (LL + 2) := by
    have h := Real.log_le_log (by positivity) hinvg_le
    rw [Real.log_mul (by linarith only [hCg1]) (by linarith only [hLL1])] at h
    linarith only [h, hlogLL_le]
  set u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  have hu_nn : 0 ≤ u := by
    have : 0 ≤ Real.log (1 / g) := Real.log_nonneg hinvg_ge1
    dsimp only [u]; linarith only [hlogq_nn, this, hlogLD_nn]
  have hu_le : u ≤ C_u * Real.log (LL + 2) := by
    have hCg_nn : 0 ≤ Real.log C_g := Real.log_nonneg hCg1
    have hbase : 0 ≤ 1 + Real.log (q : ℝ) + Real.log C_g + Real.log (1 + etaLD) := by
      linarith only [hlogq_nn, hCg_nn, hlogLD_nn]
    have hmul := mul_le_mul_of_nonneg_left hLLL1 hbase
    dsimp only [u, C_u]; linarith only [hlog_invg, hmul]
  set a := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  have ha_ge1 : 1 ≤ a := by
    have h1 : 0 ≤ Real.log (1 / g) := Real.log_nonneg hinvg_ge1
    have h2 : 0 ≤ Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) := by
      apply Real.log_nonneg
      rw [one_le_div heps]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) L]
      have hr1 : (1 : ℝ) ≤ (rInner : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) rInner]
      nlinarith only [hL1, hr1, heps1]
    dsimp only [a]; linarith only [h1, h2, hlogLD_nn]
  have ha_le : a ≤ C_a * LL ^ 2 := by
    have hr1 : (rInner : ℝ) + 1 ≤ 2 * C_r * ((L : ℝ) + 2) ^ p_r := by
      have h1 : (1 : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r := by
        have hp : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ p_r :=
          one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])
        nlinarith only [hCr, hp]
      have h2 : (rInner : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
        hrInner.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only []) p_r) (by linarith only [hCr]))
      linarith only [h1, h2]
    have hprod : 1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps ≤
        (2048 * C_r * ((L : ℝ) + 2) ^ (p_r + 1)) * (1 / eps) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hL12 : (L : ℝ) + 1 ≤ (L : ℝ) + 2 := by linarith only []
      calc 1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1)
          ≤ 1024 * ((L : ℝ) + 2) * (2 * C_r * ((L : ℝ) + 2) ^ p_r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL12 (by norm_num)) hr1 (by positivity)
              (by positivity)
        _ = 2048 * C_r * ((L : ℝ) + 2) ^ (p_r + 1) := by rw [pow_succ]; ring
    have hlog_prod : Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) ≤
        Real.log 2048 + Real.log C_r + ((p_r : ℝ) + 1) * LL + A_e * LL ^ 2 := by
      have h := Real.log_le_log (by positivity) hprod
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith only [hCr]), Real.log_pow] at h
      push_cast at h
      linarith only [h, heps_lo]
    have hlogLL2_le : Real.log (LL + 2) ≤ 2 * LL := by
      have := Real.log_le_sub_one_of_pos (show 0 < LL + 2 by linarith only [hLL1])
      linarith only [this, hLL1]
    have hlogCg_nn : 0 ≤ Real.log C_g := Real.log_nonneg hCg1
    have hlog2048_nn : 0 ≤ Real.log (2048 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
    have h1_le_LL2 : 1 ≤ LL ^ 2 := one_le_pow₀ hLL1
    have hbase : 0 ≤ 16 + Real.log C_g + Real.log 2048 + Real.log C_r + Real.log (1 + etaLD) := by
      linarith only [hlogCg_nn, hlog2048_nn, hlogCr_nn, hlogLD_nn]
    have hlin : 0 ≤ (p_r : ℝ) + 3 := by positivity
    have h1 : (16 + Real.log C_g + Real.log 2048 + Real.log C_r + Real.log (1 + etaLD)) * 1 ≤
        (16 + Real.log C_g + Real.log 2048 + Real.log C_r + Real.log (1 + etaLD)) * LL ^ 2 :=
      mul_le_mul_of_nonneg_left h1_le_LL2 hbase
    have h2 : ((p_r : ℝ) + 3) * LL ≤ ((p_r : ℝ) + 3) * LL ^ 2 :=
      mul_le_mul_of_nonneg_left hLL_le_sq hlin
    dsimp only [a, C_a]
    linarith only [hlog_invg, hlog_prod, hlogLL2_le, h1, h2]
  have h1loga : 1 + Real.log a ≤ C_la * Real.log (LL + 2) := by
    have h := Real.log_le_log (by linarith only [ha_ge1]) ha_le
    rw [Real.log_mul (by linarith only [hCa1]) (by positivity), Real.log_pow] at h
    push_cast at h
    have hCa_nn : 0 ≤ Real.log C_a := Real.log_nonneg hCa1
    dsimp only [C_la]; nlinarith only [h, hlogLL_le, hLLL1, hCa_nn]
  have hterm1 : u ^ 3 / g ≤ C_u ^ 3 * C_g * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
    rw [div_eq_mul_one_div]
    have hu3 : u ^ 3 ≤ (C_u * Real.log (LL + 2)) ^ 3 := pow_le_pow_left₀ hu_nn hu_le 3
    calc u ^ 3 * (1 / g) ≤ (C_u * Real.log (LL + 2)) ^ 3 * (C_g * LL) :=
          mul_le_mul hu3 hinvg_le (by positivity) (by positivity)
      _ = C_u ^ 3 * C_g * LL * (Real.log (LL + 2)) ^ 3 := by ring
      _ ≤ C_u ^ 3 * C_g * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by gcongr
  have hterm2 : etaLD * u ≤ etaLD * C_u * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
    have hpow : Real.log (LL + 2) ≤ (Real.log (LL + 2)) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 2 := one_le_pow₀ hLLL1
      nlinarith only [hLLL1, this]
    have hsq1 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ hLL1
    have hmul : Real.log (LL + 2) ≤ LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
      nlinarith only [hpow, hsq1, hLLL1]
    calc etaLD * u ≤ etaLD * (C_u * Real.log (LL + 2)) :=
          mul_le_mul_of_nonneg_left hu_le hLD.le
      _ = (etaLD * C_u) * Real.log (LL + 2) := by ring
      _ ≤ (etaLD * C_u) * (LL ^ 2 * (Real.log (LL + 2)) ^ 3) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = etaLD * C_u * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by ring
  have hterm3 : (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u ≤
      (C_g + C_a) * C_u * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
    have hmix : (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤ (C_g + C_a) * LL ^ 2 := by
      calc (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)
          ≤ 1 / g + a :=
            rpow_quarter_three_quarters_le_add (by positivity) (by linarith only [ha_ge1])
        _ ≤ C_g * LL + C_a * LL ^ 2 := add_le_add hinvg_le ha_le
        _ ≤ C_g * LL ^ 2 + C_a * LL ^ 2 := by nlinarith only [hLL_le_sq, hCg1]
        _ = (C_g + C_a) * LL ^ 2 := by ring
    have hpow : Real.log (LL + 2) ≤ (Real.log (LL + 2)) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 2 := one_le_pow₀ hLLL1
      nlinarith only [hLLL1, this]
    calc (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u
        ≤ ((C_g + C_a) * LL ^ 2) * (C_u * Real.log (LL + 2)) :=
          mul_le_mul hmix hu_le hu_nn (by positivity)
      _ ≤ (C_g + C_a) * C_u * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
          have : 0 ≤ (C_g + C_a) * C_u * LL ^ 2 := by positivity
          nlinarith only [hpow, this]
  have hsum : u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u ≤
      (C_u ^ 3 * C_g + etaLD * C_u + (C_g + C_a) * C_u) * LL ^ 2 * (Real.log (LL + 2)) ^ 3 := by
    linarith only [hterm1, hterm2, hterm3]
  have h1loga_nn : 0 ≤ 1 + Real.log a := by
    have := Real.log_nonneg ha_ge1; linarith only [this]
  calc K' * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log a)
      ≤ K' * ((C_u ^ 3 * C_g + etaLD * C_u + (C_g + C_a) * C_u) * LL ^ 2 *
          (Real.log (LL + 2)) ^ 3) * (C_la * Real.log (LL + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum hK'.le) h1loga h1loga_nn (by positivity)
    _ = C * LL ^ 2 * (Real.log (LL + 2)) ^ 4 := by dsimp only [C]; ring

/-- **Log-log bound on the fourth-order soft-`Generate` scale `S`.** Whenever `L ≥ 2`, `q ≥ 2`,
`0 < μ ≤ etaLD`, and `μ / (12 LL) ≤ w`, `fourthOrderLogScale q (min w 1) etaLD` is bounded by
`cS * Real.log (LL + 2)` with `cS` independent of `(L, w)`. -/
theorem fourthOrderLogScale_le_mul_log_log {L q : ℕ} {etaLD μ w : ℝ}
    (hL : 2 ≤ L) (hq : 2 ≤ q) (hLD : 0 < etaLD) (hμ : 0 < μ) (hw : 0 < w)
    (hw_lo : μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w) :
    let LL := Real.log ((L : ℝ) + 2)
    let cS : ℝ := Real.log (q : ℝ) + Real.log (1 + 12 / μ) + Real.log (etaLD + 3) + 21
    fourthOrderLogScale q (min w 1) etaLD ≤ cS * Real.log (LL + 2) := by
  intro LL cS
  have hLL1 : 1 ≤ LL := one_le_log_add_two hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_log_add_two hL
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  set g := min w 1
  have hg_pos : 0 < g := lt_min hw zero_lt_one
  have hinvg : 1 / g ≤ (1 + 12 / μ) * LL := by
    rcases min_cases w 1 with ⟨hgw, _⟩ | ⟨hg1, _⟩
    · rw [show g = w from hgw]
      have h1 : 1 / w ≤ 12 * LL / μ := by
        have := one_div_le_one_div_of_le (by positivity) hw_lo
        rwa [one_div_div] at this
      have h2 : 12 * LL / μ = (12 / μ) * LL := by ring
      nlinarith only [h1, h2, hLL1]
    · rw [show g = 1 from hg1, div_one]
      nlinarith only [hLL1, show (0 : ℝ) ≤ 12 / μ by positivity]
  have hlog_qg : Real.log ((q : ℝ) / g) ≤
      Real.log (q : ℝ) + Real.log (1 + 12 / μ) + Real.log (LL + 2) := by
    have h1 : (q : ℝ) / g ≤ (q : ℝ) * ((1 + 12 / μ) * LL) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvg (Nat.cast_nonneg q)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by exact_mod_cast (by omega : q ≠ 0)) (by positivity),
      Real.log_mul (by positivity) (by linarith only [hLL1])] at h2
    have h3 : Real.log LL ≤ Real.log (LL + 2) :=
      Real.log_le_log (by linarith only [hLL1]) (by linarith only [])
    linarith only [h2, h3]
  have hlog12 : 0 ≤ Real.log (1 + 12 / μ) :=
    Real.log_nonneg (by linarith only [show 0 < 12 / μ by positivity])
  have hlogLD3 : 0 ≤ Real.log (etaLD + 3) := Real.log_nonneg (by linarith only [hLD])
  have hconst : 0 ≤ Real.log (q : ℝ) + Real.log (1 + 12 / μ) + Real.log (etaLD + 3) + 20 := by
    linarith only [hlogq_nn, hlog12, hlogLD3]
  have hmul := mul_le_mul_of_nonneg_left hLLL1 hconst
  dsimp only [fourthOrderLogScale, cS]; linarith only [hlog_qg, hmul]

end BasisEnvelopes

end TNLean.MPS.AreaLaw.ALVV
