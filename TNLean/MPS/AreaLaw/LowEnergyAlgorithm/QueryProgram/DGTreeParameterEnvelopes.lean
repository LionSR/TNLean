/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement

/-!
# Polynomial parameter and Step 3 bond envelopes for `dgAlgorithmProgram`

This module bounds the per-node sample size `s`, the fourth-order soft-`Generate` MPO bond `Bop`,
the Step 3 iteration count `τ`, and the certified Step 3 output MPS bond `Bout` of the iterated
factor-`D` degenerate-ground-space algorithm (`t:alg1`) at `w = min 1 (γ / 4)`, `etaLD = 3 w`, and
`β = 1 / L²`:

- `dg_sampling_size_le_poly`: polynomial envelope `s ≤ C_s * (L + 2)^{p_r + 1}`.
- `softLDGenerateMPOBond_dg_le_poly`: polynomial envelope `Bop ≤ C_B * (L + 2)^{P_B}` with
  explicit `P_B ≤ 2 × 10²⁹ * (1 + 4 / γ)² * log q * S⁴` (`S = fourthOrderLogScale q w (3 w)`).
- `dgTree_step3_bout_le_poly`: simultaneous polynomial bounds `s ≤ C_s * (L + 2)^{p_r + 1}`,
  `τ ≤ C_τ * (L + 2)^2`, and `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}` (with `(q, γ)`-
  independent degree).

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section PolynomialCombinators

private lemma one_le_add_two_pow (L k : ℕ) : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ k :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])

private lemma pow_add_two_mono {L a b : ℕ} (hab : a ≤ b) :
    ((L : ℝ) + 2) ^ a ≤ ((L : ℝ) + 2) ^ b :=
  pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L]) hab

private lemma poly_of_const {L a : ℕ} {x C : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ C * ((L : ℝ) + 2) ^ a :=
  hx.trans (le_mul_of_one_le_right hC (one_le_add_two_pow L a))

private lemma poly_mul {L a b : ℕ} {x y Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hy : 0 ≤ y)
    (hx : x ≤ Cx * ((L : ℝ) + 2) ^ a) (hyb : y ≤ Cy * ((L : ℝ) + 2) ^ b) :
    x * y ≤ (Cx * Cy) * ((L : ℝ) + 2) ^ (a + b) :=
  (mul_le_mul hx hyb hy (mul_nonneg hCx (by positivity))).trans_eq (by rw [pow_add]; ring)

private lemma poly_pow {L a : ℕ} {x C : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ C * ((L : ℝ) + 2) ^ a)
    (k : ℕ) : x ^ k ≤ C ^ k * ((L : ℝ) + 2) ^ (k * a) := by
  calc x ^ k ≤ (C * ((L : ℝ) + 2) ^ a) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = C ^ k * ((L : ℝ) + 2) ^ (k * a) := by rw [mul_pow, ← pow_mul, mul_comm a k]

private lemma poly_ceil {L a : ℕ} {x C : ℝ} (hx : 0 ≤ x) (h : x ≤ C * ((L : ℝ) + 2) ^ a) :
    ((⌈x⌉₊ : ℕ) : ℝ) ≤ (C + 1) * ((L : ℝ) + 2) ^ a := by
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ a := one_le_add_two_pow L a
  linarith only [h1, h, h2]

private lemma half_le_log_of_two_le {q : ℕ} (hq : 2 ≤ q) : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
  have hsq : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
    nlinarith only [hpow, Real.exp_pos (1 / 2 : ℝ)]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) (hsq.trans hq2)

private lemma dg_log_inv_beta_le {L : ℕ} (hL : 2 ≤ L) :
    Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * ((L : ℝ) + 2) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [one_div_one_div, Real.log_pow]
  have hlog : Real.log (L : ℝ) ≤ (L : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  push_cast; linarith only [hlog]

end PolynomialCombinators

section DGParameterEnvelopes

/-- **Polynomial envelope for the factor-`D` base sample size `s`.** Under polynomial ground
degeneracy `rG ≤ C_r (L + 1)^{p_r}` and `β = 1 / L²`, `s ≤ C_s * (L + 2)^{p_r + 1}`. Supporting
ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dg_sampling_size_le_poly {q p_r : ℕ} {γ C_r : ℝ}
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) :
    let w := min (1 : ℝ) (γ / 4)
    let D := softLDGenerateCount q w (3 * w)
    ∃ C_s : ℝ, 1 ≤ C_s ∧
      ∀ (L rG : ℕ), 2 ≤ L → 1 ≤ rG → (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        let beta' := (1 / (L : ℝ) ^ 2) / ((L : ℝ) + (rG : ℝ) + 10)
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
        (s : ℝ) ≤ C_s * ((L : ℝ) + 2) ^ (p_r + 1) := by
  intro w D
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ 3 * w := by positivity
  have hD2 : 2 ≤ D := (softLDTree_parameter_summary (L := 2) hq hw heta0).2.2.1
  have hD20 : 20 ^ 20 ≤ D := softLDTree_count_ge_pow_twenty hq hw heta0
  let Clog : ℝ := 1 + Real.log C_r + (p_r : ℝ) + Real.log (D : ℝ) + Real.log (C_r + 11) +
    ((p_r : ℝ) + 3)
  have hClog_nn : 0 ≤ Clog := by
    have h1 : 0 ≤ Real.log C_r := Real.log_nonneg hCr
    have h2 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have h3 : 0 ≤ Real.log (C_r + 11) := Real.log_nonneg (by linarith only [hCr])
    dsimp only [Clog]; positivity
  refine ⟨4097 * C_r * Clog + 1, by nlinarith only [hCr, hClog_nn], ?_⟩
  intro L rG hL hrG1 hrG beta' s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hL2R]
  obtain ⟨hbeta'0, hbeta'1, _, _, _⟩ :=
    clog_add_one_mul_sub_beta_le hD20 hrG1 hbeta0 hbeta1 (dg_log_inv_beta_le hL)
  have hs_ub := (Real.viable_node_uniform_sampling_size hD2 hrG1 hbeta'0 hbeta'1.le).2.1
  change (s : ℝ) ≤ 4097 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')) at hs_ub
  have hrG_le : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
    hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
      (by linarith only [hCr]))
  have hLL_le : Real.log ((L : ℝ) + 2) ≤ (L : ℝ) + 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
  have hLL1 : 1 ≤ Real.log ((L : ℝ) + 2) := one_le_log_add_two hL
  have hlogr : Real.log (rG : ℝ) ≤ Real.log C_r + (p_r : ℝ) * Real.log ((L : ℝ) + 2) := by
    have hrGpos : (0 : ℝ) < rG := by exact_mod_cast hrG1
    calc Real.log (rG : ℝ) ≤ Real.log (C_r * ((L : ℝ) + 2) ^ p_r) := Real.log_le_log hrGpos hrG_le
      _ = Real.log C_r + (p_r : ℝ) * Real.log ((L : ℝ) + 2) := by
          rw [Real.log_mul (by linarith only [hCr]) (by positivity), Real.log_pow]
  have hinv_beta' : 1 / beta' ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 3) := by
    have heq : 1 / beta' = (L : ℝ) ^ 2 * ((L : ℝ) + (rG : ℝ) + 10) := by
      dsimp only [beta']; field_simp [hLpos.ne']
    rw [heq]
    have hL2pow : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ hLpos.le (by linarith) 2
    have hsum : (L : ℝ) + (rG : ℝ) + 10 ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1) := by
      have h1 : (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ (p_r + 1) :=
        (show (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ 1 by rw [pow_one]; linarith only [hLpos]).trans
          (mul_le_mul_of_nonneg_left (pow_add_two_mono (by omega)) (by norm_num))
      have h2 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ (p_r + 1) :=
        hrG_le.trans
          (mul_le_mul_of_nonneg_left (pow_add_two_mono (by omega)) (by linarith only [hCr]))
      linarith only [h1, h2]
    exact (mul_le_mul hL2pow hsum (by positivity) (by positivity)).trans_eq
      (by rw [show p_r + 3 = 2 + (p_r + 1) by omega, pow_add]; ring)
  have hlogb' : Real.log (1 / beta') ≤
      Real.log (C_r + 11) + ((p_r : ℝ) + 3) * Real.log ((L : ℝ) + 2) := by
    calc Real.log (1 / beta')
        ≤ Real.log ((C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 3)) :=
          Real.log_le_log (by positivity) hinv_beta'
      _ = Real.log (C_r + 11) + ((p_r : ℝ) + 3) * Real.log ((L : ℝ) + 2) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hbracket : 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') ≤
      Clog * ((L : ℝ) + 2) := by
    have h1 : 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') ≤
        Clog * Real.log ((L : ℝ) + 2) := by
      have hlr0 : 0 ≤ Real.log C_r := Real.log_nonneg hCr
      have hlD0 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
      have hlC0 : 0 ≤ Real.log (C_r + 11) := Real.log_nonneg (by linarith only [hCr])
      dsimp only [Clog]
      nlinarith only [hlogr, hlogb', hLL1, hlr0, hlD0, hlC0]
    exact h1.trans (mul_le_mul_of_nonneg_left hLL_le hClog_nn)
  have hbr0 : 0 ≤ 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') := by
    have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
    have h2 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have h3 : 0 ≤ Real.log (1 / beta') := Real.log_nonneg ((one_le_div hbeta'0).2 hbeta'1.le)
    linarith only [h1, h2, h3]
  have h1 := poly_mul (a := p_r) (b := 1) (by linarith only [hCr]) hbr0 hrG_le
    (by simpa only [pow_one] using hbracket)
  have hmain : 4097 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')) ≤
      (4097 * C_r * Clog) * ((L : ℝ) + 2) ^ (p_r + 1) := by
    calc 4097 * (rG : ℝ) * (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta'))
        = 4097 * ((rG : ℝ) *
            (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta'))) := by ring
      _ ≤ 4097 * (C_r * Clog * ((L : ℝ) + 2) ^ (p_r + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (4097 * C_r * Clog) * ((L : ℝ) + 2) ^ (p_r + 1) := by ring
  exact hs_ub.trans (hmain.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- **Polynomial `n^{Õ(γ⁻²)}` MPO bond bound for fourth-order soft-`Generate` in the gapped
regime (`w = min 1 (γ / 4)`, `etaLD = 3 w`).** Proves `Bop ≤ C_B * (L + 2)^{P_B}` with explicit
degree `P_B = ⌈110 ℓ² log q⌉₊ ≤ 2 × 10²⁹ * (1 + 4 / γ)² * log q * S⁴`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem softLDGenerateMPOBond_dg_le_poly {q : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    (P_B : ℝ) ≤ (2e29 : ℝ) * (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 ∧
      ∃ C_B : ℝ, 1 ≤ C_B ∧
        ∀ L : ℕ, (softLDGenerateMPOBond L q w etaLD : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B := by
  intro w etaLD S ell P_B
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have hw1 : w ≤ 1 := min_le_left 1 (γ / 4)
  have hg_eq : min w 1 = w := min_eq_left hw1
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  have hS20 : 20 ≤ S := by
    have := (softLDTree_scalar_calibration hq hw heta0).2.2.2.1
    rwa [hg_eq] at this
  have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := half_le_log_of_two_le hq
  have hinvw : 1 / w ≤ 1 + 4 / γ := by
    have h1 : 1 / w = max 1 (4 / γ) := by
      dsimp only [w]
      by_cases h : (1 : ℝ) ≤ γ / 4
      · rw [min_eq_left h, max_eq_left (by rw [div_le_one hγ]; linarith only [h])]; norm_num
      · push Not at h
        rw [min_eq_right h.le, max_eq_right (by rw [one_le_div hγ]; linarith only [h])]
        field_simp [hγ.ne']
    rw [h1]
    exact max_le (by linarith only [show (0 : ℝ) < 4 / γ by positivity]) (by linarith)
  have hell_ub : (ell : ℝ) ≤ (37e12 : ℝ) * S ^ 2 * (1 + 4 / γ) := by
    have hceil : (ell : ℝ) ≤ (1000000000000 : ℝ) * (etaLD + 3) ^ 2 * S ^ 2 / w + 1 := by
      dsimp only [ell, softLDTreeEll, S]
      rw [hg_eq]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have heta6 : (etaLD + 3) ^ 2 ≤ 36 := by
      have : etaLD ≤ 3 := by dsimp only [etaLD]; linarith only [hw1]
      nlinarith only [this, heta0]
    have hterm : (1000000000000 : ℝ) * (etaLD + 3) ^ 2 * S ^ 2 / w ≤
        (36e12 : ℝ) * S ^ 2 * (1 + 4 / γ) := by
      rw [div_eq_mul_one_div]
      have hA : (1000000000000 : ℝ) * (etaLD + 3) ^ 2 * S ^ 2 ≤ (36e12 : ℝ) * S ^ 2 := by
        nlinarith only [heta6, sq_nonneg S]
      exact mul_le_mul hA hinvw (by positivity) (by positivity)
    have h1_le : (1 : ℝ) ≤ (1e12 : ℝ) * S ^ 2 * (1 + 4 / γ) := by
      have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith only [hS20]
      have hg1 : (1 : ℝ) ≤ 1 + 4 / γ := by linarith only [show (0 : ℝ) < 4 / γ by positivity]
      nlinarith only [hS2, hg1]
    linarith only [hceil, hterm, h1_le]
  have hPB_le : (P_B : ℝ) ≤ (2e29 : ℝ) * (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
    have hceil : (P_B : ℝ) ≤ 110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hellsq : (ell : ℝ) ^ 2 ≤ (37e12 : ℝ) ^ 2 * S ^ 4 * (1 + 4 / γ) ^ 2 := by
      calc (ell : ℝ) ^ 2 ≤ ((37e12 : ℝ) * S ^ 2 * (1 + 4 / γ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg ell) hell_ub 2
        _ = (37e12 : ℝ) ^ 2 * S ^ 4 * (1 + 4 / γ) ^ 2 := by ring
    have hprod : 110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ) ≤
        (110 * (37e12 : ℝ) ^ 2) * (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hellsq (by norm_num : (0 : ℝ) ≤ 110))
        (by linarith only [hlogq])
      exact h.trans_eq (by ring)
    have h1_le : (1 : ℝ) ≤ (1e28 : ℝ) * (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
      have hS4 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith only [hS20])
      have hg2 : (1 : ℝ) ≤ (1 + 4 / γ) ^ 2 :=
        one_le_pow₀ (by linarith only [show (0 : ℝ) < 4 / γ by positivity])
      have h12 : (1 / 2 : ℝ) ≤ (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) := by
        nlinarith only [hg2, hlogq]
      have h13 : (1 / 2 : ℝ) ≤ (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
        nlinarith only [h12, hS4]
      nlinarith only [h13]
    have hcoeff : (110 * (37e12 : ℝ) ^ 2 + 1e28) ≤ 2e29 := by norm_num
    have hfac_nn : 0 ≤ (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
      have : 0 ≤ Real.log (q : ℝ) := by linarith only [hlogq]
      positivity
    nlinarith only [hceil, hprod, h1_le, hcoeff, hfac_nn]
  refine ⟨hPB_le, Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ)), ?_, ?_⟩
  · exact Real.one_le_exp (by
      have : 0 ≤ S := by linarith only [hS20]
      have : 0 ≤ Real.log (q : ℝ) := by linarith only [hlogq]
      positivity)
  · intro L
    have hsum : (softLDGenerateMPOBond L q w etaLD : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 *
          (10 * Real.log ((L : ℝ) + 2) + 101 * fourthOrderLogScale q (min w 1) etaLD) *
          Real.log (q : ℝ)) :=
      (softLDTree_parameter_summary (L := L) hq hw heta0).2.2.2.2.2.2.2
    rw [hg_eq] at hsum
    have hexp_eq :
        11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) * Real.log (q : ℝ) =
        1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ) +
          (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ)) * Real.log ((L : ℝ) + 2) := by ring
    have hlogL2 : 0 ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
    have hPB_ge : 110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ) ≤ (P_B : ℝ) := Nat.le_ceil _
    calc (softLDGenerateMPOBond L q w etaLD : ℝ)
        ≤ Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ) +
            (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ)) * Real.log ((L : ℝ) + 2)) := by
          rwa [hexp_eq] at hsum
      _ ≤ Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ) +
            (P_B : ℝ) * Real.log ((L : ℝ) + 2)) :=
          Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hPB_ge hlogL2))
      _ = Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ)) * ((L : ℝ) + 2) ^ P_B := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- **Step 3 output MPS bond and schedule bounds with `(q, γ)`-independent polynomial degree.**
Proves simultaneous polynomial bounds `s ≤ C_s (L + 2)^{p_r + 1}`, `τ ≤ C_τ (L + 2)^2`, and
`Bout ≤ C_out (L + 2)^{6 p_r + 2 p_δ + 12}` for `dgAlgorithmProgram`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dgTree_step3_bout_le_poly {K' γ C_r C_δ : ℝ} {q p_r p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let D := softLDGenerateCount q w (3 * w)
    ∃ C_s C_τ C_out : ℝ, 1 ≤ C_s ∧ 1 ≤ C_τ ∧ 1 ≤ C_out ∧
      ∀ (L rG : ℕ) (δ : ℝ), 2 ≤ L → 1 ≤ rG →
        (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let beta' := (1 / (L : ℝ) ^ 2) / ((L : ℝ) + (rG : ℝ) + 10)
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
        let delta' := dgStep3TargetCloseness δ γ L
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let Bout := dgAffineRefinementOutputBond K' L q (D * s) rG γ δ
        (s : ℝ) ≤ C_s * ((L : ℝ) + 2) ^ (p_r + 1) ∧
          (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) ^ 2 ∧
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) := by
  intro w D
  obtain ⟨C_s, hCs1, hs_poly⟩ := dg_sampling_size_le_poly (q := q) (p_r := p_r) hq hγ hCr
  let C_d : ℝ := 2 + 4 * C_δ * max (1 / γ) 1
  have hCd1 : 1 ≤ C_d := by
    have : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
    dsimp only [C_d]; linarith only [this]
  let C_logd : ℝ := Real.log (4 * C_d) + ((p_δ : ℝ) + 1)
  have hClogd_nn : 0 ≤ C_logd := by
    have : 0 ≤ Real.log (4 * C_d) := Real.log_nonneg (by linarith only [hCd1])
    dsimp only [C_logd]; positivity
  let C_τ : ℝ := (2 * (γ + 1) / γ) * C_logd + 1
  have hCτ1 : 1 ≤ C_τ := by
    have : 0 ≤ (2 * (γ + 1) / γ) * C_logd := by positivity
    dsimp only [C_τ]; linarith only [this]
  let C_ζ : ℝ := 256 * C_τ * C_d
  have hCζ1 : 1 ≤ C_ζ := by dsimp only [C_ζ]; nlinarith only [hCτ1, hCd1]
  obtain ⟨C_ref1, hCref1_pos, href1_poly⟩ := dg_reference_bond_le_rpow (K := K') (γ := γ)
    (C_r := C_r) (C_ε := C_ζ ^ 2) (α := 1) (q := q) (p_r := p_r) (p_ε := 2 * p_δ + 6)
    hK' (by omega) hγ hCr (one_le_pow₀ hCζ1) zero_lt_one
  let C_Dref1 : ℝ := C_r ^ 2 * C_ref1
  have hCDref1_nn : 0 ≤ C_Dref1 := by positivity
  let C_xiR : ℝ := C_ζ * C_Dref1
  let C_out : ℝ := max 1 ((D : ℝ) * C_s * ((D : ℝ) * C_s * C_xiR ^ 2 + 1))
  refine ⟨C_s, C_τ, C_out, hCs1, hCτ1, le_max_left _ _, ?_⟩
  intro L rG δ hL hrG1 hrG hδ0 hδ1 hδinv beta' s delta' τ Bout
  have hs_le := hs_poly L rG hL hrG1 hrG
  have hrG_le : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
    hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
      (by linarith only [hCr]))
  have hd0 : 0 < delta' := lt_min (by norm_num) (div_pos (lt_min (by positivity) (by positivity))
    (by positivity))
  have hd_half : delta' ≤ 1 / 2 := min_le_left _ _
  have hinv_d : 1 / delta' ≤ C_d * ((L : ℝ) + 2) ^ (p_δ + 1) := by
    have hinv_delta : 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p_δ :=
      hδinv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_δ)
        (by linarith only [hCδ]))
    have hbranch2 : 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) ≤
        (4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ (p_δ + 1) := by
      have hmin_pos : 0 < min (δ * γ / 4) (δ / 4) := lt_min (by positivity) (by positivity)
      rw [one_div_div, div_eq_mul_one_div]
      have h1 : 1 / min (δ * γ / 4) (δ / 4) ≤ 4 * max (1 / γ) 1 * (1 / δ) := by
        rw [div_le_iff₀ hmin_pos]
        rcases le_total (δ * γ / 4) (δ / 4) with hle | hle
        · rw [min_eq_left hle]
          have hmax : 1 / γ ≤ max (1 / γ) 1 := le_max_left _ _
          have hmul : 4 * (1 / γ) * (1 / δ) * (δ * γ / 4) = 1 := by
            field_simp [hγ.ne', hδ0.ne']
          have hle2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 4))
              (by positivity : (0 : ℝ) ≤ 1 / δ)) (by positivity : (0 : ℝ) ≤ δ * γ / 4)
          linarith only [hmul, hle2]
        · rw [min_eq_right hle]
          have hmax : (1 : ℝ) ≤ max (1 / γ) 1 := le_max_right _ _
          have hmul : 4 * (1 : ℝ) * (1 / δ) * (δ / 4) = 1 := by field_simp [hδ0.ne']
          have hle2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 4))
              (by positivity : (0 : ℝ) ≤ 1 / δ)) (by positivity : (0 : ℝ) ≤ δ / 4)
          linarith only [hmul, hle2]
      have h2 : 1 / min (δ * γ / 4) (δ / 4) ≤ (4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ p_δ :=
        h1.trans ((mul_le_mul_of_nonneg_left hinv_delta (by positivity)).trans_eq (by ring))
      have h3 := poly_mul (a := 1) (b := p_δ) (by norm_num) (by positivity)
        (show (L : ℝ) + 1 ≤ 1 * ((L : ℝ) + 2) ^ 1 by rw [pow_one, one_mul]; linarith) h2
      exact h3.trans_eq (by rw [add_comm 1 p_δ]; ring)
    have hinv_min : 1 / delta' = max 2 (1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))) := by
      dsimp only [delta', dgStep3TargetCloseness]
      by_cases h : (1 / 2 : ℝ) ≤ min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)
      · rw [min_eq_left h]
        have hle : 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) ≤ 2 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
          linarith only [this]
        rw [max_eq_left hle]; norm_num
      · push Not at h
        rw [min_eq_right h.le]
        have hge : 2 ≤ 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) := by
          have hpos : 0 < min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1) :=
            div_pos (lt_min (by positivity) (by positivity)) (by positivity)
          have := one_div_le_one_div_of_le hpos h.le
          linarith only [this]
        rw [max_eq_right hge]
    rw [hinv_min]
    refine max_le ?_ ?_
    · exact poly_of_const (by linarith only [hCd1]) (by
        have : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
        dsimp only [C_d]; linarith only [this])
    · exact hbranch2.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [C_d]; linarith) (by positivity))
  have hτ_le : (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) ^ 2 := by
    have hA_le : affineFilterScale L γ ≤ 2 * (γ + 1) * ((L : ℝ) + 2) := by
      dsimp only [affineFilterScale]
      nlinarith only [hγ, Nat.cast_nonneg (α := ℝ) L]
    have hlog_le : Real.log (4 / delta') ≤ C_logd * ((L : ℝ) + 2) := by
      have h4d : 4 / delta' ≤ (4 * C_d) * ((L : ℝ) + 2) ^ (p_δ + 1) := by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left hinv_d (by norm_num)).trans_eq (by ring)
      have h1 : Real.log (4 / delta') ≤
          Real.log (4 * C_d) + ((p_δ : ℝ) + 1) * Real.log ((L : ℝ) + 2) := by
        calc Real.log (4 / delta')
            ≤ Real.log ((4 * C_d) * ((L : ℝ) + 2) ^ (p_δ + 1)) :=
              Real.log_le_log (by positivity) h4d
          _ = Real.log (4 * C_d) + ((p_δ : ℝ) + 1) * Real.log ((L : ℝ) + 2) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have hLL1 : 1 ≤ Real.log ((L : ℝ) + 2) := one_le_log_add_two hL
      have hLL_le : Real.log ((L : ℝ) + 2) ≤ (L : ℝ) + 2 := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
      have hl40 : 0 ≤ Real.log (4 * C_d) := Real.log_nonneg (by linarith only [hCd1])
      have h2 : Real.log (4 / delta') ≤ C_logd * Real.log ((L : ℝ) + 2) := by
        dsimp only [C_logd]; nlinarith only [h1, hLL1, hl40]
      exact h2.trans (mul_le_mul_of_nonneg_left hLL_le hClogd_nn)
    have harg_le : (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') ≤
        ((2 * (γ + 1) / γ) * C_logd) * ((L : ℝ) + 2) ^ 2 := by
      have hden : 2 * (γ / 2 - 0) = γ := by ring
      rw [hden]
      have hlog0 : 0 ≤ Real.log (4 / delta') :=
        Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd_half]))
      have hfrac : affineFilterScale L γ / γ ≤ (2 * (γ + 1) / γ) * ((L : ℝ) + 2) := by
        rw [div_le_iff₀ hγ]
        exact hA_le.trans_eq (by field_simp [hγ.ne'])
      exact (mul_le_mul hfrac hlog_le hlog0 (by positivity)).trans_eq (by ring)
    have harg0 : 0 ≤ (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') := by
      have hden : 2 * (γ / 2 - 0) = γ := by ring
      rw [hden]
      have hA0 : 0 ≤ affineFilterScale L γ := by dsimp only [affineFilterScale]; positivity
      have hlog0 : 0 ≤ Real.log (4 / delta') :=
        Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd_half]))
      positivity
    dsimp only [τ, ldAffineRefinementSteps]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (poly_of_const (by linarith only [hCτ1]) hCτ1) (poly_ceil harg0 harg_le)
  have hMamp : ldAffineAmplificationBound L γ 0 (γ / 2) delta' = 1 := by
    simp [ldAffineAmplificationBound]
  let ζ := ldAffinePerStepBudget L γ 0 (γ / 2) delta'
  have hζ_eq : ζ = delta' / (256 * (τ : ℝ)) := by
    dsimp only [ζ, ldAffinePerStepBudget]; rw [hMamp, mul_one]
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ1
  have hζ0 : 0 < ζ := by rw [hζ_eq]; exact div_pos hd0 (by positivity)
  have hζ1 : ζ ≤ 1 := by
    rw [hζ_eq, div_le_one (by positivity)]
    have hτR : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
    nlinarith only [hd_half, hτR]
  have hinv_ζ : 1 / ζ ≤ C_ζ * ((L : ℝ) + 2) ^ (p_δ + 3) := by
    have heq : 1 / ζ = 256 * (τ : ℝ) * (1 / delta') := by
      rw [hζ_eq]; field_simp [hd0.ne']
    rw [heq]
    have h1 := poly_mul (a := 2) (b := p_δ + 1) (by linarith only [hCτ1]) (by positivity)
      hτ_le hinv_d
    calc 256 * (τ : ℝ) * (1 / delta') = 256 * ((τ : ℝ) * (1 / delta')) := by ring
      _ ≤ 256 * (C_τ * C_d * ((L : ℝ) + 2) ^ (2 + (p_δ + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = C_ζ * ((L : ℝ) + 2) ^ (p_δ + 3) := by
          rw [show 2 + (p_δ + 1) = p_δ + 3 by omega]; dsimp only [C_ζ]; ring
  have hinv_ζsq : 1 / ζ ^ 2 ≤ C_ζ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 6) := by
    rw [← one_div_pow]
    have h := poly_pow (a := p_δ + 3) (by positivity) hinv_ζ 2
    rwa [show 2 * (p_δ + 3) = 2 * p_δ + 6 by omega] at h
  have hDref1_le : (dgAffineRefinementRefBond K' L q rG γ δ : ℝ) ≤
      C_Dref1 * ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
    have hraw := (href1_poly L rG (ζ ^ 2) hL hrG1 hrG_le (sq_pos_of_pos hζ0)
      (pow_le_one₀ hζ0.le hζ1) hinv_ζsq).2
    have hexp : ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + (1 : ℝ)) = ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hexp] at hraw
    exact hraw
  have hinv_xiR : 1 / dgAffineRefinementTrimRadius K' L q rG γ δ ≤
      C_xiR * ((L : ℝ) + 2) ^ (2 * p_r + p_δ + 5) := by
    have heq : 1 / dgAffineRefinementTrimRadius K' L q rG γ δ =
        (1 / ζ) * ((dgAffineRefinementRefBond K' L q rG γ δ : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
      dsimp only [dgAffineRefinementTrimRadius, ζ]
      rw [one_div_div, div_eq_mul_one_div, mul_comm _ (1 / _)]
    rw [heq]
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ 1 * ((L : ℝ) + 2) ^ 1 := by
      rw [one_mul, pow_one]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) L]⟩
    have hDRsq := poly_mul (a := 2 * p_r + 1) (b := 1) hCDref1_nn (Real.sqrt_nonneg _)
      hDref1_le hsq
    have hall := poly_mul (a := p_δ + 3) (b := 2 * p_r + 1 + 1) (by linarith only [hCζ1])
      (by positivity) hinv_ζ hDRsq
    refine hall.trans_eq ?_
    rw [show p_δ + 3 + (2 * p_r + 1 + 1) = 2 * p_r + p_δ + 5 by omega]
    dsimp only [C_xiR]; ring
  have hBout_le : (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) := by
    have hDs : ((D * s : ℕ) : ℝ) ≤ ((D : ℝ) * C_s) * ((L : ℝ) + 2) ^ (p_r + 1) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg D)).trans_eq (by ring)
    have hxiR0_nn : 0 ≤ 1 / dgAffineRefinementTrimRadius K' L q rG γ δ := by
      dsimp only [dgAffineRefinementTrimRadius]
      exact one_div_nonneg.mpr (div_nonneg hζ0.le (by positivity))
    have hxiR2 := poly_pow (a := 2 * p_r + p_δ + 5) hxiR0_nn hinv_xiR 2
    have hdiv : ((D * s : ℕ) : ℝ) / (dgAffineRefinementTrimRadius K' L q rG γ δ) ^ 2 ≤
        ((D : ℝ) * C_s * C_xiR ^ 2) * ((L : ℝ) + 2) ^ (5 * p_r + 2 * p_δ + 11) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := poly_mul (a := p_r + 1) (b := 2 * (2 * p_r + p_δ + 5)) (by positivity)
        (sq_nonneg _) hDs hxiR2
      rwa [show p_r + 1 + 2 * (2 * p_r + p_δ + 5) = 5 * p_r + 2 * p_δ + 11 by omega] at h
    have hceil := poly_ceil (by positivity) hdiv
    dsimp only [Bout, dgAffineRefinementOutputBond]
    rw [Nat.cast_mul]
    have hmul := poly_mul (a := p_r + 1) (b := 5 * p_r + 2 * p_δ + 11) (by positivity)
      (Nat.cast_nonneg _) hDs hceil
    have hmul' : ((D * s : ℕ) : ℝ) *
          ((⌈((D * s : ℕ) : ℝ) / (dgAffineRefinementTrimRadius K' L q rG γ δ) ^ 2⌉₊ : ℕ) : ℝ) ≤
        ((D : ℝ) * C_s * ((D : ℝ) * C_s * C_xiR ^ 2 + 1)) *
          ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) := by
      rwa [show p_r + 1 + (5 * p_r + 2 * p_δ + 11) = 6 * p_r + 2 * p_δ + 12 by omega] at hmul
    exact hmul'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact ⟨hs_le, hτ_le, hBout_le⟩

end DGParameterEnvelopes

end TNLean.MPS.AreaLaw.ALVV
