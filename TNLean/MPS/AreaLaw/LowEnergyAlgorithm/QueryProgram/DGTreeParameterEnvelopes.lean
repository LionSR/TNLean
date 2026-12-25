/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial parameter and Step 3 bond envelopes for `dgAlgorithmProgram`

This module bounds the per-node sample size `s`, the fourth-order soft-`Generate` MPO bond `Bop`,
the Step 3 iteration count `τ`, and the certified Step 3 output MPS bond `Bout` of the iterated
factor-`D` degenerate-ground-space algorithm (`t:alg1`) at `w = min 1 (γ / 4)`, `etaLD = 3 w`, and
`β = 1 / L²`:

- `one_le_add_two_pow`, `pow_add_two_mono`, `le_mul_add_two_pow_of_const`,
  `mul_le_mul_add_two_pow`, `pow_le_mul_add_two_pow`, `ceil_le_mul_add_two_pow`, and
  `dg_log_inv_beta_le`: shared `(L + 2)`-polynomial envelope combinators and failure-budget bound.
- `dg_sampling_size_le_poly`: polynomial envelope `s ≤ C_s * (L + 2)^{p_r + 1}`.
- `softLDGenerateMPOBond_dg_le_poly`: polynomial envelope `Bop ≤ C_B * (L + 2)^{P_B}` with
  explicit `P_B ≤ 2 × 10²⁹ * (1 + 4 / γ)² * log q * S⁴` (`S = fourthOrderLogScale q w (3 w)`).
- `dgTree_step3_bout_le_poly`: simultaneous polynomial bounds `s ≤ C_s * (L + 2)^{p_r + 1}`,
  `τ ≤ C_τ * (L + 2)^2`, and `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}` (with `(q, γ)`-
  independent degree).

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section PolynomialCombinators

/-- For every chain length `L` and exponent `k`, `1 ≤ (L + 2)^k`. -/
theorem one_le_add_two_pow (L k : ℕ) : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ k :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])

/-- Monotonicity of `(L + 2)^a` in the exponent `a`. -/
theorem pow_add_two_mono {L a b : ℕ} (hab : a ≤ b) :
    ((L : ℝ) + 2) ^ a ≤ ((L : ℝ) + 2) ^ b :=
  pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L]) hab

/-- Lifts a constant bound `x ≤ C` (`0 ≤ C`) to a polynomial bound `x ≤ C * (L + 2)^a`. -/
theorem le_mul_add_two_pow_of_const {L a : ℕ} {x C : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ C * ((L : ℝ) + 2) ^ a :=
  hx.trans (le_mul_of_one_le_right hC (one_le_add_two_pow L a))

/-- Multiplies two polynomial bounds in `L + 2`. -/
theorem mul_le_mul_add_two_pow {L a b : ℕ} {x y Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hy : 0 ≤ y)
    (hx : x ≤ Cx * ((L : ℝ) + 2) ^ a) (hyb : y ≤ Cy * ((L : ℝ) + 2) ^ b) :
    x * y ≤ (Cx * Cy) * ((L : ℝ) + 2) ^ (a + b) :=
  (mul_le_mul hx hyb hy (mul_nonneg hCx (by positivity))).trans_eq (by rw [pow_add]; ring)

/-- Raises a nonnegative polynomial bound in `L + 2` to the `k`-th power. -/
theorem pow_le_mul_add_two_pow {L a : ℕ} {x C : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ C * ((L : ℝ) + 2) ^ a) (k : ℕ) :
    x ^ k ≤ C ^ k * ((L : ℝ) + 2) ^ (k * a) := by
  calc x ^ k ≤ (C * ((L : ℝ) + 2) ^ a) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = C ^ k * ((L : ℝ) + 2) ^ (k * a) := by rw [mul_pow, ← pow_mul, mul_comm a k]

/-- Transfers a nonnegative polynomial bound in `L + 2` through `Nat.ceil`. -/
theorem ceil_le_mul_add_two_pow {L a : ℕ} {x C : ℝ} (hx : 0 ≤ x)
    (h : x ≤ C * ((L : ℝ) + 2) ^ a) :
    ((⌈x⌉₊ : ℕ) : ℝ) ≤ (C + 1) * ((L : ℝ) + 2) ^ a := by
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ a := one_le_add_two_pow L a
  linarith only [h1, h, h2]

/-- The logarithm of a number that is polynomial in `L + 2` is at most linear in `L + 2`. -/
private lemma log_le_mul_add_two {L k : ℕ} {x C : ℝ} (hx : 0 < x) (hC : 1 ≤ C)
    (h : x ≤ C * ((L : ℝ) + 2) ^ k) : Real.log x ≤ (Real.log C + k) * ((L : ℝ) + 2) := by
  have hL : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have h1 : 0 ≤ Real.log C * ((L : ℝ) + 1) := mul_nonneg (Real.log_nonneg hC) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL) k.cast_nonneg
  have h3 := Real.log_le_log hx h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h3
  linarith only [h1, h2, h3, k.cast_nonneg (α := ℝ)]

/-- Elementary failure-budget bound `log (1 / (1 / L²)) ≤ 2 (L + 2)` for `L ≥ 2`. -/
theorem dg_log_inv_beta_le {L : ℕ} (hL : 2 ≤ L) :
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
  have hD1 : (1 : ℝ) ≤ D := by
    exact_mod_cast one_le_two.trans (softLDTree_parameter_summary (L := 2) hq
      (lt_min zero_lt_one (by positivity)) (by positivity : 0 ≤ 3 * w)).2.2.1
  have hD0 := Real.log_nonneg hD1
  have hr0 := Real.log_nonneg hCr
  have hb0 := Real.log_nonneg (show 1 ≤ C_r + 11 by linarith only [hCr])
  let K : ℝ := 1 + (Real.log C_r + p_r) + Real.log D + (Real.log (C_r + 11) + (p_r + 3 : ℕ))
  refine ⟨4096 * C_r * K + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro L rG hL hrG1 hrG beta' s
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr1 : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
  have hrG' : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r := hrG.trans (by gcongr; norm_num)
  have hinv : 1 / beta' = (L : ℝ) ^ 2 * ((L : ℝ) + rG + 10) := by
    dsimp only [beta']; rw [one_div_div, div_div_eq_mul_div, div_one, mul_comm]
  have hsum : (L : ℝ) + rG + 10 ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_add_two_mono (L := L) (Nat.le_add_left 1 p_r))
      (by norm_num : (0 : ℝ) ≤ 11)
    have h2 := hrG'.trans (mul_le_mul_of_nonneg_left
      (pow_add_two_mono (Nat.le_add_right p_r 1)) (zero_le_one.trans hCr))
    linarith only [h1, h2, hL2]
  have hinv_le : 1 / beta' ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 3) := by
    calc 1 / beta' ≤ ((L : ℝ) + 2) ^ 2 * ((C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1)) := by
          rw [hinv]; gcongr; linarith only
      _ = _ := by ring
  have hinv1 : 1 ≤ 1 / beta' := by
    rw [hinv]; nlinarith only [hL2, hr1, sq_nonneg ((L : ℝ) - 1)]
  have h1 := log_le_mul_add_two (zero_lt_one.trans_le hr1) hCr hrG'
  have h2 := log_le_mul_add_two (zero_lt_one.trans_le hinv1) (by linarith only [hCr]) hinv_le
  have hbr : 1 + Real.log rG + Real.log D + Real.log (1 / beta') ≤ K * ((L : ℝ) + 2) ^ 1 := by
    rw [pow_one]
    linarith only [h1, h2, mul_nonneg hD0 (by positivity : (0 : ℝ) ≤ L + 1), hL2]
  have hbr0 : 0 ≤ 1 + Real.log rG + Real.log D + Real.log (1 / beta') := by
    linarith only [Real.log_nonneg hr1, hD0, Real.log_nonneg hinv1]
  refine ceil_le_mul_add_two_pow (by positivity)
    (mul_le_mul_add_two_pow (by positivity) hbr0 ?_ hbr)
  exact (mul_le_mul_of_nonneg_left hrG' (by norm_num)).trans_eq (mul_assoc _ _ _).symm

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
  have hg : min w 1 = w := min_eq_left hw1
  have heta0 : 0 ≤ etaLD := by positivity
  have hS20 : 20 ≤ S := by
    simpa only [hg] using (softLDTree_scalar_calibration hq hw heta0).2.2.2.1
  have hq2 : (1 / 2 : ℝ) ≤ Real.log q := by
    have h := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h, Real.log_two_gt_d9]
  have hX : 1 ≤ 1 + 4 / γ := le_add_of_nonneg_right (by positivity)
  have hinvw : 1 / w ≤ 1 + 4 / γ := by
    rcases min_choice (1 : ℝ) (γ / 4) with h | h <;> dsimp only [w] <;> rw [h]
    · simpa only [div_one] using hX
    · rw [one_div_div]; linarith only
  have hS1 : 1 ≤ S := le_trans (by norm_num) hS20
  have hell : (ell : ℝ) ≤ 37e12 * S ^ 2 * (1 + 4 / γ) := by
    calc (ell : ℝ) ≤ 1000000000000 * (etaLD + 3) ^ 2 * S ^ 2 / w + 1 := by
          dsimp only [ell, softLDTreeEll, S]
          rw [hg]
          exact (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 1000000000000 * (3 * 1 + 3) ^ 2 * S ^ 2 * (1 + 4 / γ) +
            1e12 * (S ^ 2 * (1 + 4 / γ)) := by
          rw [div_eq_mul_one_div]
          have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hS1) hX
          gcongr
          · exact mul_le_mul_of_nonneg_left hw1 zero_le_three
          · linarith only [h]
      _ = _ := by ring
  refine ⟨?_, Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q), Real.one_le_exp (by positivity),
    fun L ↦ ?_⟩
  · calc (P_B : ℝ) ≤ 110 * (ell : ℝ) ^ 2 * Real.log q + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 110 * (37e12 * S ^ 2 * (1 + 4 / γ)) ^ 2 * Real.log q +
            2 * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by
          have h1 := one_le_pow₀ (n := 2) hX
          have h2 := one_le_pow₀ (n := 4) hS1
          have h3 : 1 * (1 / 2) * 1 ≤ (1 + 4 / γ) ^ 2 * Real.log q * S ^ 4 := by gcongr
          gcongr
          linarith only [h3]
      _ = (110 * 37e12 ^ 2 + 2) * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by ring
      _ ≤ 2e29 * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by gcongr; norm_num
      _ = _ := by ring
  · have hsum : (softLDGenerateMPOBond L q w etaLD : ℝ) ≤ _ :=
      (softLDTree_parameter_summary (L := L) hq hw heta0).2.2.2.2.2.2.2
    rw [hg] at hsum
    have hlogL : 0 ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [L.cast_nonneg (α := ℝ)])
    refine hsum.trans ?_
    calc _
        = Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q +
            110 * (ell : ℝ) ^ 2 * Real.log q * Real.log ((L : ℝ) + 2)) := by
          congr 1; dsimp only [S, ell]; ring
      _ ≤ Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q + P_B * Real.log ((L : ℝ) + 2)) := by
          gcongr; exact Nat.le_ceil _
      _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]

/-- The product of a count `n` and the rounded-up quotient `n / ξ ^ 2` is polynomial in `L + 2`
whenever `n` and `1 / ξ` are. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
private theorem mul_ceil_div_sq_le_poly {L n p_r p_δ : ℕ} {C C_x ξ : ℝ} (hC : 0 ≤ C)
    (hξ : 0 ≤ 1 / ξ) (hn : (n : ℝ) ≤ C * ((L : ℝ) + 2) ^ (p_r + 1))
    (hinv : 1 / ξ ≤ C_x * ((L : ℝ) + 2) ^ (2 * p_r + p_δ + 5)) :
    ((n * ⌈(n : ℝ) / ξ ^ 2⌉₊ : ℕ) : ℝ) ≤
      (C * (C * C_x ^ 2 + 1)) * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) := by
  have hξ2 := pow_le_mul_add_two_pow (a := 2 * p_r + p_δ + 5) hξ hinv 2
  have hdiv : (n : ℝ) / ξ ^ 2 ≤
      (C * C_x ^ 2) * ((L : ℝ) + 2) ^ (5 * p_r + 2 * p_δ + 11) := by
    rw [div_eq_mul_one_div, ← one_div_pow,
      show 5 * p_r + 2 * p_δ + 11 = p_r + 1 + 2 * (2 * p_r + p_δ + 5) by omega]
    exact mul_le_mul_add_two_pow hC (sq_nonneg _) hn hξ2
  have hceil := ceil_le_mul_add_two_pow (by positivity) hdiv
  rw [Nat.cast_mul, show 6 * p_r + 2 * p_δ + 12 = p_r + 1 + (5 * p_r + 2 * p_δ + 11) by omega]
  exact mul_le_mul_add_two_pow hC (Nat.cast_nonneg _) hn hceil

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
        0 < δ → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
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
  obtain ⟨C_s, hCs1, hs⟩ := dg_sampling_size_le_poly (p_r := p_r) hq hγ hCr
  let C_d : ℝ := 2 + 4 * C_δ * max (1 / γ) 1
  have hCd1 : 1 ≤ C_d := by
    have : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
    dsimp only [C_d]; linarith only [this]
  have hlogd := Real.log_nonneg (show 1 ≤ 4 * C_d by linarith only [hCd1])
  let C_τ : ℝ := 2 * (γ + 1) / γ * (Real.log (4 * C_d) + (p_δ + 1 : ℕ)) + 1
  have hCτ1 : 1 ≤ C_τ := le_add_of_nonneg_left (by positivity)
  let C_ζ : ℝ := 256 * C_τ * C_d
  have hCζ1 : 1 ≤ C_ζ := by dsimp only [C_ζ]; nlinarith only [hCτ1, hCd1]
  obtain ⟨C_ref, hCref, href⟩ := dg_reference_bond_le_rpow (K := K') (C_ε := C_ζ ^ 2) (α := 1)
    (q := q) (p_r := p_r) (p_ε := 2 * (p_δ + 3)) hK' (by omega) hγ hCr (one_le_pow₀ hCζ1)
    zero_lt_one
  let C_x : ℝ := C_ζ * (C_r ^ 2 * C_ref * 1)
  refine ⟨C_s, C_τ, max 1 (D * C_s * (D * C_s * C_x ^ 2 + 1)), hCs1, hCτ1, le_max_left _ _, ?_⟩
  intro L rG δ hL hrG1 hrG hδ0 hδinv beta' s delta' τ Bout
  have hs_le : (s : ℝ) ≤ C_s * ((L : ℝ) + 2) ^ (p_r + 1) := hs L rG hL hrG1 hrG
  have hrG' : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r := hrG.trans (by gcongr; norm_num)
  have hd0 : 0 < delta' := by dsimp only [delta', dgStep3TargetCloseness]; positivity
  have hd2 : delta' ≤ 1 / 2 := min_le_left _ _
  have hinv_d : 1 / delta' ≤ C_d * ((L : ℝ) + 2) ^ (p_δ + 1) :=
    inv_dgStep3TargetCloseness_le_poly hγ hCδ hδ0 hδinv
  have hτ_le : (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) ^ 2 := by
    have hlog := log_le_mul_add_two (x := 4 / delta') (C := 4 * C_d) (k := p_δ + 1) (by positivity)
      (by linarith only [hCd1]) (by
        rw [div_eq_mul_one_div, mul_assoc]
        exact mul_le_mul_of_nonneg_left hinv_d (by norm_num))
    have hlog0 : 0 ≤ Real.log (4 / delta') :=
      Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd2]))
    have hA : affineFilterScale L γ / (2 * (γ / 2 - 0)) ≤
        2 * (γ + 1) / γ * ((L : ℝ) + 2) ^ 1 := by
      rw [show 2 * (γ / 2 - 0) = γ by ring, pow_one, div_mul_eq_mul_div]
      dsimp only [affineFilterScale]
      exact div_le_div_of_nonneg_right (by nlinarith only [hγ, L.cast_nonneg (α := ℝ)]) hγ.le
    have hA0 : 0 ≤ affineFilterScale L γ / (2 * (γ / 2 - 0)) := by
      rw [show 2 * (γ / 2 - 0) = γ by ring]; dsimp only [affineFilterScale]; positivity
    dsimp only [τ, ldAffineRefinementSteps]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_mul_add_two_pow_of_const (zero_le_one.trans hCτ1) hCτ1)
      (ceil_le_mul_add_two_pow (mul_nonneg hA0 hlog0)
        (mul_le_mul_add_two_pow (b := 1) (by positivity) hlog0 hA (by rwa [pow_one])))
  let ζ := ldAffinePerStepBudget L γ 0 (γ / 2) delta'
  have hinv_ζ_eq : 1 / ζ = 256 * τ * (1 / delta') := by
    simp [ζ, τ, ldAffinePerStepBudget, ldAffineAmplificationBound, div_eq_mul_inv]
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast le_max_left 1 _
  have hinv_ζ1 : 1 ≤ 1 / ζ := by
    have := (one_le_div hd0).2 (hd2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    rw [hinv_ζ_eq]; nlinarith only [hτ1, this]
  have hζ0 : 0 < ζ := one_div_pos.mp (zero_lt_one.trans_le hinv_ζ1)
  have hinv_ζ : 1 / ζ ≤ C_ζ * ((L : ℝ) + 2) ^ (p_δ + 3) := by
    rw [hinv_ζ_eq, show p_δ + 3 = 2 + (p_δ + 1) by omega]
    exact mul_le_mul_add_two_pow (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_left hτ_le (by norm_num)).trans_eq (mul_assoc _ _ _).symm) hinv_d
  have href_le : (dgAffineRefinementRefBond K' L q rG γ δ : ℝ) ≤
      C_r ^ 2 * C_ref * ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
    refine (href L rG (ζ ^ 2) hL hrG1 hrG' (by positivity)
      (pow_le_one₀ hζ0.le ((one_le_div hζ0).mp hinv_ζ1)) ?_).2.trans_eq ?_
    · rw [← one_div_pow]; exact pow_le_mul_add_two_pow (by positivity) hinv_ζ 2
    · rw [← Real.rpow_natCast _ (2 * p_r + 1)]; push_cast; rfl
  have hsqrt : Real.sqrt ((L : ℝ) + 1) ≤ 1 * ((L : ℝ) + 2) ^ 1 := by
    rw [one_mul, pow_one]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [L.cast_nonneg (α := ℝ)]⟩
  have hinv_xi : 1 / dgAffineRefinementTrimRadius K' L q rG γ δ ≤
      C_x * ((L : ℝ) + 2) ^ (2 * p_r + p_δ + 5) := by
    rw [show 2 * p_r + p_δ + 5 = p_δ + 3 + (2 * p_r + 1 + 1) by omega,
      dgAffineRefinementTrimRadius, one_div_div, ← one_div_mul_eq_div]
    exact mul_le_mul_add_two_pow (by positivity) (by positivity) hinv_ζ
      (mul_le_mul_add_two_pow (by positivity) (Real.sqrt_nonneg _) href_le hsqrt)
  have hDs : ((D * s : ℕ) : ℝ) ≤ D * C_s * ((L : ℝ) + 2) ^ (p_r + 1) := by
    rw [Nat.cast_mul, mul_assoc]; gcongr
  refine ⟨hs_le, hτ_le, (mul_ceil_div_sq_le_poly (by positivity) ?_ hDs hinv_xi).trans ?_⟩
  · exact one_div_nonneg.mpr (div_nonneg hζ0.le (by positivity))
  · gcongr; exact le_max_right _ _

end DGParameterEnvelopes

end TNLean.MPS.AreaLaw.ALVV
