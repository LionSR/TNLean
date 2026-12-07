/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeParameterEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDFilterTrimRefinement

/-!
# Quasipolynomial Step 3 parameter envelopes for the ALVV low-density algorithm

This module bounds the exact 2-local affine Step 3 refinement parameters of
`LDFilterTrimRefinement` under polynomial low density `rG ≤ C_r (L + 1)^{p_r}`, polynomial inverse
precision `1 / δ ≤ C_δ (L + 1)^{p_δ}`, and Step 3 energy margins `μ / (8 LL) ≤ c₁ - c₀` and
`μ / 2 ≤ etaLD - c₁` (`LL = log(L + 2)`):

- `ldOutputAccuracy_inv_le_exp`: `1 / delta' ≤ exp(cDelta * LL)` (polynomial in `L`).
- `ldAffineRefinementSteps_and_amp_le_exp`: `τ ≤ exp(cTau * LL)` (polynomial in `L`) and
  `ldAffineAmplificationBound ≤ exp(cAmp * LL²)` (quasipolynomial `2^{O(log² L / μ)}`).
- `ldTree_step3_parameters_le_quasipoly`: combines the above with
  `uniformLDBasisLogBound_le_quasipoly` to bound both `τ` and the Step 3 output MPS bond `Bout`
  by `exp(C * LL³ * (log(LL + 2))⁵)`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` Step 3 (lines 1634–1640) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section Step3Helpers

private lemma one_le_log_add_two_s3 {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((L : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)

private lemma one_le_log_log_add_two_s3 {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log (Real.log ((L : ℝ) + 2) + 2) := by
  have hLL := one_le_log_add_two_s3 hL
  have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log ((L : ℝ) + 2) + 2) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith only [he3, hLL])

private lemma add_le_exp_s3 {a b c1 c2 Q : ℝ} (hQ : 1 ≤ Q)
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

private lemma mul_le_exp_s3 {a b c1 c2 Q : ℝ} (hb0 : 0 ≤ b)
    (ha : a ≤ Real.exp (c1 * Q)) (hb : b ≤ Real.exp (c2 * Q)) :
    a * b ≤ Real.exp ((c1 + c2) * Q) := by
  calc a * b ≤ Real.exp (c1 * Q) * Real.exp (c2 * Q) :=
        mul_le_mul ha hb hb0 (Real.exp_pos _).le
    _ = Real.exp ((c1 + c2) * Q) := by rw [← Real.exp_add]; congr 1; ring

private lemma pow_le_exp_s3 {a c Q : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (c * Q)) (k : ℕ) :
    a ^ k ≤ Real.exp (((k : ℝ) * c) * Q) := by
  calc a ^ k ≤ (Real.exp (c * Q)) ^ k := pow_le_pow_left₀ ha0 ha k
    _ = Real.exp (((k : ℝ) * c) * Q) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma ceil_le_exp_s3 {x c Q : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hQ : 1 ≤ Q)
    (h : x ≤ Real.exp (c * Q)) :
    ((Nat.ceil x : ℕ) : ℝ) ≤ Real.exp ((1 + c) * Q) := by
  have h1 : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ Real.exp (0 * Q) := by simp
  have h3 := add_le_exp_s3 hQ h h2
  rw [max_eq_left hc] at h3
  exact h1.trans h3

end Step3Helpers

section Step3Bounds

/-- **Polynomial inverse-accuracy envelope for `ldOutputAccuracy`.** Under
`1 / δ ≤ C_δ * (L + 1)^{p_δ}` and `0 ≤ c₀ ≤ etaLD`, both `1 / delta'` and `4 / delta'` grow at
most polynomially in `L + 2`. -/
theorem ldOutputAccuracy_inv_le_exp {L p_δ : ℕ} {etaLD c₀ δ C_δ : ℝ}
    (hL : 2 ≤ L) (hLD : 0 < etaLD) (hc₀ : 0 ≤ c₀) (hc₀_le : c₀ ≤ etaLD)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hCδ : 1 ≤ C_δ)
    (hδ_hi : 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ) :
    let LL := Real.log ((L : ℝ) + 2)
    let cDelta : ℝ := 4 + Real.log (etaLD + 2) + 2 * Real.log C_δ + 2 * (p_δ : ℝ)
    let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
    1 / delta' ≤ Real.exp (cDelta * LL) ∧ Real.log (4 / delta') ≤ (2 + cDelta) * LL := by
  intro LL cDelta delta'
  have hLL1 : 1 ≤ LL := one_le_log_add_two_s3 hL
  have hlogLD2_nn : 0 ≤ Real.log (etaLD + 2) := Real.log_nonneg (by linarith only [hLD])
  have hcCδ_nn : 0 ≤ Real.log C_δ := Real.log_nonneg hCδ
  have h1δ : 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p_δ :=
    hδ_hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_δ)
      (by linarith only [hCδ]))
  have hinvδ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1.le
  have hden_le : 3 * ((1 + (3 * c₀ / δ + 1)) * (L : ℝ) + c₀ + δ + 1) / δ ≤
      15 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1) := by
    have hnum : (1 + (3 * c₀ / δ + 1)) * (L : ℝ) + c₀ + δ + 1 ≤
        5 * (etaLD + 2) * ((L : ℝ) + 2) * (1 / δ) := by
      have hL2 : (L : ℝ) ≤ (L : ℝ) + 2 := by linarith
      have hL2_1 : (1 : ℝ) ≤ (L : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
      have h1 : 3 * c₀ / δ * (L : ℝ) ≤ 3 * (etaLD + 2) * ((L : ℝ) + 2) * (1 / δ) := by
        rw [show 3 * c₀ / δ * (L : ℝ) = (3 * c₀ * (L : ℝ)) * (1 / δ) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h3c : 3 * c₀ ≤ 3 * (etaLD + 2) := by linarith only [hc₀_le]
        exact mul_le_mul h3c hL2 (Nat.cast_nonneg L) (by positivity)
      have h2 : 2 * (L : ℝ) + c₀ + δ + 1 ≤ 2 * (etaLD + 2) * ((L : ℝ) + 2) * (1 / δ) := by
        have hA : 2 * (L : ℝ) + c₀ + δ + 1 ≤ 2 * (etaLD + 2) * ((L : ℝ) + 2) := by
          nlinarith only [hc₀_le, hδ1, hL2, hL2_1, hLD]
        exact hA.trans (le_mul_of_one_le_right (by positivity) hinvδ_ge1)
      linarith only [h1, h2]
    calc 3 * ((1 + (3 * c₀ / δ + 1)) * (L : ℝ) + c₀ + δ + 1) / δ
        = 3 * ((1 + (3 * c₀ / δ + 1)) * (L : ℝ) + c₀ + δ + 1) * (1 / δ) := by ring
      _ ≤ 3 * (5 * (etaLD + 2) * ((L : ℝ) + 2) * (1 / δ)) * (1 / δ) := by gcongr
      _ = 15 * (etaLD + 2) * ((L : ℝ) + 2) * (1 / δ) ^ 2 := by ring
      _ ≤ 15 * (etaLD + 2) * ((L : ℝ) + 2) * (C_δ * ((L : ℝ) + 2) ^ p_δ) ^ 2 := by gcongr
      _ = 15 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1) := by
          rw [mul_pow, ← pow_mul, pow_succ]; ring
  have h15_exp : 15 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1) ≤
      Real.exp (cDelta * LL) := by
    have h15 : (15 : ℝ) ≤ Real.exp 3 := by
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (15 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hprod_eq : Real.exp 3 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1) =
        Real.exp (3 + Real.log (etaLD + 2) + 2 * Real.log C_δ + ((2 * p_δ + 1 : ℕ) : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith only [hLD]),
        show Real.exp (2 * Real.log C_δ) = C_δ ^ 2 by
          rw [show (2 : ℝ) * Real.log C_δ = ((2 : ℕ) : ℝ) * Real.log C_δ by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith only [hCδ])],
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc 15 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1)
        ≤ Real.exp 3 * (etaLD + 2) * C_δ ^ 2 * ((L : ℝ) + 2) ^ (2 * p_δ + 1) := by gcongr
      _ = Real.exp (3 + Real.log (etaLD + 2) + 2 * Real.log C_δ +
            ((2 * p_δ + 1 : ℕ) : ℝ) * LL) := hprod_eq
      _ ≤ Real.exp (cDelta * LL) := by
          apply Real.exp_le_exp.mpr
          have hbase : 0 ≤ 3 + Real.log (etaLD + 2) + 2 * Real.log C_δ := by
            linarith only [hlogLD2_nn, hcCδ_nn]
          have hmul := mul_le_mul_of_nonneg_left hLL1 hbase
          dsimp only [cDelta]; push_cast; linarith only [hmul]
  have hinvDelta_exp : 1 / delta' ≤ Real.exp (cDelta * LL) := by
    dsimp only [delta', ldOutputAccuracy]
    rcases min_cases (1 / 2 : ℝ) (δ / (3 * ((1 + (3 * c₀ / δ + 1)) * (L : ℝ) + c₀ + δ + 1)))
      with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hc1 : 1 ≤ cDelta := by
        dsimp only [cDelta]; linarith only [hlogLD2_nn, hcCδ_nn, Nat.cast_nonneg (α := ℝ) p_δ]
      exact h2.trans (Real.exp_le_exp.mpr (by nlinarith only [hc1, hLL1]))
    · rw [hm, one_div_div]; exact hden_le.trans h15_exp
  have hlog4d_le : Real.log (4 / delta') ≤ (2 + cDelta) * LL := by
    obtain ⟨_, hd0, _, _⟩ := Matrix.low_density_output_accuracy hc₀ (Nat.cast_nonneg L) hδ
    change 0 < delta' at hd0
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (4 : ℝ) ≤ (2.718 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h4d : 4 / delta' ≤ Real.exp ((2 + cDelta) * LL) := by
      rw [div_eq_mul_one_div]
      calc 4 * (1 / delta') ≤ Real.exp 2 * Real.exp (cDelta * LL) :=
            mul_le_mul h4 hinvDelta_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 + cDelta * LL) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((2 + cDelta) * LL) := Real.exp_le_exp.mpr (by nlinarith only [hLL1])
    exact (Real.log_le_iff_le_exp (by positivity)).mpr h4d
  exact ⟨hinvDelta_exp, hlog4d_le⟩

/-- **Polynomial step count `τ` and quasipolynomial amplification envelope for Step 3.** Whenever
`μ / (8 LL) ≤ c₁ - c₀` and `Real.log (4 / delta') ≤ (2 + cDelta) * LL`, the affine step count
grows polynomially (`τ ≤ exp(cTau * LL)`) and the Step 3 trim-leakage amplification satisfies
`ldAffineAmplificationBound ≤ exp(cAmp * LL²)`. -/
theorem ldAffineRefinementSteps_and_amp_le_exp {L : ℕ} {etaLD μ c₀ c₁ delta' cDelta : ℝ}
    (hL : 2 ≤ L) (hLD : 0 < etaLD) (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < etaLD)
    (hsep : μ / (8 * Real.log ((L : ℝ) + 2)) ≤ c₁ - c₀)
    (hd0 : 0 < delta') (hd1 : delta' ≤ 1) (hcDelta : 0 ≤ cDelta)
    (hlog4d : Real.log (4 / delta') ≤ (2 + cDelta) * Real.log ((L : ℝ) + 2)) :
    let LL := Real.log ((L : ℝ) + 2)
    let M8 : ℝ := max 1 (8 / μ)
    let cTau : ℝ := 5 + Real.log (etaLD + 2) + Real.log M8 + Real.log (2 + cDelta)
    let cAmp : ℝ := etaLD + (etaLD * 8 / μ) * (2 + cDelta)
    (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) ≤ Real.exp (cTau * LL) ∧
      ldAffineAmplificationBound L etaLD c₀ c₁ delta' ≤ Real.exp (cAmp * LL ^ 2) := by
  intro LL M8 cTau cAmp
  have hLL1 : 1 ≤ LL := one_le_log_add_two_s3 hL
  have hM8_ge1 : 1 ≤ M8 := le_max_left _ _
  have hlogLD2_nn : 0 ≤ Real.log (etaLD + 2) := Real.log_nonneg (by linarith only [hLD])
  have hlog4nn : 0 ≤ Real.log (4 / delta') :=
    Real.log_nonneg ((one_le_div hd0).mpr (by linarith only [hd1]))
  have hApos : 0 < affineFilterScale L etaLD := by
    dsimp only [affineFilterScale]; linarith only [hLD, Nat.cast_nonneg (α := ℝ) L]
  have harg_nn : 0 ≤ affineFilterScale L etaLD / (2 * (c₁ - c₀)) * Real.log (4 / delta') := by
    have : 0 < c₁ - c₀ := sub_pos.mpr hc₀₁; positivity
  have htau_exp : (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) ≤ Real.exp (cTau * LL) := by
    have hA_le : affineFilterScale L etaLD ≤ 2 * (etaLD + 2) * ((L : ℝ) + 2) := by
      dsimp only [affineFilterScale]; nlinarith only [hLD, Nat.cast_nonneg (α := ℝ) L]
    have hsep_inv : 1 / (c₁ - c₀) ≤ M8 * LL := by
      have h1 : 1 / (c₁ - c₀) ≤ (8 / μ) * LL := by
        have := one_div_le_one_div_of_le (by positivity) hsep
        rw [one_div_div] at this
        linarith only [this, show 8 * LL / μ = (8 / μ) * LL by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hLL1]))
    have harg_le : affineFilterScale L etaLD / (2 * (c₁ - c₀)) * Real.log (4 / delta') ≤
        (etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3 := by
      have hLL_le_L2 : LL ≤ (L : ℝ) + 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (L : ℝ) + 2 by positivity)
        linarith only [this]
      have hLL2_le : LL ^ 2 ≤ ((L : ℝ) + 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hLL1]) hLL_le_L2 2
      have hdiv_le : affineFilterScale L etaLD / (2 * (c₁ - c₀)) ≤
          (etaLD + 2) * M8 * ((L : ℝ) + 2) * LL := by
        rw [show affineFilterScale L etaLD / (2 * (c₁ - c₀)) =
            (affineFilterScale L etaLD / 2) * (1 / (c₁ - c₀)) by
            field_simp [(sub_pos.mpr hc₀₁).ne']]
        have h2 := mul_le_mul (by linarith only [hA_le] : affineFilterScale L etaLD / 2 ≤
          (etaLD + 2) * ((L : ℝ) + 2)) hsep_inv (by positivity) (by positivity)
        linarith only [h2, show (etaLD + 2) * ((L : ℝ) + 2) * (M8 * LL) =
            (etaLD + 2) * M8 * ((L : ℝ) + 2) * LL by ring]
      calc affineFilterScale L etaLD / (2 * (c₁ - c₀)) * Real.log (4 / delta')
          ≤ ((etaLD + 2) * M8 * ((L : ℝ) + 2) * LL) * ((2 + cDelta) * LL) :=
            mul_le_mul hdiv_le hlog4d hlog4nn (by positivity)
        _ = (etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) * LL ^ 2 := by ring
        _ ≤ (etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ 2 := by gcongr
        _ = (etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3 := by ring
    have htau_le : (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) ≤
        2 * ((etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3) := by
      have h1 : (1 : ℝ) ≤ (etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3 := by
        have ha : (1 : ℝ) ≤ etaLD + 2 := by linarith only [hLD]
        have hb : (1 : ℝ) ≤ 2 + cDelta := by linarith only [hcDelta]
        have hc : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
        have h12 : (1 : ℝ) ≤ (etaLD + 2) * M8 := by nlinarith only [ha, hM8_ge1]
        have h123 : (1 : ℝ) ≤ (etaLD + 2) * M8 * (2 + cDelta) := by nlinarith only [h12, hb]
        nlinarith only [h123, hc]
      have hceil : ((⌈affineFilterScale L etaLD / (2 * (c₁ - c₀)) *
          Real.log (4 / delta')⌉₊ : ℕ) : ℝ) ≤
          affineFilterScale L etaLD / (2 * (c₁ - c₀)) * Real.log (4 / delta') + 1 :=
        (Nat.ceil_lt_add_one harg_nn).le
      dsimp only [ldAffineRefinementSteps]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [h1]) (by linarith only [hceil, harg_le, h1])
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hprod_eq : Real.exp 1 * ((etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3) =
        Real.exp (1 + Real.log (etaLD + 2) + Real.log M8 + Real.log (2 + cDelta) + 3 * LL) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (by linarith only [hLD]), Real.exp_log (by linarith only [hM8_ge1]),
        Real.exp_log (by linarith only [hcDelta]),
        show Real.exp (3 * LL) = ((L : ℝ) + 2) ^ 3 by
          rw [show (3 : ℝ) * LL = ((3 : ℕ) : ℝ) * LL by norm_num, Real.exp_nat_mul,
            Real.exp_log (by positivity)]]
      ring
    calc (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ)
        ≤ 2 * ((etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3) := htau_le
      _ ≤ Real.exp 1 * ((etaLD + 2) * M8 * (2 + cDelta) * ((L : ℝ) + 2) ^ 3) := by gcongr
      _ = Real.exp (1 + Real.log (etaLD + 2) + Real.log M8 +
            Real.log (2 + cDelta) + 3 * LL) := hprod_eq
      _ ≤ Real.exp (cTau * LL) := by
          apply Real.exp_le_exp.mpr
          have h1 : 0 ≤ Real.log M8 := Real.log_nonneg hM8_ge1
          have h2 : 0 ≤ Real.log (2 + cDelta) := Real.log_nonneg (by linarith only [hcDelta])
          have hbase : 0 ≤ 2 + Real.log (etaLD + 2) + Real.log M8 + Real.log (2 + cDelta) := by
            linarith only [hlogLD2_nn, h1, h2]
          have hmul := mul_le_mul_of_nonneg_left hLL1 hbase
          dsimp only [cTau]; linarith only [hmul]
  have hAmp_exp : ldAffineAmplificationBound L etaLD c₀ c₁ delta' ≤ Real.exp (cAmp * LL ^ 2) := by
    have hA2 : 2 ≤ affineFilterScale L etaLD := by
      dsimp only [affineFilterScale]; linarith only [hLD, Nat.cast_nonneg (α := ℝ) L]
    have htau_ub : (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) ≤
        affineFilterScale L etaLD / (2 * (c₁ - c₀)) * Real.log (4 / delta') + 1 := by
      dsimp only [ldAffineRefinementSteps]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [harg_nn]) (Nat.ceil_lt_add_one harg_nn).le
    apply Real.exp_le_exp.mpr
    have h1 : 2 * c₀ * (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) /
        affineFilterScale L etaLD ≤
        2 * c₀ * (affineFilterScale L etaLD / (2 * (c₁ - c₀)) *
          Real.log (4 / delta') + 1) / affineFilterScale L etaLD := by gcongr
    have h2 : 2 * c₀ * (affineFilterScale L etaLD / (2 * (c₁ - c₀)) *
          Real.log (4 / delta') + 1) / affineFilterScale L etaLD =
        c₀ / (c₁ - c₀) * Real.log (4 / delta') + 2 * c₀ / affineFilterScale L etaLD := by
      field_simp [hApos.ne', (sub_pos.mpr hc₀₁).ne']
    have hc0_le : c₀ ≤ etaLD := by linarith only [hc₀₁, hc₁]
    have h3 : 2 * c₀ / affineFilterScale L etaLD ≤ etaLD := by
      rw [div_le_iff₀ hApos]; nlinarith only [hc₀, hc0_le, hA2]
    have h4 : c₀ / (c₁ - c₀) ≤ (etaLD * 8 / μ) * LL := by
      calc c₀ / (c₁ - c₀) ≤ etaLD / (c₁ - c₀) :=
            div_le_div_of_nonneg_right hc0_le (sub_pos.mpr hc₀₁).le
        _ ≤ etaLD / (μ / (8 * LL)) := div_le_div_of_nonneg_left hLD.le (by positivity) hsep
        _ = (etaLD * 8 / μ) * LL := by field_simp [hμ.ne']
    have h5 : c₀ / (c₁ - c₀) * Real.log (4 / delta') ≤
        (etaLD * 8 / μ) * (2 + cDelta) * LL ^ 2 := by
      calc c₀ / (c₁ - c₀) * Real.log (4 / delta')
          ≤ ((etaLD * 8 / μ) * LL) * ((2 + cDelta) * LL) :=
            mul_le_mul h4 hlog4d hlog4nn (by positivity)
        _ = (etaLD * 8 / μ) * (2 + cDelta) * LL ^ 2 := by ring
    have hLL2_1 : 1 ≤ LL ^ 2 := one_le_pow₀ hLL1
    dsimp only [cAmp]; nlinarith only [h1, h2, h3, h5, hLL2_1, hLD]
  exact ⟨htau_exp, hAmp_exp⟩

/-- **Uniform quasipolynomial envelope for the Step 3 affine iteration count `τ` and certified
output MPS bond `Bout`.** Given any quasipolynomial envelope `(count : ℝ) ≤ exp(cCnt * Q)` on the
root subspace dimension, both `τ` and `Bout` are bounded by `exp(C * LL³ * (log(LL + 2))⁵)` with
`C > 0` independent of `(L, rG, count, c₀, c₁, δ)`. -/
theorem ldTree_step3_parameters_le_quasipoly {K' etaLD μ C_r C_δ cCnt : ℝ} {q p_r p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hμ : 0 < μ) (hμLD : μ ≤ etaLD)
    (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) (hcCnt : 0 ≤ cCnt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L rG count : ℕ) (c₀ c₁ δ : ℝ), 2 ≤ L → 1 ≤ rG →
        (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        (count : ℝ) ≤ Real.exp (cCnt *
          ((Real.log ((L : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((L : ℝ) + 2) + 2)) ^ 5)) →
        0 ≤ c₀ → c₀ < c₁ → c₁ < etaLD →
        μ / (8 * Real.log ((L : ℝ) + 2)) ≤ c₁ - c₀ → μ / 2 ≤ etaLD - c₁ →
        0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let LL := Real.log ((L : ℝ) + 2)
        let Q := LL ^ 3 * (Real.log (LL + 2)) ^ 5
        let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
        let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
        let Bout := ldAffineRefinementOutputBond K' L q count rG etaLD c₀ c₁ delta'
        (τ : ℝ) ≤ Real.exp (C * Q) ∧ (Bout : ℝ) ≤ Real.exp (C * Q) := by
  have hLD : 0 < etaLD := lt_of_lt_of_le hμ hμLD
  let cR : ℝ := Real.log C_r + (p_r : ℝ)
  let cDelta : ℝ := 4 + Real.log (etaLD + 2) + 2 * Real.log C_δ + 2 * (p_δ : ℝ)
  let M8 : ℝ := max 1 (8 / μ)
  let cTau : ℝ := 5 + Real.log (etaLD + 2) + Real.log M8 + Real.log (2 + cDelta)
  let cAmp : ℝ := etaLD + (etaLD * 8 / μ) * (2 + cDelta)
  let cZeta : ℝ := 6 + cTau + cAmp + cDelta
  have hcCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
  have hcCδ_nn : 0 ≤ Real.log C_δ := Real.log_nonneg hCδ
  have hlogLD2_nn : 0 ≤ Real.log (etaLD + 2) := Real.log_nonneg (by linarith only [hLD])
  have hcR_nn : 0 ≤ cR := by positivity
  have hcDelta_nn : 0 ≤ cDelta := by
    dsimp only [cDelta]; linarith only [hlogLD2_nn, hcCδ_nn, Nat.cast_nonneg (α := ℝ) p_δ]
  have hcTau_nn : 0 ≤ cTau := by
    have h1 : 0 ≤ Real.log M8 := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log (2 + cDelta) := Real.log_nonneg (by linarith only [hcDelta_nn])
    dsimp only [cTau]; linarith only [hlogLD2_nn, h1, h2]
  have hcAmp_nn : 0 ≤ cAmp := by positivity
  have hcZeta_nn : 0 ≤ cZeta := by positivity
  obtain ⟨C_E1, hCE1, hE1_bound⟩ := uniformLDBasisLogBound_le_quasipoly (p_r := p_r) hK' hLD hq hCr
    (A_v := max 1 (2 / μ)) (A_e := max 1 (2 * cZeta)) (le_max_left _ _) (le_max_left _ _)
  let cDref1 : ℝ := 2 * cR + C_E1
  let cXiR : ℝ := cZeta + cDref1 + 1
  let cBout : ℝ := 1 + 2 * cCnt + 2 * cXiR
  have hcDref1_nn : 0 ≤ cDref1 := by positivity
  have hcXiR_nn : 0 ≤ cXiR := by positivity
  refine ⟨cBout, by dsimp only [cBout]; linarith only [hcCnt, hcXiR_nn], ?_⟩
  intro L rG count c₀ c₁ δ hL _hrG1 hrG hcount_exp hc₀ hc₀₁ hc₁ hsep htop hδ hδ1 hδ_hi
    LL Q delta' τ Bout
  have hLL1 : 1 ≤ LL := one_le_log_add_two_s3 hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_log_add_two_s3 hL
  have hLL_le_LL2 : LL ≤ LL ^ 2 := by nlinarith only [hLL1]
  have hLL2_le_LL3 : LL ^ 2 ≤ LL ^ 3 := by nlinarith only [hLL1, hLL_le_LL2]
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ LL ^ 3 := one_le_pow₀ hLL1
    have h2 : 1 ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    dsimp only [Q]; nlinarith only [h1, h2]
  have hLL_le_Q : LL ≤ Q := by
    have h1 : LL ≤ LL ^ 3 := hLL_le_LL2.trans hLL2_le_LL3
    have h2 : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    nlinarith only [h1, h2, hLL1]
  have hLL2_le_Q : LL ^ 2 ≤ Q := by
    have h2 : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    nlinarith only [hLL2_le_LL3, h2, hLL1]
  have hLL2LLL4_le_Q : LL ^ 2 * (Real.log (LL + 2)) ^ 4 ≤ Q := by
    have h45 : (Real.log (LL + 2)) ^ 4 ≤ (Real.log (LL + 2)) ^ 5 := by
      have : 1 ≤ (Real.log (LL + 2)) ^ 4 := one_le_pow₀ hLLL1
      nlinarith only [hLLL1, this]
    exact mul_le_mul hLL2_le_LL3 h45 (by positivity) (by positivity)
  have hL2_exp : (L : ℝ) + 2 ≤ Real.exp (1 * Q) := by
    rw [one_mul]
    calc (L : ℝ) + 2 = Real.exp LL := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp Q := Real.exp_le_exp.mpr hLL_le_Q
  have hrG_exp : (rG : ℝ) ≤ Real.exp (cR * Q) := by
    have h1 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
      hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
        (by linarith only [hCr]))
    have h2 : C_r * ((L : ℝ) + 2) ^ p_r = Real.exp (Real.log C_r + (p_r : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_log (by linarith only [hCr]), Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by
      dsimp only [cR]; nlinarith only [hcCr_nn, hLL_le_Q, hQ1, Nat.cast_nonneg (α := ℝ) p_r]))
  obtain ⟨_, hd0, hd1, _⟩ := Matrix.low_density_output_accuracy hc₀ (Nat.cast_nonneg L) hδ
  change 0 < delta' at hd0
  change delta' < 1 at hd1
  obtain ⟨hinvDelta_exp, hlog4d_le⟩ :=
    ldOutputAccuracy_inv_le_exp hL hLD hc₀ (by linarith only [hc₀₁, hc₁]) hδ hδ1 hCδ hδ_hi
  obtain ⟨htau_exp, hAmp_exp⟩ :=
    ldAffineRefinementSteps_and_amp_le_exp hL hLD hμ hc₀ hc₀₁ hc₁ hsep hd0 hd1.le hcDelta_nn
      hlog4d_le
  set ζ := ldAffinePerStepBudget L etaLD c₀ c₁ delta'
  have hinvZeta_exp : 1 / ζ ≤ Real.exp (cZeta * LL ^ 2) := by
    have h256 : (256 : ℝ) ≤ Real.exp 6 := by
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (256 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show 1 / ζ = 256 * (τ : ℝ) * ldAffineAmplificationBound L etaLD c₀ c₁ delta' *
      (1 / delta') by
      dsimp only [ζ, ldAffinePerStepBudget]
      rw [one_div_div]; ring]
    have h1 := mul_le_mul h256 htau_exp (Nat.cast_nonneg τ) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 hAmp_exp (Real.exp_pos _).le (by positivity)
    have h3 := mul_le_mul h2 hinvDelta_exp (by positivity) (by positivity)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h3
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    have h6_le : 6 ≤ 6 * LL ^ 2 := by nlinarith only [one_le_pow₀ hLL1 (n := 2)]
    have hTau_le : cTau * LL ≤ cTau * LL ^ 2 := mul_le_mul_of_nonneg_left hLL_le_LL2 hcTau_nn
    have hDelta_le : cDelta * LL ≤ cDelta * LL ^ 2 :=
      mul_le_mul_of_nonneg_left hLL_le_LL2 hcDelta_nn
    dsimp only [cZeta]; linarith only [h6_le, hTau_le, hDelta_le]
  have hζ0 : 0 < ζ := by
    have hτpos : (0 : ℝ) < τ := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    dsimp only [ζ, ldAffinePerStepBudget, ldAffineAmplificationBound]; positivity
  have hζ1 : ζ ≤ 1 := by
    have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast le_max_left 1 _
    have hApos : 0 < affineFilterScale L etaLD := by
      dsimp only [affineFilterScale]; linarith only [hLD, Nat.cast_nonneg (α := ℝ) L]
    have hAmp1 : 1 ≤ ldAffineAmplificationBound L etaLD c₀ c₁ delta' :=
      Real.one_le_exp (by positivity)
    dsimp only [ζ, ldAffinePerStepBudget]
    rw [div_le_one (by positivity)]; nlinarith only [hd1, hτ1, hAmp1]
  have hE1_le : uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2) ≤ C_E1 * Q := by
    have hv1 : 1 / (etaLD - c₁) ≤ max 1 (2 / μ) * LL := by
      have h1 : 1 / (etaLD - c₁) ≤ 2 / μ := by
        have := one_div_le_one_div_of_le (by positivity) htop
        rwa [one_div_div] at this
      have h2 : 2 / μ ≤ max 1 (2 / μ) := le_max_right _ _
      nlinarith only [h1, h2, hLL1, show (0 : ℝ) ≤ max 1 (2 / μ) by positivity]
    have he1 : Real.log (1 / ζ ^ 2) ≤ max 1 (2 * cZeta) * LL ^ 2 := by
      rw [← one_div_pow, Real.log_pow]
      have hlogζ : Real.log (1 / ζ) ≤ cZeta * LL ^ 2 :=
        (Real.log_le_iff_le_exp (by positivity)).mpr hinvZeta_exp
      push_cast
      have h2 : 2 * cZeta ≤ max 1 (2 * cZeta) := le_max_right _ _
      nlinarith only [hlogζ, h2, sq_nonneg LL]
    calc uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2)
        ≤ C_E1 * LL ^ 2 * (Real.log (LL + 2)) ^ 4 :=
          hE1_bound L rG (etaLD - c₁) (ζ ^ 2) hL (sub_pos.mpr hc₁) (sq_pos_of_pos hζ0)
            (pow_le_one₀ hζ0.le hζ1) hrG hv1 he1
      _ = C_E1 * (LL ^ 2 * (Real.log (LL + 2)) ^ 4) := by ring
      _ ≤ C_E1 * Q := mul_le_mul_of_nonneg_left hLL2LLL4_le_Q hCE1.le
  set Dref1 := ldAffineRefinementRefBond K' L q rG etaLD c₀ c₁ delta'
  have hDref1_exp : (Dref1 : ℝ) ≤ Real.exp (cDref1 * Q) := by
    have hfl : ((⌊Real.exp (uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2))⌋₊ :
        ℕ) : ℝ) ≤ Real.exp (C_E1 * Q) :=
      (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hE1_le)
    have hcast : (Dref1 : ℝ) = (rG : ℝ) ^ 2 *
        ((⌊Real.exp (uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2))⌋₊ :
          ℕ) : ℝ) := by dsimp only [Dref1, ldAffineRefinementRefBond]; push_cast; rfl
    rw [hcast]
    have h := mul_le_exp_s3 (Nat.cast_nonneg _)
      (pow_le_exp_s3 (Nat.cast_nonneg rG) hrG_exp 2) hfl
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cDref1]; rw [Nat.cast_ofNat]
  set xiR := ldAffineRefinementTrimRadius K' L q rG etaLD c₀ c₁ delta'
  have hinvXiR_exp : 1 / xiR ≤ Real.exp (cXiR * Q) := by
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ Real.exp (1 * Q) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) L]⟩).trans
        hL2_exp
    rw [show 1 / xiR = (1 / ζ) * (Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1) by
      dsimp only [xiR, ldAffineRefinementTrimRadius]
      rw [one_div_div]; ring]
    have hinvζQ : 1 / ζ ≤ Real.exp (cZeta * Q) :=
      hinvZeta_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLL2_le_Q hcZeta_nn))
    have h := mul_le_exp_s3 (Real.sqrt_nonneg _)
      (mul_le_exp_s3 (Nat.cast_nonneg _) hinvζQ hDref1_exp) hsq
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cXiR]; exact le_rfl
  have hBout_exp : (Bout : ℝ) ≤ Real.exp (cBout * Q) := by
    have hxiR_nn : 0 ≤ xiR := by dsimp only [xiR, ldAffineRefinementTrimRadius]; positivity
    have hdiv : (count : ℝ) / xiR ^ 2 ≤ Real.exp ((cCnt + 2 * cXiR) * Q) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := mul_le_exp_s3 (sq_nonneg _) hcount_exp
        (pow_le_exp_s3 (div_nonneg zero_le_one hxiR_nn) hinvXiR_exp 2)
      refine h.trans (Real.exp_le_exp.mpr ?_); rw [Nat.cast_ofNat]
    have hceil : ((⌈(count : ℝ) / xiR ^ 2⌉₊ : ℕ) : ℝ) ≤ Real.exp ((1 + cCnt + 2 * cXiR) * Q) := by
      have h := ceil_le_exp_s3 (by positivity) (by positivity) hQ1 hdiv
      refine h.trans (Real.exp_le_exp.mpr ?_); rw [add_assoc]
    dsimp only [Bout, ldAffineRefinementOutputBond]
    rw [Nat.cast_mul]
    refine (mul_le_exp_s3 (Nat.cast_nonneg _) hcount_exp hceil).trans (Real.exp_le_exp.mpr ?_)
    dsimp only [cBout]; linarith only []
  have htau_Q : (τ : ℝ) ≤ Real.exp (cBout * Q) := by
    refine htau_exp.trans (Real.exp_le_exp.mpr ?_)
    have hle : cTau ≤ cBout := by
      dsimp only [cBout, cXiR, cZeta]
      linarith only [hcCnt, hcTau_nn, hcAmp_nn, hcDelta_nn, hcDref1_nn]
    exact (mul_le_mul_of_nonneg_left hLL_le_Q hcTau_nn).trans
      (mul_le_mul_of_nonneg_right hle (by linarith only [hQ1]))
  exact ⟨htau_Q, hBout_exp⟩

end Step3Bounds

end TNLean.MPS.AreaLaw.ALVV
