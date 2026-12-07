/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeMergeCostBounds

/-!
# Universal-degree polynomial declared-cost bounds for `ffAlgorithmProgram`

This module combines the merge-tree bounds from `FFTreeMergeCostBounds` with Step 3 affine
filter-trim-Ritz bounds to establish the universal `(q, γ)`-independent polynomial degrees of
ALVV Theorem `t:unique`:

- `ffStep3_delta_and_steps_le_rpow`: bounds `1 / delta' ≤ C_d * (L + 2)^{p_δ + 1}` and
  `τ ≤ C_τ * (L + 2) * (L + 2)^α`.
- `ffStep3Cost_le_mul_pow`: algebraic Step 3 filter-trim-Ritz declared-cost envelope in
  `(X, Z, P)` coordinates.
- `ffAlgorithmCostBound_le_poly`: proves `Bout ≤ C_out * (L + 2)^{2 p_δ + 6}`, merge-tree
  declared cost `≤ C_tr * (L + 2)^6`, and total declared cost
  `ldAlgorithmCostBound ≤ C_cost * (L + 2)^{6 p_δ + 18}` with exponents independent of `(q, γ)`.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`
and `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855.
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section FFStep3AndTotalCost

private lemma log_le_rpow_div {x θ : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) :
    Real.log x ≤ (1 / θ) * x ^ θ := by
  have hx0 : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 θ)
  rw [Real.log_rpow hx0] at h1
  have h2 : θ * Real.log x ≤ x ^ θ := by linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ.le)
  rw [inv_mul_cancel_left₀ hθ.ne', ← one_div] at h3
  exact h3

/-- **Step 3 target closeness and affine iteration-count envelopes in subpolynomial form.**
At fixed `γ > 0`, `C_δ ≥ 1`, `p_δ : ℕ`, and `α > 0`, gives constants `C_d, C_τ ≥ 1` such that
whenever `1 / δ ≤ C_δ * (L + 1)^{p_δ}`:
`1 / delta' ≤ C_d * (L + 2)^{p_δ} * (L + 2)` and `τ ≤ C_τ * (L + 2) * (L + 2)^α`. -/
theorem ffStep3_delta_and_steps_le_rpow {γ C_δ α : ℝ} {p_δ : ℕ}
    (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) (hα : 0 < α) :
    ∃ C_d C_τ : ℝ, 1 ≤ C_d ∧ 1 ≤ C_τ ∧
      ∀ (L : ℕ) (δ : ℝ), 2 ≤ L → 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let delta' := dgStep3TargetCloseness δ γ L
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        1 / delta' ≤ C_d * ((L : ℝ) + 2) ^ p_δ * ((L : ℝ) + 2) ∧
          (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ α := by
  let C_d : ℝ := 2 + 4 * C_δ * max (1 / γ) 1
  have hCd1 : 1 ≤ C_d := by
    have : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
    dsimp only [C_d]; linarith only [this]
  let C_logd : ℝ := (Real.log (4 * C_d) + ((p_δ : ℝ) + 1)) / α
  have hClogd_nn : 0 ≤ C_logd := by
    have : 0 ≤ Real.log (4 * C_d) := Real.log_nonneg (by linarith only [hCd1])
    dsimp only [C_logd]; positivity
  let C_τ : ℝ := (2 * (γ + 1) / γ) * C_logd + 1
  have hCτ1 : 1 ≤ C_τ := by
    have : 0 ≤ (2 * (γ + 1) / γ) * C_logd := by positivity
    dsimp only [C_τ]; linarith only [this]
  refine ⟨C_d, C_τ, hCd1, hCτ1, ?_⟩
  intro L δ hL hδ0 _ hδinv delta' τ
  set X : ℝ := (L : ℝ) + 2
  set Z : ℝ := X ^ α
  set P : ℝ := X ^ p_δ
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hX1 hα.le
  have hP1 : 1 ≤ P := one_le_pow₀ hX1
  have hd0 : 0 < delta' := lt_min (by norm_num) (div_pos (lt_min (by positivity) (by positivity))
    (by positivity))
  have hd_half : delta' ≤ 1 / 2 := min_le_left _ _
  have hinv_d : 1 / delta' ≤ C_d * P * X := by
    have hinv_delta : 1 / δ ≤ C_δ * P :=
      hδinv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_δ)
        (by linarith only [hCδ]))
    have hbranch2 : 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) ≤
        (4 * C_δ * max (1 / γ) 1) * P * X := by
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
      have h2 : 1 / min (δ * γ / 4) (δ / 4) ≤ (4 * C_δ * max (1 / γ) 1) * P :=
        h1.trans ((mul_le_mul_of_nonneg_left hinv_delta (by positivity)).trans_eq (by ring))
      calc ((L : ℝ) + 1) * (1 / min (δ * γ / 4) (δ / 4))
          ≤ X * ((4 * C_δ * max (1 / γ) 1) * P) := by
            gcongr; dsimp only [X]; linarith
        _ = (4 * C_δ * max (1 / γ) 1) * P * X := by ring
    have hinv_min : 1 / delta' = max 2 (1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))) := by
      dsimp only [delta', dgStep3TargetCloseness]
      by_cases h : (1 / 2 : ℝ) ≤ min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)
      · rw [min_eq_left h]
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
        rw [max_eq_left (by linarith only [this])]; norm_num
      · push Not at h
        rw [min_eq_right h.le]
        have hpos : 0 < min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1) :=
          div_pos (lt_min (by positivity) (by positivity)) (by positivity)
        have := one_div_le_one_div_of_le hpos h.le
        rw [max_eq_right (by linarith only [this])]
    rw [hinv_min]
    have hPX1 : (1 : ℝ) ≤ P * X := by nlinarith only [hP1, hX1]
    refine max_le ?_ ?_
    · have h2 : (2 : ℝ) ≤ C_d := by
        have : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
        dsimp only [C_d]; linarith only [this]
      calc (2 : ℝ) ≤ C_d := h2
        _ ≤ C_d * (P * X) := le_mul_of_one_le_right (by linarith only [hCd1]) hPX1
        _ = C_d * P * X := by ring
    · calc 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))
          ≤ (4 * C_δ * max (1 / γ) 1) * P * X := hbranch2
        _ ≤ C_d * P * X := by
            have hle : 4 * C_δ * max (1 / γ) 1 ≤ C_d := by dsimp only [C_d]; linarith
            nlinarith only [hle, hP1, hX1]
  refine ⟨hinv_d, ?_⟩
  have hA_le : affineFilterScale L γ ≤ 2 * (γ + 1) * X := by
    dsimp only [affineFilterScale, X]; nlinarith only [hγ, Nat.cast_nonneg (α := ℝ) L]
  have hlog_le : Real.log (4 / delta') ≤ C_logd * Z := by
    have h4d : 4 / delta' ≤ (4 * C_d) * X ^ (p_δ + 1) := by
      rw [div_eq_mul_one_div, pow_succ]
      calc 4 * (1 / delta') ≤ 4 * (C_d * P * X) := mul_le_mul_of_nonneg_left hinv_d (by norm_num)
        _ = (4 * C_d) * (P * X) := by ring
    have h1 : Real.log (4 / delta') ≤
        Real.log (4 * C_d) + ((p_δ : ℝ) + 1) * Real.log X := by
      calc Real.log (4 / delta')
          ≤ Real.log ((4 * C_d) * X ^ (p_δ + 1)) := Real.log_le_log (by positivity) h4d
        _ = Real.log (4 * C_d) + ((p_δ : ℝ) + 1) * Real.log X := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hLL1 : 1 ≤ Real.log X := one_le_log_add_two hL
    have hl40 : 0 ≤ Real.log (4 * C_d) := Real.log_nonneg (by linarith only [hCd1])
    have h2 : Real.log (4 / delta') ≤
        (Real.log (4 * C_d) + ((p_δ : ℝ) + 1)) * Real.log X := by nlinarith only [h1, hLL1, hl40]
    have hLL_rpow := log_le_rpow_div hX1 hα
    calc Real.log (4 / delta')
        ≤ (Real.log (4 * C_d) + ((p_δ : ℝ) + 1)) * ((1 / α) * Z) :=
          h2.trans (mul_le_mul_of_nonneg_left hLL_rpow (by positivity))
      _ = C_logd * Z := by dsimp only [C_logd]; ring
  have harg_le : (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') ≤
      ((2 * (γ + 1) / γ) * C_logd) * (X * Z) := by
    have hden : 2 * (γ / 2 - 0) = γ := by ring
    rw [hden]
    have hlog0 : 0 ≤ Real.log (4 / delta') :=
      Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd_half]))
    have hfrac : affineFilterScale L γ / γ ≤ (2 * (γ + 1) / γ) * X := by
      rw [div_le_iff₀ hγ]; exact hA_le.trans_eq (by field_simp [hγ.ne'])
    calc affineFilterScale L γ / γ * Real.log (4 / delta')
        ≤ ((2 * (γ + 1) / γ) * X) * (C_logd * Z) :=
          mul_le_mul hfrac hlog_le hlog0 (by positivity)
      _ = ((2 * (γ + 1) / γ) * C_logd) * (X * Z) := by ring
  have harg0 : 0 ≤ (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') := by
    have hden : 2 * (γ / 2 - 0) = γ := by ring
    rw [hden]
    have hA0 : 0 ≤ affineFilterScale L γ := by dsimp only [affineFilterScale]; positivity
    have hlog0 : 0 ≤ Real.log (4 / delta') :=
      Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd_half]))
    positivity
  have hXZ1 : (1 : ℝ) ≤ X * Z := by nlinarith only [hX1, hZ1]
  dsimp only [τ, ldAffineRefinementSteps]; rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by nlinarith only [hCτ1, hXZ1]) ?_
  have hc : ((⌈(affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta')⌉₊ : ℕ) : ℝ) ≤
      (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') + 1 :=
    (Nat.ceil_lt_add_one harg0).le
  have h1 : (affineFilterScale L γ / (2 * (γ / 2 - 0))) * Real.log (4 / delta') + 1 ≤
      C_τ * (X * Z) := by dsimp only [C_τ]; linarith only [harg_le, hXZ1]
  exact (hc.trans h1).trans_eq (by ring)

/-- **Step 3 filter-trim-Ritz declared-cost bound in `(X, Z, P)` coordinates.**
With `Z^{44} = X`, `count ≤ C1 * Z`, `τ ≤ C_τ * X * Z`, and
`BrefIn, Bout ≤ O(P^2 * X^5 * Z^6)`, the total Step 3 declared cost is `O(P^6 * X^{18})`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem ffStep3Cost_le_mul_pow {L q count BrefIn Bout τ : ℕ} {X Z P C1 C_τ CrefIn Cout : ℝ}
    (hX1 : 1 ≤ X) (hZ1 : 1 ≤ Z) (hP1 : 1 ≤ P) (hZ44 : Z ^ 44 = X)
    (hC1 : 0 ≤ C1) (hCτ : 0 ≤ C_τ) (hCrefIn : 0 ≤ CrefIn)
    (hL : (L : ℝ) ≤ X) (hcnt : (count : ℝ) ≤ C1 * Z) (hτ : (τ : ℝ) ≤ C_τ * X * Z)
    (hBref : (BrefIn : ℝ) ≤ CrefIn * P ^ 2 * X ^ 5 * Z ^ 6)
    (hBout : (Bout : ℝ) ≤ Cout * P ^ 2 * X ^ 5 * Z ^ 6) :
    ((τ * (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn +
        collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn)) +
      ritzExtractCost L q count Bout : ℕ) : ℝ) ≤
      (C_τ * ((1 + C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) +
          (1 + (q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3)) +
        (1 + (q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3)) * (P ^ 6 * X ^ 18) := by
  have h1_16 : (1 : ℝ) ≤ P ^ 6 * X ^ 16 * Z ^ 21 := by
    have h12 : (1 : ℝ) ≤ P ^ 6 * X ^ 16 := by
      nlinarith only [one_le_pow₀ hP1 (n := 6), one_le_pow₀ hX1 (n := 16)]
    nlinarith only [h12, one_le_pow₀ hZ1 (n := 21)]
  have h1_18 : (1 : ℝ) ≤ P ^ 6 * X ^ 18 := by
    nlinarith only [one_le_pow₀ hP1 (n := 6), one_le_pow₀ hX1 (n := 18)]
  have hZ22 : Z ^ 22 ≤ X := (pow_le_pow_right₀ hZ1 (by decide : 22 ≤ 44)).trans_eq hZ44
  have hpow16 {a b c : ℕ} (ha : a ≤ 6) (hb : b ≤ 16) (hc : c ≤ 21) :
      P ^ a * X ^ b * Z ^ c ≤ P ^ 6 * X ^ 16 * Z ^ 21 :=
    mul_le_mul (mul_le_mul (pow_le_pow_right₀ hP1 ha) (pow_le_pow_right₀ hX1 hb)
      (by positivity) (by positivity)) (pow_le_pow_right₀ hZ1 hc) (by positivity) (by positivity)
  have hAff : (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn : ℝ) ≤
      (1 + C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) *
        (P ^ 6 * X ^ 16 * Z ^ 21) := by
    dsimp only [applyAffineFilterCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have hcast : (q : ℝ) ^ 2 + 2 = ((q ^ 2 + 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    have h1 : (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * (BrefIn : ℝ) ^ 2 ≤
        (C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) *
          (P ^ 4 * X ^ 11 * Z ^ 13) := by
      calc (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * (BrefIn : ℝ) ^ 2
          ≤ (C1 * Z) * X * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 *
              (CrefIn * P ^ 2 * X ^ 5 * Z ^ 6) ^ 2 := by gcongr
        _ = (C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) *
              (P ^ 4 * X ^ 11 * Z ^ 13) := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (hpow16 (by decide) (by decide) (by decide)) (by positivity))
    linarith only [h1_16, h2]
  have hTrim : (collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn) : ℝ) ≤
      (1 + (q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3) * (P ^ 6 * X ^ 16 * Z ^ 21) := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have hcast : (q : ℝ) ^ 2 + 2 = ((q ^ 2 + 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    have h1 : (L : ℝ) * (q : ℝ) * ((count : ℝ) * (((q ^ 2 + 2 : ℕ) : ℝ) * (BrefIn : ℝ))) ^ 3 ≤
        ((q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3) * (P ^ 6 * X ^ 16 * Z ^ 21) := by
      calc (L : ℝ) * (q : ℝ) * ((count : ℝ) * (((q ^ 2 + 2 : ℕ) : ℝ) * (BrefIn : ℝ))) ^ 3
          ≤ X * (q : ℝ) * ((C1 * Z) * (((q ^ 2 + 2 : ℕ) : ℝ) *
              (CrefIn * P ^ 2 * X ^ 5 * Z ^ 6))) ^ 3 := by gcongr
        _ = ((q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3) * (P ^ 6 * X ^ 16 * Z ^ 21) := by
            ring
    linarith only [h1_16, h1]
  have hLoop : ((τ * (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn +
      collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn)) : ℕ) : ℝ) ≤
      (C_τ * ((1 + C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) +
        (1 + (q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3))) * (P ^ 6 * X ^ 18) := by
    rw [Nat.cast_mul, Nat.cast_add]
    set K := (1 + C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) +
      (1 + (q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3)
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    have hsum : (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn : ℝ) +
        (collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn) : ℝ) ≤
        K * (P ^ 6 * X ^ 16 * Z ^ 21) := by dsimp only [K]; linarith only [hAff, hTrim]
    calc (τ : ℝ) * ((applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn : ℝ) +
            (collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn) : ℝ))
        ≤ (C_τ * X * Z) * (K * (P ^ 6 * X ^ 16 * Z ^ 21)) :=
          mul_le_mul hτ hsum (by positivity) (by positivity)
      _ = (C_τ * K) * (P ^ 6 * X ^ 17 * Z ^ 22) := by ring
      _ ≤ (C_τ * K) * (P ^ 6 * X ^ 17 * X) := by gcongr
      _ = (C_τ * K) * (P ^ 6 * X ^ 18) := by ring
  have hRitz : (ritzExtractCost L q count Bout : ℝ) ≤
      (1 + (q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) * (P ^ 6 * X ^ 18) := by
    dsimp only [ritzExtractCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hZ15 : Z ^ 15 ≤ X := (pow_le_pow_right₀ hZ1 (by decide : 15 ≤ 44)).trans_eq hZ44
    have hP46 : P ^ 4 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by decide : 4 ≤ 6)
    have hX1117 : X ^ 11 ≤ X ^ 17 := pow_le_pow_right₀ hX1 (by decide : 11 ≤ 17)
    have h1 : (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (count : ℝ) ^ 3 ≤
        ((q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) * (P ^ 6 * X ^ 18) := by
      calc (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (count : ℝ) ^ 3
          ≤ X * (q : ℝ) ^ 2 * (Cout * P ^ 2 * X ^ 5 * Z ^ 6) ^ 2 * (C1 * Z) ^ 3 := by gcongr
        _ = ((q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) * (P ^ 4 * X ^ 11 * Z ^ 15) := by ring
        _ ≤ ((q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) * (P ^ 6 * X ^ 17 * X) := by gcongr
        _ = ((q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) * (P ^ 6 * X ^ 18) := by ring
    linarith only [h1_18, h1]
  rw [Nat.cast_add]
  linarith only [hLoop, hRitz]

/-- **Universal `(q, γ)`-independent polynomial degree bounds for `ffAlgorithmProgram`
(ALVV Theorem `t:unique`).** At fixed `K' > 0`, `q ≥ 2`, `γ > 0`, and polynomial inverse precision
`1 / δ ≤ C_δ (L + 1)^{p_δ}` (`β = 1 / L²`), supplies constants `C_out, C_tr, C_cost > 0`
independent of `(L, δ)` such that:
- `Bout ≤ C_out * (L + 2)^{2 p_δ + 6}`,
- merge-tree declared cost `≤ C_tr * (L + 2)^6`, and
- total declared cost `ldAlgorithmCostBound ≤ C_cost * (L + 2)^{6 p_δ + 18}`.

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem ffAlgorithmCostBound_le_poly {K' γ C_δ : ℝ} {q p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) :
    let ell := ffHalfScaleEll q γ
    let width := 4 * ell
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    ∃ C_out C_tr C_cost : ℝ, 0 < C_out ∧ 0 < C_tr ∧ 0 < C_cost ∧
      ∀ (L : ℕ) (δ : ℝ), 2 ≤ L → 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let Dref := dgReferenceBond K' L q 1 γ (1 / 10000)
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        let delta' := dgStep3TargetCloseness δ γ L
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let Bout := dgAffineRefinementOutputBond K' L q count 1 γ δ
        (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (2 * p_δ + 6) ∧
          ((max 1 L * (leafSpaceCost q width +
              ldMergeNodeCost L q width D Bop power s count xi) : ℕ) : ℝ) ≤
            C_tr * ((L : ℝ) + 2) ^ 6 ∧
          (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) ≤
            C_cost * ((L : ℝ) + 2) ^ (6 * p_δ + 18) := by
  intro ell width D Bop
  let α : ℝ := 1 / 44
  have hα : 0 < α := by norm_num
  obtain ⟨C1, hC1, hsub⟩ := ff_bop_pow_clog_le_rpow hq hγ hα
  obtain ⟨Cbn, Ctr, hCbn1, hCtr1, htree_all⟩ :=
    ffMergeTree_bond_and_cost_le_rpow (K' := K') (γ := γ) (ε := 1) hK' hq hγ zero_lt_one
  obtain ⟨C_d, C_τ, hCd1, hCτ1, hstep3_dt⟩ :=
    ffStep3_delta_and_steps_le_rpow (γ := γ) (C_δ := C_δ) (α := α) (p_δ := p_δ) hγ hCδ hα
  obtain ⟨C_ζ, hCζ1, hCζ_eq⟩ : ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ C_ζ = 256 * C_τ * C_d :=
    ⟨256 * C_τ * C_d, by nlinarith only [hCτ1, hCd1], rfl⟩
  obtain ⟨Cref1, _, href1_poly⟩ := dg_reference_bond_le_rpow (K := K') (γ := γ)
    (C_r := 1) (C_ε := C_ζ ^ 2) (α := α) (q := q) (p_r := 0) (p_ε := 2 * p_δ + 5)
    hK' (by omega) hγ le_rfl (one_le_pow₀ hCζ1) hα
  obtain ⟨CxiR, hCxiR_eq⟩ : ∃ CxiR : ℝ, CxiR = C_ζ * Cref1 := ⟨C_ζ * Cref1, rfl⟩
  obtain ⟨Cout, hCout1, hCout_ge⟩ : ∃ Cout : ℝ, 1 ≤ Cout ∧ C1 * (C1 * CxiR ^ 2 + 1) ≤ Cout :=
    ⟨max 1 (C1 * (C1 * CxiR ^ 2 + 1)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CrefIn, hCrefIn0, hCbn_le, hCout_le⟩ : ∃ CrefIn : ℝ,
      0 ≤ CrefIn ∧ Cbn ≤ CrefIn ∧ Cout ≤ CrefIn :=
    ⟨max Cbn Cout, le_trans (by norm_num) (le_trans hCout1 (le_max_right _ _)),
      le_max_left _ _, le_max_right _ _⟩
  have hC10 : 0 ≤ C1 := by linarith only [hC1]
  have hCτ0 : 0 ≤ C_τ := by linarith only [hCτ1]
  obtain ⟨Cstep3, hCstep3_nn, hCstep3_eq⟩ : ∃ Cstep3 : ℝ, 0 ≤ Cstep3 ∧
      Cstep3 = C_τ * ((1 + C1 * (q : ℝ) ^ 2 * ((q ^ 2 + 2 : ℕ) : ℝ) ^ 2 * CrefIn ^ 2) +
          (1 + (q : ℝ) * (C1 * ((q ^ 2 + 2 : ℕ) : ℝ) * CrefIn) ^ 3)) +
        (1 + (q : ℝ) ^ 2 * Cout ^ 2 * C1 ^ 3) :=
    ⟨_, by positivity, rfl⟩
  refine ⟨Cout, Ctr, Ctr + Cstep3, by linarith only [hCout1], by linarith only [hCtr1],
    by linarith only [hCtr1, hCstep3_nn], ?_⟩
  intro L δ hL hδ0 hδ1 hδinv Dref xi s power count delta' τ Bout
  obtain ⟨_, hcnt_le, _⟩ := hsub L hL
  obtain ⟨hBn_le, htree_rpow⟩ := htree_all L hL
  obtain ⟨hinv_d, hτ_le⟩ := hstep3_dt L δ hL hδ0 hδ1 hδinv
  set X : ℝ := (L : ℝ) + 2
  set Z : ℝ := X ^ α
  set P : ℝ := X ^ p_δ
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hXpos : 0 < X := by linarith only [hX1]
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hX1 hα.le
  have hP1 : 1 ≤ P := one_le_pow₀ hX1
  have hZ44 : Z ^ 44 = X := by
    dsimp only [Z, α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hZ6 : Z ^ 6 ≤ X := (pow_le_pow_right₀ hZ1 (by decide : 6 ≤ 44)).trans_eq hZ44
  have hZ2 : Z ^ 2 ≤ X := (pow_le_pow_right₀ hZ1 (by decide : 2 ≤ 44)).trans_eq hZ44
  have htree_6 : ((max 1 L * (leafSpaceCost q width +
      ldMergeNodeCost L q width D Bop power s count xi) : ℕ) : ℝ) ≤ Ctr * X ^ 6 := by
    have heq : X ^ ((5 : ℝ) + (1 : ℝ)) = X ^ (6 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rwa [heq] at htree_rpow
  have hd0 : 0 < delta' := lt_min (by norm_num) (div_pos (lt_min (by positivity) (by positivity))
    (by positivity))
  have hd_half : delta' ≤ 1 / 2 := min_le_left _ _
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
  have hinv_ζ : 1 / ζ ≤ C_ζ * P * X ^ 2 * Z := by
    have heq : 1 / ζ = 256 * ((τ : ℝ) * (1 / delta')) := by
      rw [hζ_eq]; field_simp [hd0.ne']
    rw [heq, hCζ_eq]
    calc 256 * ((τ : ℝ) * (1 / delta'))
        ≤ 256 * ((C_τ * X * Z) * (C_d * P * X)) := by gcongr
      _ = 256 * C_τ * C_d * P * X ^ 2 * Z := by ring
  have hinv_ζsq : 1 / ζ ^ 2 ≤ C_ζ ^ 2 * X ^ (2 * p_δ + 5) := by
    rw [← one_div_pow]
    calc (1 / ζ) ^ 2 ≤ (C_ζ * P * X ^ 2 * Z) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_ζ 2
      _ = C_ζ ^ 2 * P ^ 2 * X ^ 4 * Z ^ 2 := by ring
      _ ≤ C_ζ ^ 2 * P ^ 2 * X ^ 4 * X := by gcongr
      _ = C_ζ ^ 2 * X ^ (2 * p_δ + 5) := by
          dsimp only [P]; rw [← pow_mul, show 2 * p_δ + 5 = p_δ * 2 + 4 + 1 by omega,
            pow_add, pow_add, pow_one]; ring
  have hDref1_le : (dgAffineRefinementRefBond K' L q 1 γ δ : ℝ) ≤ Cref1 * Z := by
    dsimp only [dgAffineRefinementRefBond]
    have hraw := (href1_poly L 1 (ζ ^ 2) hL le_rfl (by simp) (sq_pos_of_pos hζ0)
      (pow_le_one₀ hζ0.le hζ1) hinv_ζsq).2
    simpa only [one_pow, one_mul, Nat.cast_zero, mul_zero, zero_add] using hraw
  have hinv_xiR2 : (1 / dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2 ≤
      CxiR ^ 2 * P ^ 2 * X ^ 5 * Z ^ 4 := by
    have heq : (1 / dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2 =
        (1 / ζ) ^ 2 * (dgAffineRefinementRefBond K' L q 1 γ δ : ℝ) ^ 2 * ((L : ℝ) + 1) := by
      dsimp only [dgAffineRefinementTrimRadius, ζ]
      rw [one_div_div, div_eq_mul_one_div, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [heq, hCxiR_eq]
    calc (1 / ζ) ^ 2 * (dgAffineRefinementRefBond K' L q 1 γ δ : ℝ) ^ 2 * ((L : ℝ) + 1)
        ≤ (C_ζ * P * X ^ 2 * Z) ^ 2 * (Cref1 * Z) ^ 2 * X := by
          gcongr; dsimp only [X]; linarith
      _ = (C_ζ * Cref1) ^ 2 * P ^ 2 * X ^ 5 * Z ^ 4 := by ring
  have hBout_XZP : (Bout : ℝ) ≤ Cout * P ^ 2 * X ^ 5 * Z ^ 6 := by
    have hdiv : (count : ℝ) / (dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2 ≤
        (C1 * CxiR ^ 2) * (P ^ 2 * X ^ 5 * Z ^ 5) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      calc (count : ℝ) * (1 / dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2
          ≤ (C1 * Z) * (CxiR ^ 2 * P ^ 2 * X ^ 5 * Z ^ 4) := by gcongr
        _ = (C1 * CxiR ^ 2) * (P ^ 2 * X ^ 5 * Z ^ 5) := by ring
    have hPX5Z5 : (1 : ℝ) ≤ P ^ 2 * X ^ 5 * Z ^ 5 := by
      have h12 : (1 : ℝ) ≤ P ^ 2 * X ^ 5 := by
        nlinarith only [one_le_pow₀ hP1 (n := 2), one_le_pow₀ hX1 (n := 5)]
      nlinarith only [h12, one_le_pow₀ hZ1 (n := 5)]
    have hceil : ((⌈(count : ℝ) / (dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2⌉₊ : ℕ) : ℝ) ≤
        (C1 * CxiR ^ 2 + 1) * (P ^ 2 * X ^ 5 * Z ^ 5) := by
      have h1 := (Nat.ceil_lt_add_one (a := (count : ℝ) /
        (dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2) (by positivity)).le
      linarith only [h1, hdiv, hPX5Z5]
    dsimp only [Bout, dgAffineRefinementOutputBond]; rw [Nat.cast_mul]
    calc (count : ℝ) * ((⌈(count : ℝ) /
            (dgAffineRefinementTrimRadius K' L q 1 γ δ) ^ 2⌉₊ : ℕ) : ℝ)
        ≤ (C1 * Z) * ((C1 * CxiR ^ 2 + 1) * (P ^ 2 * X ^ 5 * Z ^ 5)) := by gcongr
      _ = (C1 * (C1 * CxiR ^ 2 + 1)) * P ^ 2 * X ^ 5 * Z ^ 6 := by ring
      _ ≤ Cout * P ^ 2 * X ^ 5 * Z ^ 6 := by gcongr
  have hBout_poly : (Bout : ℝ) ≤ Cout * X ^ (2 * p_δ + 6) := by
    calc (Bout : ℝ) ≤ Cout * P ^ 2 * X ^ 5 * Z ^ 6 := hBout_XZP
      _ ≤ Cout * P ^ 2 * X ^ 5 * X := by gcongr
      _ = Cout * X ^ (2 * p_δ + 6) := by
          dsimp only [P]; rw [← pow_mul, show 2 * p_δ + 6 = p_δ * 2 + 5 + 1 by omega,
            pow_add, pow_add, pow_one]; ring
  refine ⟨hBout_poly, htree_6, ?_⟩
  have hBn_2 : (ldTreeNodeBond q width count xi : ℝ) ≤ Cbn * X ^ 2 := by
    have heq : X ^ ((1 : ℝ) + (1 : ℝ)) = X ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rwa [heq] at hBn_le
  have hBref_XZP : ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ) ≤
      CrefIn * P ^ 2 * X ^ 5 * Z ^ 6 := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · calc (ldTreeNodeBond q width count xi : ℝ) ≤ Cbn * X ^ 2 := hBn_2
        _ ≤ CrefIn * X ^ 2 := mul_le_mul_of_nonneg_right hCbn_le (sq_nonneg X)
        _ ≤ CrefIn * (P ^ 2 * X ^ 5 * Z ^ 6) := by
            refine mul_le_mul_of_nonneg_left ?_ hCrefIn0
            have h1 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by decide)
            have h2 : X ^ 5 ≤ P ^ 2 * X ^ 5 :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
            exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ1))
        _ = CrefIn * P ^ 2 * X ^ 5 * Z ^ 6 := by ring
    · exact hBout_XZP.trans (by gcongr)
  have hL_X : (L : ℝ) ≤ X := by dsimp only [X]; linarith
  have hs3 := ffStep3Cost_le_mul_pow (q := q) hX1 hZ1 hP1 hZ44 hC10 hCτ0 hCrefIn0 hL_X hcnt_le
    hτ_le hBref_XZP hBout_XZP
  have hPX18 : P ^ 6 * X ^ 18 = X ^ (6 * p_δ + 18) := by
    dsimp only [P]; rw [← pow_mul, show 6 * p_δ + 18 = p_δ * 6 + 18 by omega, pow_add]
  rw [hPX18, ← hCstep3_eq] at hs3
  have htree_18 : ((max 1 L * (leafSpaceCost q width +
      ldMergeNodeCost L q width D Bop power s count xi) : ℕ) : ℝ) ≤
      Ctr * X ^ (6 * p_δ + 18) :=
    htree_6.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by omega))
      (by linarith only [hCtr1]))
  have hsplit : (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) =
      ((max 1 L * (leafSpaceCost q width +
        ldMergeNodeCost L q width D Bop power s count xi) : ℕ) : ℝ) +
      ((τ * (applyAffineFilterCost L q (q ^ 2 + 2) count
            (max (ldTreeNodeBond q width count xi) Bout) +
          collectiveTrimCost L q count
            ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout)) +
        ritzExtractCost L q count Bout : ℕ) : ℝ) := by
    dsimp only [ldAlgorithmCostBound]; simp only [Nat.cast_add]; ring
  rw [hsplit]
  exact (add_le_add htree_18 hs3).trans_eq (by ring)

end FFStep3AndTotalCost

end TNLean.MPS.AreaLaw.ALVV
