/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeNodeCostBounds

/-!
# Polynomial `n^{Õ(γ⁻²)}` declared-cost bounds for `dgAlgorithmProgram`

This module combines the parameter envelopes of `DGTreeParameterEnvelopes` with the node-level
and Step 3 envelopes of `DGTreeNodeCostBounds` to bound `dgAlgorithmCostBound`:

- `dgAlgorithmCostDegree_le`: bounds the total polynomial degree
  `P_cost = 3 ⌈110 ℓ² log q⌉₊ + 40 p_r + 6 p_δ + 46` by
  `7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)`.
- `dgAlgorithmCostBound_assemble_poly`: assembles the polynomial declared-cost bound from the
  individual node, loop, and Step 3 bounds.
- `dgAlgorithmCostBound_le_poly`: simultaneous polynomial bounds on `Bout` and the full declared
  query cost `dgAlgorithmCostBound ≤ C_cost * (L + 2)^{P_cost}`.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section DegenerateGroundCostBounds

private lemma one_le_add_two_pow' (L k : ℕ) : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ k :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])

private lemma pow_add_two_mono' {L a b : ℕ} (hab : a ≤ b) :
    ((L : ℝ) + 2) ^ a ≤ ((L : ℝ) + 2) ^ b :=
  pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L]) hab

private lemma poly_of_const' {L a : ℕ} {x C : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ C * ((L : ℝ) + 2) ^ a :=
  hx.trans (le_mul_of_one_le_right hC (one_le_add_two_pow' L a))

private lemma poly_mul' {L a b : ℕ} {x y Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hy : 0 ≤ y)
    (hx : x ≤ Cx * ((L : ℝ) + 2) ^ a) (hyb : y ≤ Cy * ((L : ℝ) + 2) ^ b) :
    x * y ≤ (Cx * Cy) * ((L : ℝ) + 2) ^ (a + b) :=
  (mul_le_mul hx hyb hy (mul_nonneg hCx (by positivity))).trans_eq (by rw [pow_add]; ring)

private lemma poly_pow' {L a : ℕ} {x C : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ C * ((L : ℝ) + 2) ^ a)
    (k : ℕ) : x ^ k ≤ C ^ k * ((L : ℝ) + 2) ^ (k * a) := by
  calc x ^ k ≤ (C * ((L : ℝ) + 2) ^ a) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = C ^ k * ((L : ℝ) + 2) ^ (k * a) := by rw [mul_pow, ← pow_mul, mul_comm a k]

private lemma dg_log_inv_beta_le' {L : ℕ} (hL : 2 ≤ L) :
    Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * ((L : ℝ) + 2) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [one_div_one_div, Real.log_pow]
  have hlog : Real.log (L : ℝ) ≤ (L : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  push_cast; linarith only [hlog]

private lemma dg_exp_tree_le (a b c : ℕ) :
    3 * a + 40 * b + 40 ≤ 3 * a + 40 * b + 6 * c + 46 := by omega

private lemma dg_exp_s3_le (a b c : ℕ) :
    28 * b + 6 * c + 46 ≤ 3 * a + 40 * b + 6 * c + 46 := by omega

private lemma dg_exp_bn_le (b c : ℕ) : 6 * b + 6 ≤ 6 * b + 2 * c + 12 := by omega

private lemma dg_exp_two_le (b : ℕ) : 2 ≤ 2 * (b + 1) := by omega

private lemma dg_exp_tree_eq (a b : ℕ) : 3 * a + 40 * b + 40 = a * 3 + (b + 1) * 40 := by omega

private lemma dg_exp_s3_eq (b c : ℕ) :
    28 * b + 6 * c + 46 = (b + 1) * 10 + (6 * b + 2 * c + 12) * 3 := by omega

/-- **Explicit `Õ(γ⁻²)` upper bound on the polynomial degree `P_cost` of `dgAlgorithmProgram`.**
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem dgAlgorithmCostDegree_le {q p_r p_δ : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    ((3 * P_B + 40 * p_r + 6 * p_δ + 46 : ℕ) : ℝ) ≤
      (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) := by
  intro w etaLD S ell P_B
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  obtain ⟨hPB_le, _, _, _⟩ := softLDGenerateMPOBond_dg_le_poly hq hγ
  have hX0 : 0 ≤ (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have : 0 ≤ S := by
      have := (softLDTree_scalar_calibration hq hw heta0).2.2.2.1
      rw [min_eq_left (min_le_left (1 : ℝ) (γ / 4))] at this; linarith only [this]
    positivity
  have hcast : ((3 * P_B + 40 * p_r + 6 * p_δ + 46 : ℕ) : ℝ) =
      3 * (P_B : ℝ) + 40 * (p_r : ℝ) + 6 * (p_δ : ℝ) + 46 := by push_cast; ring
  rw [hcast]
  nlinarith only [hPB_le, hX0, Nat.cast_nonneg (α := ℝ) p_r, Nat.cast_nonneg (α := ℝ) p_δ]

/-- **Assembly of the full polynomial declared-cost bound for `dgAlgorithmProgram`.**
Combines `dgMergeNodeCost_le_mul_pow` and `dgStep3Cost_le_mul_pow` into the single-exponent bound
`dgAlgorithmCostBound ≤ (12 C_B³ C_E⁴⁰ + 6 C_E¹⁰ C_F³) * (L + 2)^{3 P_B + 40 p_r + 6 p_δ + 46}`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dgAlgorithmCostBound_assemble_poly {L q width D Bop c s τ Bout P_B p_r p_δ : ℕ}
    {xi C_B C_E C_F C_r C_Ds C_s0 C_Bn C_Bl C_τ C_out : ℝ}
    (hL : 2 ≤ L) (hD2 : 2 ≤ D)
    (hCB1 : 1 ≤ C_B) (hCE1 : 1 ≤ C_E) (hCF1 : 1 ≤ C_F)
    (hq2_C : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ C_E) (hD_C : (D : ℝ) ≤ C_E) (hCr_C : C_r + 11 ≤ C_E)
    (hDs_C : C_Ds ≤ C_E) (hD2s0_C : (D : ℝ) ^ 2 * C_s0 ≤ C_E)
    (hBn_C : C_Bn ≤ C_E) (hBl_C : C_Bl ≤ C_E) (hτ_C : C_τ ≤ C_E)
    (hleaf_C : (leafSpaceCost q width : ℝ) ≤ C_E)
    (hBn_F : C_Bn ≤ C_F) (hCout_F : C_out ≤ C_F)
    (hBn1 : 1 ≤ dgTreeNodeBond q width D s xi)
    (hc1 : ((c + 1 : ℕ) : ℝ) ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1))
    (hDs : ((D * s : ℕ) : ℝ) ≤ C_Ds * ((L : ℝ) + 2) ^ (p_r + 1))
    (hs0 : (dgMacroSampleSize D c s 0 : ℝ) ≤ C_s0 * ((L : ℝ) + 2) ^ (2 * p_r + 2))
    (hBn : (dgTreeNodeBond q width D s xi : ℝ) ≤ C_Bn * ((L : ℝ) + 2) ^ (6 * p_r + 6))
    (hBl : (dgTreeLoopBond q width D c s xi : ℝ) ≤ C_Bl * ((L : ℝ) + 2) ^ (8 * p_r + 8))
    (hBop : (Bop : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B)
    (hτ : (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) ^ 2)
    (hBout : (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12)) :
    (dgAlgorithmCostBound L q width D Bop c s τ xi Bout : ℝ) ≤
      (12 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3) *
        ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
  have hCB0 : 0 ≤ C_B := by linarith only [hCB1]
  have hCE0 : 0 ≤ C_E := by linarith only [hCE1]
  have hCF0 : 0 ≤ C_F := by linarith only [hCF1]
  have hL2nn : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
  let E : ℝ := C_E * ((L : ℝ) + 2) ^ (p_r + 1)
  let B : ℝ := C_B * ((L : ℝ) + 2) ^ P_B
  let F : ℝ := C_F * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12)
  have hE1 : 1 ≤ E := by
    have := one_le_add_two_pow' L (p_r + 1); dsimp only [E]; nlinarith only [hCE1, this]
  have hB1 : 1 ≤ B := by
    have := one_le_add_two_pow' L P_B; dsimp only [B]; nlinarith only [hCB1, this]
  have hF1 : 1 ≤ F := by
    have hpow := one_le_add_two_pow' L (6 * p_r + 2 * p_δ + 12)
    dsimp only [F]; nlinarith only [hCF1, hpow]
  have hL_E : (L : ℝ) ≤ E :=
    (show (L : ℝ) ≤ 1 * ((L : ℝ) + 2) ^ 1 by rw [one_mul, pow_one]; linarith only []).trans
      (mul_le_mul hCE1 (pow_add_two_mono' (Nat.le_add_left 1 p_r)) (pow_nonneg hL2nn 1) hCE0)
  have hq2_E : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ E := poly_of_const' hCE0 hq2_C
  have hq_E : (q : ℝ) ≤ E :=
    (by exact_mod_cast (show q ≤ q ^ 2 + 2 by nlinarith) : (q : ℝ) ≤ _).trans hq2_E
  have hD_E : (D : ℝ) ≤ E := poly_of_const' hCE0 hD_C
  have hc1_E : ((c + 1 : ℕ) : ℝ) ≤ E :=
    hc1.trans (mul_le_mul_of_nonneg_right hCr_C (pow_nonneg hL2nn _))
  have hDs_E : ((D * s : ℕ) : ℝ) ≤ E :=
    hDs.trans (mul_le_mul_of_nonneg_right hDs_C (pow_nonneg hL2nn _))
  have hD2s0_E : ((D ^ 2 * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤ E ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    have h1 : (D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ) ≤
        ((D : ℝ) ^ 2 * C_s0) * ((L : ℝ) + 2) ^ (2 * (p_r + 1)) := by
      rw [show 2 * (p_r + 1) = 2 * p_r + 2 by ring]
      exact (mul_le_mul_of_nonneg_left hs0 (sq_nonneg (D : ℝ))).trans_eq (by ring)
    have h2 : (D : ℝ) ^ 2 * C_s0 ≤ C_E ^ 2 := hD2s0_C.trans (le_self_pow₀ hCE1 (by decide))
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hL2nn _))).trans_eq
      (by dsimp only [E]; rw [mul_pow, ← pow_mul, mul_comm (p_r + 1) 2])
  have hDs0_E : ((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤ E ^ 2 :=
    (by exact_mod_cast Nat.mul_le_mul_right _ (show D ≤ D ^ 2 by nlinarith only [hD2]) :
      ((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤ _).trans hD2s0_E
  have hs0_E : (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2 :=
    (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega : 0 < D) :
      (dgMacroSampleSize D c s 0 : ℝ) ≤ _).trans hDs0_E
  have hBn_E : (dgTreeNodeBond q width D s xi : ℝ) ≤ E ^ 6 := by
    have hC : C_Bn ≤ C_E ^ 6 := hBn_C.trans (le_self_pow₀ hCE1 (by decide))
    exact (hBn.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hL2nn _))).trans_eq
      (by dsimp only [E]; rw [mul_pow, ← pow_mul, show (p_r + 1) * 6 = 6 * p_r + 6 by ring])
  have hBl_E : (dgTreeLoopBond q width D c s xi : ℝ) ≤ E ^ 8 := by
    have hC : C_Bl ≤ C_E ^ 8 := hBl_C.trans (le_self_pow₀ hCE1 (by decide))
    exact (hBl.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hL2nn _))).trans_eq
      (by dsimp only [E]; rw [mul_pow, ← pow_mul, show (p_r + 1) * 8 = 8 * p_r + 8 by ring])
  have hτ_E : (τ : ℝ) ≤ E ^ 2 := by
    have hC : C_τ ≤ C_E ^ 2 := hτ_C.trans (le_self_pow₀ hCE1 (by decide))
    have h1 := hτ.trans (mul_le_mul hC (pow_add_two_mono' (dg_exp_two_le p_r))
      (pow_nonneg hL2nn 2) (sq_nonneg C_E))
    exact h1.trans_eq (by dsimp only [E]; rw [mul_pow, ← pow_mul, mul_comm (p_r + 1) 2])
  have hleaf_E : (leafSpaceCost q width : ℝ) ≤ E := poly_of_const' hCE0 hleaf_C
  have hBref_F : ((max (dgTreeNodeBond q width D s xi) Bout : ℕ) : ℝ) ≤ F := by
    rw [Nat.cast_max]
    exact max_le
      (hBn.trans (mul_le_mul hBn_F (pow_add_two_mono' (dg_exp_bn_le p_r p_δ))
        (pow_nonneg hL2nn _) hCF0))
      (hBout.trans (mul_le_mul_of_nonneg_right hCout_F (pow_nonneg hL2nn _)))
  have hBout_F : (Bout : ℝ) ≤ F :=
    hBout.trans (mul_le_mul_of_nonneg_right hCout_F (pow_nonneg hL2nn _))
  have hnode := dgMergeNodeCost_le_mul_pow hE1 hB1 hBn1 hL_E hq_E hD_E hc1_E hDs_E hs0_E hDs0_E
    hD2s0_E hBn_E hBl_E hBop
  have htree : ((max 1 L * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) :
      ℕ) : ℝ) ≤ 12 * B ^ 3 * E ^ 40 := by
    rw [max_eq_right (by omega : 1 ≤ L), Nat.cast_mul, Nat.cast_add]
    have hleaf' : (leafSpaceCost q width : ℝ) ≤ B ^ 3 * E ^ 39 :=
      hleaf_E.trans ((le_self_pow₀ hE1 (by decide : 39 ≠ 0)).trans
        (le_mul_of_one_le_left (pow_nonneg (by linarith only [hE1]) 39) (one_le_pow₀ hB1)))
    calc (L : ℝ) * ((leafSpaceCost q width : ℝ) + (dgMergeNodeCost L q width D Bop c s xi : ℝ))
        ≤ E * (12 * B ^ 3 * E ^ 39) :=
          mul_le_mul hL_E (by linarith only [hleaf', hnode])
            (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hE1])
      _ = 12 * B ^ 3 * E ^ 40 := by ring
  have hs3 := dgStep3Cost_le_mul_pow hE1 hF1 hL_E hq_E hq2_E hDs_E hτ_E hBref_F hBout_F
  have htree_poly : 12 * B ^ 3 * E ^ 40 ≤
      (12 * C_B ^ 3 * C_E ^ 40) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
    have heq : 12 * B ^ 3 * E ^ 40 =
        (12 * C_B ^ 3 * C_E ^ 40) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 40) := by
      dsimp only [B, E]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, dg_exp_tree_eq P_B p_r, pow_add]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_add_two_mono' (dg_exp_tree_le P_B p_r p_δ))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCB0 3)) (pow_nonneg hCE0 40))
  have hs3_poly : 6 * E ^ 10 * F ^ 3 ≤
      (6 * C_E ^ 10 * C_F ^ 3) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
    have heq : 6 * E ^ 10 * F ^ 3 =
        (6 * C_E ^ 10 * C_F ^ 3) * ((L : ℝ) + 2) ^ (28 * p_r + 6 * p_δ + 46) := by
      dsimp only [E, F]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, dg_exp_s3_eq p_r p_δ, pow_add]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_add_two_mono' (dg_exp_s3_le P_B p_r p_δ))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCE0 10)) (pow_nonneg hCF0 3))
  have htotal : (dgAlgorithmCostBound L q width D Bop c s τ xi Bout : ℝ) ≤
      12 * B ^ 3 * E ^ 40 + 6 * E ^ 10 * F ^ 3 := by
    dsimp only [dgAlgorithmCostBound]
    have hsplit : (max 1 L * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) +
        τ * (applyAffineFilterCost L q (q ^ 2 + 2) (D * s)
            (max (dgTreeNodeBond q width D s xi) Bout) +
          collectiveTrimCost L q (D * s)
            ((q ^ 2 + 2) * max (dgTreeNodeBond q width D s xi) Bout)) +
        ritzExtractCost L q (D * s) Bout : ℕ) =
        max 1 L * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) +
        (τ * (applyAffineFilterCost L q (q ^ 2 + 2) (D * s)
            (max (dgTreeNodeBond q width D s xi) Bout) +
          collectiveTrimCost L q (D * s)
            ((q ^ 2 + 2) * max (dgTreeNodeBond q width D s xi) Bout)) +
        ritzExtractCost L q (D * s) Bout) := Nat.add_assoc _ _ _
    rw [hsplit, Nat.cast_add]; linarith only [htree, hs3]
  linarith only [htotal, htree_poly, hs3_poly]

/-- **Simultaneous polynomial `n^{Õ(γ⁻²)}` cost and output-bond bound for `dgAlgorithmProgram`.**
Proves that at `w = min 1 (γ / 4)`, `etaLD = 3 w`, and `β = 1 / L²`:
- `P_cost = 3 ⌈110 ℓ² log q⌉₊ + 40 p_r + 6 p_δ + 46` satisfies
  `P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)`;
- `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`; and
- `dgAlgorithmCostBound ≤ C_cost * (L + 2)^{P_cost}` uniformly over all `L ≥ 2`, `rG`, and `δ`.

ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem dgAlgorithmCostBound_le_poly {K' γ C_r C_δ : ℝ} {q p_r p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let width := 4 * ell
    let D := softLDGenerateCount q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    let P_cost := 3 * P_B + 40 * p_r + 6 * p_δ + 46
    (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∃ C_out C_cost : ℝ, 0 < C_out ∧ 0 < C_cost ∧
        ∀ (L rG : ℕ) (δ : ℝ), 2 ≤ L → 1 ≤ rG →
          (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
          0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
          let Bop := softLDGenerateMPOBond L q w etaLD
          let Dref := dgReferenceBond K' L q rG γ (1 / 10000)
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let beta' := (1 / (L : ℝ) ^ 2) / ((L : ℝ) + (rG : ℝ) + 10)
          let s := Nat.ceil (4096 * (rG : ℝ) *
            (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
          let c := Nat.clog D s
          let delta' := dgStep3TargetCloseness δ γ L
          let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
          let Bout := dgAffineRefinementOutputBond K' L q (D * s) rG γ δ
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
            (dgAlgorithmCostBound L q width D Bop c s τ xi Bout : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ P_cost := by
  intro w etaLD S ell width D P_B P_cost
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  have hD2 : 2 ≤ D := (softLDTree_parameter_summary (L := 2) hq hw heta0).2.2.1
  have hD20 : 20 ^ 20 ≤ D := softLDTree_count_ge_pow_twenty hq hw heta0
  obtain ⟨_, C_B, hCB1, hBop_poly⟩ := softLDGenerateMPOBond_dg_le_poly hq hγ
  obtain ⟨C_s, C_τ, C_out, hCs1, hCτ1, hCout1, hstep3_poly⟩ :=
    dgTree_step3_bout_le_poly (K' := K') (γ := γ) (C_r := C_r) (C_δ := C_δ) (q := q)
      (p_r := p_r) (p_δ := p_δ) hK' hq hγ hCr hCδ
  obtain ⟨C_ref0, hCref0_pos, href0_poly⟩ := dg_reference_bond_le_rpow (K := K') (γ := γ)
    (C_r := C_r) (C_ε := 10000) (α := 1) (q := q) (p_r := p_r) (p_ε := 0)
    hK' (by omega) hγ hCr (by norm_num) zero_lt_one
  have hPcost_le := dgAlgorithmCostDegree_le (q := q) (p_r := p_r) (p_δ := p_δ) hq hγ
  let C_Ds : ℝ := (D : ℝ) * C_s
  let C_s0 : ℝ := (D : ℝ) * C_s ^ 2
  let C_xi : ℝ := 1000 * (C_r ^ 2 * C_ref0)
  obtain ⟨C_Bn, hCBn_qw, hCBn_tr⟩ : ∃ C_Bn : ℝ,
      ((q ^ width : ℕ) : ℝ) ≤ C_Bn ∧ C_Ds * (C_Ds * C_xi ^ 2 + 1) ≤ C_Bn :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_Bl, hCBl_l, hCBl_r⟩ : ∃ C_Bl : ℝ,
      C_Ds ^ 2 * C_Bn ≤ C_Bl ∧
      ((D : ℝ) * C_s0) * ((D : ℝ) * C_s0 * C_xi ^ 2 + 1) ≤ C_Bl :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_E, hCE1, hq2_C, hD_C, hCr_C, hDs_C, hD2s0_C, hBn_C, hBl_C, hτ_C, hleaf_C⟩ :
      ∃ C_E : ℝ, 1 ≤ C_E ∧ ((q ^ 2 + 2 : ℕ) : ℝ) ≤ C_E ∧ (D : ℝ) ≤ C_E ∧ C_r + 11 ≤ C_E ∧
        C_Ds ≤ C_E ∧ (D : ℝ) ^ 2 * C_s0 ≤ C_E ∧ C_Bn ≤ C_E ∧ C_Bl ≤ C_E ∧ C_τ ≤ C_E ∧
        (leafSpaceCost q width : ℝ) ≤ C_E := by
    refine ⟨max (max (max ((q ^ 2 + 2 : ℕ) : ℝ) (D : ℝ))
        (max (C_r + 11) (max C_Ds ((D : ℝ) ^ 2 * C_s0))))
      (max (max C_Bn C_Bl) (max C_τ (max (leafSpaceCost q width : ℝ) 1))), ?_⟩
    exact ⟨le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))),
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))),
      le_max_of_le_right (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))⟩
  obtain ⟨C_F, hCF1, hBn_F, hCout_F⟩ : ∃ C_F : ℝ, 1 ≤ C_F ∧ C_Bn ≤ C_F ∧ C_out ≤ C_F :=
    ⟨max C_Bn C_out, le_trans hCout1 (le_max_right _ _), le_max_left _ _, le_max_right _ _⟩
  have hCcost_pos : 0 < 12 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3 :=
    add_pos
      (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hCB1]) 3))
        (pow_pos (by linarith only [hCE1]) 40))
      (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hCE1]) 10))
        (pow_pos (by linarith only [hCF1]) 3))
  refine ⟨hPcost_le, C_out, 12 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3,
    by linarith only [hCout1], hCcost_pos, ?_⟩
  intro L rG δ hL hrG1 hrG hδ0 hδ1 hδinv Bop Dref xi beta' s c delta' τ Bout
  obtain ⟨hs_le, hτ_le, hBout_le⟩ := hstep3_poly L rG δ hL hrG1 hrG hδ0 hδ1 hδinv
  have hBop_le : (Bop : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B := hBop_poly L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
  have hL2nn : (0 : ℝ) ≤ (L : ℝ) + 2 := by linarith only [hLpos]
  have hrG_le : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
    hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
      (by linarith only [hCr]))
  have hraw0 := (href0_poly L rG (1 / 10000) hL hrG1 hrG_le (by norm_num) (by norm_num)
    (by norm_num)).2
  clear hstep3_poly hBop_poly href0_poly
  refine ⟨hBout_le, ?_⟩
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hL2R]
  obtain ⟨hbeta'0, hbeta'1, hc_le, _, _⟩ :=
    clog_add_one_mul_sub_beta_le hD20 hrG1 hbeta0 hbeta1 (dg_log_inv_beta_le' hL)
  have hD1 : 1 ≤ D := le_trans (by decide : 1 ≤ 2) hD2
  have hs2 : 2 ≤ s := by
    have h1r : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
    have h2r : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    have h3r : 0 ≤ Real.log (1 / beta') := Real.log_nonneg ((one_le_div hbeta'0).2 hbeta'1.le)
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
    have hA : 1 ≤ 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') :=
      by linarith only [h1r, h2r, h3r]
    have hceil : 4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')) ≤ (s : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrGR, hA, hceil])
  have hDs_le : ((D * s : ℕ) : ℝ) ≤ C_Ds * ((L : ℝ) + 2) ^ (p_r + 1) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg D)).trans_eq
      (by dsimp only [C_Ds]; ring)
  have hs0_le : (dgMacroSampleSize D c s 0 : ℝ) ≤ C_s0 * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
    have hnat : dgMacroSampleSize D c s 0 ≤ D * s ^ 2 := by
      dsimp only [dgMacroSampleSize]; rw [Nat.sub_zero]
      exact (merge_single_base_printed_node_bounds hD2 hs2).2.2.1
    have h1 : (dgMacroSampleSize D c s 0 : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hnat
    have hs2p := poly_pow' (a := p_r + 1) (Nat.cast_nonneg s) hs_le 2
    rw [show 2 * (p_r + 1) = 2 * p_r + 2 by ring] at hs2p
    exact h1.trans ((mul_le_mul_of_nonneg_left hs2p (Nat.cast_nonneg D)).trans_eq
      (by dsimp only [C_s0]; ring))
  have hinv_xi : 1 / xi ≤ C_xi * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
    have hexp : ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + (1 : ℝ)) = ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hexp] at hraw0
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ 1 * ((L : ℝ) + 2) ^ 1 := by
      rw [one_mul, pow_one]
      exact Real.sqrt_le_iff.mpr ⟨hL2nn, by nlinarith only [Nat.cast_nonneg (α := ℝ) L]⟩
    have heq : 1 / xi = 1000 * ((Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
      dsimp only [xi]; rw [one_div_one_div, mul_assoc]
    rw [heq]
    have h1 := poly_mul' (a := 2 * p_r + 1) (b := 1)
      (mul_nonneg (sq_nonneg C_r) hCref0_pos.le) (Real.sqrt_nonneg _) hraw0 hsq
    calc 1000 * ((Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        ≤ 1000 * (C_r ^ 2 * C_ref0 * 1 * ((L : ℝ) + 2) ^ (2 * p_r + 1 + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = C_xi * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
          rw [show 2 * p_r + 1 + 1 = 2 * p_r + 2 by ring]; dsimp only [C_xi]; ring
  have hxi0 : (0 : ℝ) ≤ 1 / xi := by dsimp only [xi]; rw [one_div_one_div]; positivity
  have hCDs0 : 0 ≤ C_Ds := mul_nonneg (Nat.cast_nonneg D) (by linarith only [hCs1])
  have hCs00 : 0 ≤ C_s0 := mul_nonneg (Nat.cast_nonneg D) (sq_nonneg C_s)
  obtain ⟨hBn1, hBn_poly, hBl_poly⟩ := dgTree_node_and_loop_bonds_le_poly hq hCDs0 hCs00 hxi0
    hDs_le hs0_le hinv_xi hCBn_qw hCBn_tr hCBl_l hCBl_r
  have hc1_le : ((c + 1 : ℕ) : ℝ) ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1) := by
    have h0 : ((c + 1 : ℕ) : ℝ) ≤ (L : ℝ) + (rG : ℝ) + 10 := by
      have hc_le' : c + 1 ≤ L + rG + 10 := hc_le
      exact_mod_cast hc_le'
    have h2 : (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ (p_r + 1) :=
      (show (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ 1 by rw [pow_one]; linarith only [hLpos]).trans
        (mul_le_mul_of_nonneg_left (pow_add_two_mono' (Nat.le_add_left 1 p_r)) (by norm_num))
    have h3 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ (p_r + 1) :=
      hrG_le.trans
        (mul_le_mul_of_nonneg_left (pow_add_two_mono' (Nat.le_succ p_r)) (by linarith only [hCr]))
    linarith only [h0, h2, h3]
  exact dgAlgorithmCostBound_assemble_poly hL hD2 hCB1 hCE1 hCF1 hq2_C hD_C hCr_C hDs_C hD2s0_C
    hBn_C hBl_C hτ_C hleaf_C hBn_F hCout_F hBn1 hc1_le hDs_le hs0_le hBn_poly hBl_poly hBop_le
    hτ_le hBout_le

end DegenerateGroundCostBounds

end TNLean.MPS.AreaLaw.ALVV
