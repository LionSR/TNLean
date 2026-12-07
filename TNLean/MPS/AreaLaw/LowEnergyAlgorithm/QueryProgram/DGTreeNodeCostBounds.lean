/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeParameterEnvelopes

/-!
# Node-level and Step 3 polynomial cost envelopes for `dgAlgorithmProgram`

This module provides the abstract algebraic polynomial envelopes used by `DGTreeCostBounds` to
bound the declared query cost `dgAlgorithmCostBound`:

- `dgMergeNodeCost_le_mul_pow`: elementary envelope `dgMergeNodeCost ≤ 11 * B³ * E³⁹` whenever
  `Bop ≤ B` and the node dimensions and bonds satisfy `≤ E^k`.
- `dgStep3Cost_le_mul_pow`: elementary envelope `≤ 6 * E¹⁰ * F³` for the Step 3 affine
  filter-and-trim loop plus Ritz extraction.
- `dgTree_node_and_loop_bonds_le_poly`: derives the polynomial bond envelopes
  `dgTreeNodeBond ≤ C_Bn * (L + 2)^{6 p_r + 6}` and
  `dgTreeLoopBond ≤ C_Bl * (L + 2)^{8 p_r + 8}` from the sampling and reference-bond envelopes.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section DegenerateGroundNodeCostBounds

private lemma one_le_add_two_pow_n (L k : ℕ) : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ k :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])

private lemma poly_of_const_n {L a : ℕ} {x C : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ C * ((L : ℝ) + 2) ^ a :=
  hx.trans (le_mul_of_one_le_right hC (one_le_add_two_pow_n L a))

private lemma poly_mul_n {L a b : ℕ} {x y Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hy : 0 ≤ y)
    (hx : x ≤ Cx * ((L : ℝ) + 2) ^ a) (hyb : y ≤ Cy * ((L : ℝ) + 2) ^ b) :
    x * y ≤ (Cx * Cy) * ((L : ℝ) + 2) ^ (a + b) :=
  (mul_le_mul hx hyb hy (mul_nonneg hCx (by positivity))).trans_eq (by rw [pow_add]; ring)

private lemma poly_pow_n {L a : ℕ} {x C : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ C * ((L : ℝ) + 2) ^ a)
    (k : ℕ) : x ^ k ≤ C ^ k * ((L : ℝ) + 2) ^ (k * a) := by
  calc x ^ k ≤ (C * ((L : ℝ) + 2) ^ a) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = C ^ k * ((L : ℝ) + 2) ^ (k * a) := by rw [mul_pow, ← pow_mul, mul_comm a k]

private lemma poly_ceil_n {L a : ℕ} {x C : ℝ} (hx : 0 ≤ x) (h : x ≤ C * ((L : ℝ) + 2) ^ a) :
    ((⌈x⌉₊ : ℕ) : ℝ) ≤ (C + 1) * ((L : ℝ) + 2) ^ a := by
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ a := one_le_add_two_pow_n L a
  linarith only [h1, h, h2]

/-- **Abstract polynomial-degree envelope for one factor-`D` internal merge-tree node.**
Whenever `Bop ≤ B` (`B ≥ 1`) and `E ≥ 1` dominates the node dimensions and MPS bonds at their
respective powers (`L, q, D, c + 1, D * s ≤ E`, `s0, D * s0, D² * s0 ≤ E²`, `Bnode ≤ E⁶`,
`Bloop ≤ E⁸`), we have `dgMergeNodeCost ≤ 11 * B³ * E³⁹`. Supporting ALVV, arXiv:1602.08828v2,
Theorem `t:alg1`. -/
theorem dgMergeNodeCost_le_mul_pow {L q width D Bop c s : ℕ} {xi E B : ℝ}
    (hE : 1 ≤ E) (hB : 1 ≤ B) (hBn1 : 1 ≤ dgTreeNodeBond q width D s xi)
    (hL : (L : ℝ) ≤ E) (hq : (q : ℝ) ≤ E) (hD : (D : ℝ) ≤ E)
    (hc1 : ((c + 1 : ℕ) : ℝ) ≤ E) (hDs : ((D * s : ℕ) : ℝ) ≤ E)
    (hs0 : (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2)
    (hDs0 : ((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤ E ^ 2)
    (hD2s0 : ((D ^ 2 * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤ E ^ 2)
    (hBn : (dgTreeNodeBond q width D s xi : ℝ) ≤ E ^ 6)
    (hBl : (dgTreeLoopBond q width D c s xi : ℝ) ≤ E ^ 8)
    (hBop : (Bop : ℝ) ≤ B) :
    (dgMergeNodeCost L q width D Bop c s xi : ℝ) ≤ 11 * B ^ 3 * E ^ 39 := by
  have h1B3 : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ hB
  have hB23 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by decide)
  have h1E38 : (1 : ℝ) ≤ E ^ 38 := one_le_pow₀ hE
  have h1E39 : (1 : ℝ) ≤ E ^ 39 := one_le_pow₀ hE
  have hBE38 : (1 : ℝ) ≤ B ^ 3 * E ^ 38 := by nlinarith only [h1B3, h1E38]
  have hBE39 : (1 : ℝ) ≤ B ^ 3 * E ^ 39 := by nlinarith only [h1B3, h1E39]
  have hDs' : (D : ℝ) * (s : ℝ) ≤ E := by simpa only [Nat.cast_mul] using hDs
  have hDs0' : (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2 := by
    simpa only [Nat.cast_mul] using hDs0
  have hD2s0' : (D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hD2s0
  have hBw : (dgTreeWordImageBond q width D Bop c s xi : ℝ) ≤ B * E ^ 10 := by
    dsimp only [dgTreeWordImageBond]; simp only [Nat.cast_mul]
    calc (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) *
            ((Bop : ℝ) * (dgTreeLoopBond q width D c s xi : ℝ))
        ≤ E ^ 2 * (B * E ^ 8) := by gcongr
      _ = B * E ^ 10 := by ring
  have hMerge : (mergeSubspacesCost L q (D * s) (D * s) (dgTreeNodeBond q width D s xi)
      (dgTreeNodeBond q width D s xi) : ℝ) ≤ 2 * B ^ 3 * E ^ 39 := by
    dsimp only [mergeSubspacesCost]; rw [max_self, max_eq_right hBn1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h16 : (D : ℝ) * (s : ℝ) * ((D : ℝ) * (s : ℝ)) * (L : ℝ) * (q : ℝ) *
        (dgTreeNodeBond q width D s xi : ℝ) ^ 2 ≤ E ^ 16 := by
      calc (D : ℝ) * (s : ℝ) * ((D : ℝ) * (s : ℝ)) * (L : ℝ) * (q : ℝ) *
              (dgTreeNodeBond q width D s xi : ℝ) ^ 2
          ≤ E * E * E * E * (E ^ 6) ^ 2 := by gcongr
        _ = E ^ 16 := by ring
    have h16' : E ^ 16 ≤ B ^ 3 * E ^ 39 :=
      (pow_le_pow_right₀ hE (by decide : 16 ≤ 39)).trans
        (le_mul_of_one_le_left (by positivity) h1B3)
    linarith only [h16, h16', hBE39]
  have hGen : (generateMPOCost L q D Bop : ℝ) ≤ 2 * B ^ 3 * E ^ 39 := by
    dsimp only [generateMPOCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h4 : (D : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2 ≤ B ^ 2 * E ^ 4 := by
      calc (D : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2
          ≤ E * E * E ^ 2 * B ^ 2 := by gcongr
        _ = B ^ 2 * E ^ 4 := by ring
    have h4' : B ^ 2 * E ^ 4 ≤ B ^ 3 * E ^ 39 :=
      mul_le_mul hB23 (pow_le_pow_right₀ hE (by decide : 4 ≤ 39)) (by positivity) (by positivity)
    linarith only [h4, h4', hBE39]
  have hSamp : (sampleSubspaceCost L q (D ^ 2 * dgMacroSampleSize D c s 0)
      (dgTreeLoopBond q width D c s xi) (dgMacroSampleSize D c s 0) : ℝ) ≤
      3 * B ^ 3 * E ^ 38 := by
    dsimp only [sampleSubspaceCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h24 : (L : ℝ) * (q : ℝ) * (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
        ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ)) ^ 3 ≤ E ^ 24 := by
      calc (L : ℝ) * (q : ℝ) * (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
              ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ)) ^ 3
          ≤ E * E * (E ^ 8) ^ 2 * (E ^ 2) ^ 3 := by gcongr
        _ = E ^ 24 := by ring
    have h22 : (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) *
        (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
        ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ)) ≤ E ^ 22 := by
      calc (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) *
              (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
              ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ))
          ≤ E ^ 2 * E * E * (E ^ 8) ^ 2 * E ^ 2 := by gcongr
        _ = E ^ 22 := by ring
    have h24' : E ^ 24 ≤ B ^ 3 * E ^ 38 :=
      (pow_le_pow_right₀ hE (by decide : 24 ≤ 38)).trans
        (le_mul_of_one_le_left (by positivity) h1B3)
    have h22' : E ^ 22 ≤ B ^ 3 * E ^ 38 :=
      (pow_le_pow_right₀ hE (by decide : 22 ≤ 38)).trans
        (le_mul_of_one_le_left (by positivity) h1B3)
    linarith only [h24, h22, h24', h22', hBE38]
  have hWord : (applyWordFamilyCost L q D Bop 1 (dgMacroSampleSize D c s 0)
      (dgTreeLoopBond q width D c s xi) : ℝ) ≤ 2 * B ^ 3 * E ^ 38 := by
    dsimp only [applyWordFamilyCost]
    simp only [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h21 : (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 *
        (Bop : ℝ) ^ 2 * (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 ≤ B ^ 2 * E ^ 21 := by
      calc (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 *
              (Bop : ℝ) ^ 2 * (dgTreeLoopBond q width D c s xi : ℝ) ^ 2
          ≤ E ^ 2 * E * E ^ 2 * B ^ 2 * (E ^ 8) ^ 2 := by gcongr
        _ = B ^ 2 * E ^ 21 := by ring
    have h21' : B ^ 2 * E ^ 21 ≤ B ^ 3 * E ^ 38 :=
      mul_le_mul hB23 (pow_le_pow_right₀ hE (by decide : 21 ≤ 38)) (by positivity) (by positivity)
    linarith only [h21, h21', hBE38]
  have hTrim : (collectiveTrimCost L q (D * dgMacroSampleSize D c s 0)
      (dgTreeWordImageBond q width D Bop c s xi) : ℝ) ≤ 2 * B ^ 3 * E ^ 38 := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h38 : (L : ℝ) * (q : ℝ) *
        ((D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) *
          (dgTreeWordImageBond q width D Bop c s xi : ℝ)) ^ 3 ≤ B ^ 3 * E ^ 38 := by
      calc (L : ℝ) * (q : ℝ) *
              ((D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) *
                (dgTreeWordImageBond q width D Bop c s xi : ℝ)) ^ 3
          ≤ E * E * (E ^ 2 * (B * E ^ 10)) ^ 3 := by gcongr
        _ = B ^ 3 * E ^ 38 := by ring
    linarith only [h38, hBE38]
  have hLoop : (((c + 1) * dgMacroStepCost L q width D Bop c s xi : ℕ) : ℝ) ≤
      7 * B ^ 3 * E ^ 39 := by
    rw [Nat.cast_mul]
    have hms : (dgMacroStepCost L q width D Bop c s xi : ℝ) ≤ 7 * B ^ 3 * E ^ 38 := by
      dsimp only [dgMacroStepCost]; simp only [Nat.cast_add]; linarith only [hSamp, hWord, hTrim]
    calc ((c + 1 : ℕ) : ℝ) * (dgMacroStepCost L q width D Bop c s xi : ℝ)
        ≤ E * (7 * B ^ 3 * E ^ 38) :=
          mul_le_mul hc1 hms (Nat.cast_nonneg _) (by linarith only [hE])
      _ = 7 * B ^ 3 * E ^ 39 := by ring
  dsimp only [dgMergeNodeCost]
  simp only [Nat.cast_add]
  linarith only [hMerge, hGen, hLoop]

/-- **Abstract polynomial-degree envelope for Step 3 affine filter-and-trim plus Ritz extraction.**
Whenever `1 ≤ E`, `1 ≤ F`, `L, q, q² + 2, d ≤ E`, `τ ≤ E²`, and `BrefIn, Bout ≤ F`, the Step 3
declared cost is at most `6 * E¹⁰ * F³`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dgStep3Cost_le_mul_pow {L q d BrefIn Bout τ : ℕ} {E F : ℝ}
    (hE : 1 ≤ E) (hF : 1 ≤ F)
    (hL : (L : ℝ) ≤ E) (hq : (q : ℝ) ≤ E) (hq2 : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ E)
    (hd : (d : ℝ) ≤ E) (hτ : (τ : ℝ) ≤ E ^ 2)
    (hBref : (BrefIn : ℝ) ≤ F) (hBout : (Bout : ℝ) ≤ F) :
    ((τ * (applyAffineFilterCost L q (q ^ 2 + 2) d BrefIn +
        collectiveTrimCost L q d ((q ^ 2 + 2) * BrefIn)) +
      ritzExtractCost L q d Bout : ℕ) : ℝ) ≤ 6 * E ^ 10 * F ^ 3 := by
  have h1F3 : (1 : ℝ) ≤ F ^ 3 := one_le_pow₀ hF
  have hF23 : F ^ 2 ≤ F ^ 3 := pow_le_pow_right₀ hF (by decide)
  have h1E8 : (1 : ℝ) ≤ E ^ 8 := one_le_pow₀ hE
  have h1E10 : (1 : ℝ) ≤ E ^ 10 := one_le_pow₀ hE
  have hEF8 : (1 : ℝ) ≤ E ^ 8 * F ^ 3 := by nlinarith only [h1E8, h1F3]
  have hEF10 : (1 : ℝ) ≤ E ^ 10 * F ^ 3 := by nlinarith only [h1E10, h1F3]
  have hq2' : (q : ℝ) ^ 2 + 2 ≤ E := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hq2
  have hAff : (applyAffineFilterCost L q (q ^ 2 + 2) d BrefIn : ℝ) ≤ 2 * E ^ 8 * F ^ 3 := by
    dsimp only [applyAffineFilterCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (d : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 * (BrefIn : ℝ) ^ 2 ≤
        E ^ 6 * F ^ 2 := by
      calc (d : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 * (BrefIn : ℝ) ^ 2
          ≤ E * E * E ^ 2 * E ^ 2 * F ^ 2 := by gcongr
        _ = E ^ 6 * F ^ 2 := by ring
    have h2 : E ^ 6 * F ^ 2 ≤ E ^ 8 * F ^ 3 :=
      mul_le_mul (pow_le_pow_right₀ hE (by decide : 6 ≤ 8)) hF23 (by positivity) (by positivity)
    linarith only [h1, h2, hEF8]
  have hTrim : (collectiveTrimCost L q d ((q ^ 2 + 2) * BrefIn) : ℝ) ≤ 2 * E ^ 8 * F ^ 3 := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (L : ℝ) * (q : ℝ) * ((d : ℝ) * (((q : ℝ) ^ 2 + 2) * (BrefIn : ℝ))) ^ 3 ≤
        E ^ 8 * F ^ 3 := by
      calc (L : ℝ) * (q : ℝ) * ((d : ℝ) * (((q : ℝ) ^ 2 + 2) * (BrefIn : ℝ))) ^ 3
          ≤ E * E * (E * (E * F)) ^ 3 := by gcongr
        _ = E ^ 8 * F ^ 3 := by ring
    linarith only [h1, hEF8]
  have hLoop : ((τ * (applyAffineFilterCost L q (q ^ 2 + 2) d BrefIn +
      collectiveTrimCost L q d ((q ^ 2 + 2) * BrefIn)) : ℕ) : ℝ) ≤ 4 * E ^ 10 * F ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_add]
    calc (τ : ℝ) * ((applyAffineFilterCost L q (q ^ 2 + 2) d BrefIn : ℝ) +
            (collectiveTrimCost L q d ((q ^ 2 + 2) * BrefIn) : ℝ))
        ≤ E ^ 2 * (4 * E ^ 8 * F ^ 3) :=
          mul_le_mul hτ (by linarith only [hAff, hTrim]) (by positivity) (by positivity)
      _ = 4 * E ^ 10 * F ^ 3 := by ring
  have hRitz : (ritzExtractCost L q d Bout : ℝ) ≤ 2 * E ^ 10 * F ^ 3 := by
    dsimp only [ritzExtractCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h1 : (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (d : ℝ) ^ 3 ≤ E ^ 6 * F ^ 2 := by
      calc (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (d : ℝ) ^ 3
          ≤ E * E ^ 2 * F ^ 2 * E ^ 3 := by gcongr
        _ = E ^ 6 * F ^ 2 := by ring
    have h1' : E ^ 6 * F ^ 2 ≤ E ^ 10 * F ^ 3 :=
      mul_le_mul (pow_le_pow_right₀ hE (by decide : 6 ≤ 10)) hF23 (by positivity) (by positivity)
    linarith only [h1, h1', hEF10]
  rw [Nat.cast_add]
  linarith only [hLoop, hRitz]

/-- **Polynomial MPS bond envelopes for `dgTreeNodeBond` and `dgTreeLoopBond`.**
Derives `1 ≤ dgTreeNodeBond`, `dgTreeNodeBond ≤ C_Bn * (L + 2)^{6 p_r + 6}`, and
`dgTreeLoopBond ≤ C_Bl * (L + 2)^{8 p_r + 8}` from the sampling and trimming-radius bounds.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dgTree_node_and_loop_bonds_le_poly {L q width D c s p_r : ℕ}
    {xi C_Ds C_s0 C_xi C_Bn C_Bl : ℝ}
    (hq : 2 ≤ q) (hCDs0 : 0 ≤ C_Ds) (hCs00 : 0 ≤ C_s0)
    (hxi0 : 0 ≤ 1 / xi) (hDs : ((D * s : ℕ) : ℝ) ≤ C_Ds * ((L : ℝ) + 2) ^ (p_r + 1))
    (hs0 : (dgMacroSampleSize D c s 0 : ℝ) ≤ C_s0 * ((L : ℝ) + 2) ^ (2 * p_r + 2))
    (hinv_xi : 1 / xi ≤ C_xi * ((L : ℝ) + 2) ^ (2 * p_r + 2))
    (hCBn_qw : ((q ^ width : ℕ) : ℝ) ≤ C_Bn) (hCBn_tr : C_Ds * (C_Ds * C_xi ^ 2 + 1) ≤ C_Bn)
    (hCBl_l : C_Ds ^ 2 * C_Bn ≤ C_Bl)
    (hCBl_r : ((D : ℝ) * C_s0) * ((D : ℝ) * C_s0 * C_xi ^ 2 + 1) ≤ C_Bl) :
    1 ≤ dgTreeNodeBond q width D s xi ∧
      (dgTreeNodeBond q width D s xi : ℝ) ≤ C_Bn * ((L : ℝ) + 2) ^ (6 * p_r + 6) ∧
      (dgTreeLoopBond q width D c s xi : ℝ) ≤ C_Bl * ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
  have hL2nn : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
  have hinv_xi2 : (1 / xi) ^ 2 ≤ C_xi ^ 2 * ((L : ℝ) + 2) ^ (4 * p_r + 4) := by
    have h := poly_pow_n (a := 2 * p_r + 2) hxi0 hinv_xi 2
    rwa [show 2 * (2 * p_r + 2) = 4 * p_r + 4 by ring] at h
  have hBn1 : 1 ≤ dgTreeNodeBond q width D s xi :=
    (Nat.one_le_pow width q (by omega)).trans (le_max_left _ _)
  have hBn_poly : (dgTreeNodeBond q width D s xi : ℝ) ≤
      C_Bn * ((L : ℝ) + 2) ^ (6 * p_r + 6) := by
    have hdiv : ((D * s : ℕ) : ℝ) / xi ^ 2 ≤ (C_Ds * C_xi ^ 2) * ((L : ℝ) + 2) ^ (5 * p_r + 5) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := poly_mul_n (a := p_r + 1) (b := 4 * p_r + 4) hCDs0 (sq_nonneg _) hDs hinv_xi2
      rwa [show p_r + 1 + (4 * p_r + 4) = 5 * p_r + 5 by ring] at h
    have htrim : (((D * s) * ⌈((D * s : ℕ) : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤
        (C_Ds * (C_Ds * C_xi ^ 2 + 1)) * ((L : ℝ) + 2) ^ (6 * p_r + 6) := by
      rw [Nat.cast_mul]
      have h := poly_mul_n (a := p_r + 1) (b := 5 * p_r + 5) hCDs0 (Nat.cast_nonneg _)
        hDs (poly_ceil_n (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hdiv)
      rwa [show p_r + 1 + (5 * p_r + 5) = 6 * p_r + 6 by ring] at h
    dsimp only [dgTreeNodeBond]; rw [Nat.cast_max]
    exact max_le
      ((poly_of_const_n (Nat.cast_nonneg _) le_rfl).trans
        (mul_le_mul_of_nonneg_right hCBn_qw (pow_nonneg hL2nn _)))
      (htrim.trans (mul_le_mul_of_nonneg_right hCBn_tr (pow_nonneg hL2nn _)))
  have hBl_poly : (dgTreeLoopBond q width D c s xi : ℝ) ≤
      C_Bl * ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
    have hleft : (((D * s) * (D * s) * max 1 (dgTreeNodeBond q width D s xi) : ℕ) : ℝ) ≤
        (C_Ds ^ 2 * C_Bn) * ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
      rw [max_eq_right hBn1, Nat.cast_mul, Nat.cast_mul]
      have h1 := poly_mul_n (a := p_r + 1) (b := p_r + 1) hCDs0 (Nat.cast_nonneg _) hDs hDs
      have h2 := poly_mul_n (a := p_r + 1 + (p_r + 1)) (b := 6 * p_r + 6)
        (mul_nonneg hCDs0 hCDs0) (Nat.cast_nonneg _) h1 hBn_poly
      exact h2.trans_eq (by
        rw [show p_r + 1 + (p_r + 1) + (6 * p_r + 6) = 8 * p_r + 8 by ring]; ring)
    have hDs0_poly : ((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) ≤
        ((D : ℝ) * C_s0) * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hs0 (Nat.cast_nonneg D)).trans_eq (by ring)
    have hdiv : ((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) / xi ^ 2 ≤
        ((D : ℝ) * C_s0 * C_xi ^ 2) * ((L : ℝ) + 2) ^ (6 * p_r + 6) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := poly_mul_n (a := 2 * p_r + 2) (b := 4 * p_r + 4)
        (mul_nonneg (Nat.cast_nonneg D) hCs00) (sq_nonneg _) hDs0_poly hinv_xi2
      rwa [show 2 * p_r + 2 + (4 * p_r + 4) = 6 * p_r + 6 by ring] at h
    have hright : (((D * dgMacroSampleSize D c s 0) *
          ⌈((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤
        (((D : ℝ) * C_s0) * ((D : ℝ) * C_s0 * C_xi ^ 2 + 1)) *
          ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
      rw [Nat.cast_mul]
      have h := poly_mul_n (a := 2 * p_r + 2) (b := 6 * p_r + 6)
        (mul_nonneg (Nat.cast_nonneg D) hCs00) (Nat.cast_nonneg _)
        hDs0_poly (poly_ceil_n (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hdiv)
      rwa [show 2 * p_r + 2 + (6 * p_r + 6) = 8 * p_r + 8 by ring] at h
    dsimp only [dgTreeLoopBond]; rw [Nat.cast_max]
    exact max_le
      (hleft.trans (mul_le_mul_of_nonneg_right hCBl_l (pow_nonneg hL2nn _)))
      (hright.trans (mul_le_mul_of_nonneg_right hCBl_r (pow_nonneg hL2nn _)))
  exact ⟨hBn1, hBn_poly, hBl_poly⟩

end DegenerateGroundNodeCostBounds

end TNLean.MPS.AreaLaw.ALVV
