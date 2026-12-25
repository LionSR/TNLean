/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeParameterEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes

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
- `dgAlgorithmCostBound_assemble_poly`: assembles the full polynomial declared-cost bound from the
  individual node, loop, and Step 3 bounds.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section DegenerateGroundNodeCostBounds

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
  have hBE38 : (1 : ℝ) ≤ B ^ 3 * E ^ 38 := by
      linarith only [h1B3, h1E38, mul_nonneg (sub_nonneg.2 h1B3) (sub_nonneg.2 h1E38)]
  have hBE39 : (1 : ℝ) ≤ B ^ 3 * E ^ 39 := by
      linarith only [h1B3, h1E39, mul_nonneg (sub_nonneg.2 h1B3) (sub_nonneg.2 h1E39)]
  have hDs' : (D : ℝ) * (s : ℝ) ≤ E := by simpa only [Nat.cast_mul] using hDs
  have hDs0' : (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2 := by
    simpa only [Nat.cast_mul] using hDs0
  have hD2s0' : (D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ) ≤ E ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hD2s0
  have bL := natCast_nonneg_le hL
  have bq := natCast_nonneg_le hq
  have bD := natCast_nonneg_le hD
  have bB := natCast_nonneg_le hBop
  have bs0 := natCast_nonneg_le hs0
  have bN := natCast_nonneg_le hBn
  have bM := natCast_nonneg_le hBl
  have bDs : 0 ≤ (D : ℝ) * (s : ℝ) ∧ (D : ℝ) * (s : ℝ) ≤ E := ⟨by positivity, hDs'⟩
  have bDs0 : 0 ≤ (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) ∧ _ := ⟨by positivity, hDs0'⟩
  have bD2s0 : 0 ≤ (D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ) ∧ _ := ⟨by positivity, hD2s0'⟩
  have hBw : (dgTreeWordImageBond q width D Bop c s xi : ℝ) ≤ B * E ^ 10 := by
    dsimp only [dgTreeWordImageBond]; simp only [Nat.cast_mul]
    calc (D : ℝ) * (dgMacroSampleSize D c s 0 : ℝ) *
            ((Bop : ℝ) * (dgTreeLoopBond q width D c s xi : ℝ))
        ≤ E ^ 2 * (B * E ^ 8) := (mul_nonneg_le bDs0 (mul_nonneg_le bB bM)).2
      _ = B * E ^ 10 := by ring
  have bW := natCast_nonneg_le hBw
  have hMerge : (mergeSubspacesCost L q (D * s) (D * s) (dgTreeNodeBond q width D s xi)
      (dgTreeNodeBond q width D s xi) : ℝ) ≤ 2 * B ^ 3 * E ^ 39 := by
    dsimp only [mergeSubspacesCost]; rw [max_self, max_eq_right hBn1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h16 : (D : ℝ) * (s : ℝ) * ((D : ℝ) * (s : ℝ)) * (L : ℝ) * (q : ℝ) *
        (dgTreeNodeBond q width D s xi : ℝ) ^ 2 ≤ E ^ 16 := by
      calc (D : ℝ) * (s : ℝ) * ((D : ℝ) * (s : ℝ)) * (L : ℝ) * (q : ℝ) *
              (dgTreeNodeBond q width D s xi : ℝ) ^ 2
          ≤ E * E * E * E * (E ^ 6) ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bDs bDs) bL) bq)
                (pow_nonneg_le bN 2)).2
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
          ≤ E * E * E ^ 2 * B ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bD bL) (pow_nonneg_le bq 2))
                (pow_nonneg_le bB 2)).2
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
          ≤ E * E * (E ^ 8) ^ 2 * (E ^ 2) ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bL bq) (pow_nonneg_le bM 2))
                (pow_nonneg_le bD2s0 3)).2
        _ = E ^ 24 := by ring
    have h22 : (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) *
        (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
        ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ)) ≤ E ^ 22 := by
      calc (dgMacroSampleSize D c s 0 : ℝ) * (L : ℝ) * (q : ℝ) *
              (dgTreeLoopBond q width D c s xi : ℝ) ^ 2 *
              ((D : ℝ) ^ 2 * (dgMacroSampleSize D c s 0 : ℝ))
          ≤ E ^ 2 * E * E * (E ^ 8) ^ 2 * E ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bs0 bL) bq)
                (pow_nonneg_le bM 2)) bD2s0).2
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
          ≤ E ^ 2 * E * E ^ 2 * B ^ 2 * (E ^ 8) ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bDs0 bL) (pow_nonneg_le
                bq 2)) (pow_nonneg_le bB 2)) (pow_nonneg_le bM 2)).2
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
          ≤ E * E * (E ^ 2 * (B * E ^ 10)) ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le bL bq) (pow_nonneg_le (mul_nonneg_le bDs0 bW) 3)).2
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
      _ = 7 * B ^ 3 * E ^ 39 := by rw [mul_left_comm E (7 * B ^ 3), ← pow_succ']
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
  have hEF8 : (1 : ℝ) ≤ E ^ 8 * F ^ 3 := by
      linarith only [h1F3, h1E8, mul_nonneg (sub_nonneg.2 h1E8) (sub_nonneg.2 h1F3)]
  have hEF10 : (1 : ℝ) ≤ E ^ 10 * F ^ 3 := by
      linarith only [h1F3, h1E10, mul_nonneg (sub_nonneg.2 h1E10) (sub_nonneg.2 h1F3)]
  have hq2' : (q : ℝ) ^ 2 + 2 ≤ E := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hq2
  have bL := natCast_nonneg_le hL
  have bq := natCast_nonneg_le hq
  have bd := natCast_nonneg_le hd
  have bR := natCast_nonneg_le hBref
  have bO := natCast_nonneg_le hBout
  have bq2 : 0 ≤ (q : ℝ) ^ 2 + 2 ∧ (q : ℝ) ^ 2 + 2 ≤ E := ⟨by positivity, hq2'⟩
  have hAff : (applyAffineFilterCost L q (q ^ 2 + 2) d BrefIn : ℝ) ≤ 2 * E ^ 8 * F ^ 3 := by
    dsimp only [applyAffineFilterCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (d : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 * (BrefIn : ℝ) ^ 2 ≤
        E ^ 6 * F ^ 2 := by
      calc (d : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 * (BrefIn : ℝ) ^ 2
          ≤ E * E * E ^ 2 * E ^ 2 * F ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bd bL) (pow_nonneg_le bq
                2)) (pow_nonneg_le bq2 2)) (pow_nonneg_le bR 2)).2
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
          ≤ E * E * (E * (E * F)) ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le bL bq) (pow_nonneg_le (mul_nonneg_le bd (mul_nonneg_le
                bq2 bR)) 3)).2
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
          ≤ E * E ^ 2 * F ^ 2 * E ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bL (pow_nonneg_le bq 2)) (pow_nonneg_le
                bO 2)) (pow_nonneg_le bd 3)).2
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
    have h := pow_le_mul_add_two_pow (a := 2 * p_r + 2) hxi0 hinv_xi 2
    rwa [show 2 * (2 * p_r + 2) = 4 * p_r + 4 by ring] at h
  have hBn1 : 1 ≤ dgTreeNodeBond q width D s xi :=
    (Nat.one_le_pow width q (by omega)).trans (le_max_left _ _)
  have hBn_poly : (dgTreeNodeBond q width D s xi : ℝ) ≤
      C_Bn * ((L : ℝ) + 2) ^ (6 * p_r + 6) := by
    have hdiv : ((D * s : ℕ) : ℝ) / xi ^ 2 ≤ (C_Ds * C_xi ^ 2) * ((L : ℝ) + 2) ^ (5 * p_r + 5) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := mul_le_mul_add_two_pow (a := p_r + 1) (b := 4 * p_r + 4) hCDs0 (sq_nonneg _)
        hDs hinv_xi2
      rwa [show p_r + 1 + (4 * p_r + 4) = 5 * p_r + 5 by ring] at h
    have htrim : (((D * s) * ⌈((D * s : ℕ) : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤
        (C_Ds * (C_Ds * C_xi ^ 2 + 1)) * ((L : ℝ) + 2) ^ (6 * p_r + 6) := by
      rw [Nat.cast_mul]
      have h := mul_le_mul_add_two_pow (a := p_r + 1) (b := 5 * p_r + 5) hCDs0 (Nat.cast_nonneg _)
        hDs (ceil_le_mul_add_two_pow (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hdiv)
      rwa [show p_r + 1 + (5 * p_r + 5) = 6 * p_r + 6 by ring] at h
    dsimp only [dgTreeNodeBond]; rw [Nat.cast_max]
    exact max_le
      ((le_mul_add_two_pow_of_const (Nat.cast_nonneg _) le_rfl).trans
        (mul_le_mul_of_nonneg_right hCBn_qw (pow_nonneg hL2nn _)))
      (htrim.trans (mul_le_mul_of_nonneg_right hCBn_tr (pow_nonneg hL2nn _)))
  have hBl_poly : (dgTreeLoopBond q width D c s xi : ℝ) ≤
      C_Bl * ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
    have hleft : (((D * s) * (D * s) * max 1 (dgTreeNodeBond q width D s xi) : ℕ) : ℝ) ≤
        (C_Ds ^ 2 * C_Bn) * ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
      rw [max_eq_right hBn1, Nat.cast_mul, Nat.cast_mul]
      have h1 := mul_le_mul_add_two_pow (a := p_r + 1) (b := p_r + 1) hCDs0 (Nat.cast_nonneg _)
        hDs hDs
      have h2 := mul_le_mul_add_two_pow (a := p_r + 1 + (p_r + 1)) (b := 6 * p_r + 6)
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
      have h := mul_le_mul_add_two_pow (a := 2 * p_r + 2) (b := 4 * p_r + 4)
        (mul_nonneg (Nat.cast_nonneg D) hCs00) (sq_nonneg _) hDs0_poly hinv_xi2
      rwa [show 2 * p_r + 2 + (4 * p_r + 4) = 6 * p_r + 6 by ring] at h
    have hright : (((D * dgMacroSampleSize D c s 0) *
          ⌈((D * dgMacroSampleSize D c s 0 : ℕ) : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤
        (((D : ℝ) * C_s0) * ((D : ℝ) * C_s0 * C_xi ^ 2 + 1)) *
          ((L : ℝ) + 2) ^ (8 * p_r + 8) := by
      rw [Nat.cast_mul]
      have h := mul_le_mul_add_two_pow (a := 2 * p_r + 2) (b := 6 * p_r + 6)
        (mul_nonneg (Nat.cast_nonneg D) hCs00) (Nat.cast_nonneg _)
        hDs0_poly (ceil_le_mul_add_two_pow (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hdiv)
      rwa [show 2 * p_r + 2 + (6 * p_r + 6) = 8 * p_r + 8 by ring] at h
    dsimp only [dgTreeLoopBond]; rw [Nat.cast_max]
    exact max_le
      (hleft.trans (mul_le_mul_of_nonneg_right hCBl_l (pow_nonneg hL2nn _)))
      (hright.trans (mul_le_mul_of_nonneg_right hCBl_r (pow_nonneg hL2nn _)))
  exact ⟨hBn1, hBn_poly, hBl_poly⟩

private lemma dg_exp_tree_le (a b c : ℕ) :
    3 * a + 40 * b + 40 ≤ 3 * a + 40 * b + 6 * c + 46 := by omega

private lemma dg_exp_s3_le (a b c : ℕ) :
    28 * b + 6 * c + 46 ≤ 3 * a + 40 * b + 6 * c + 46 := by omega

private lemma dg_exp_bn_le (b c : ℕ) : 6 * b + 6 ≤ 6 * b + 2 * c + 12 := by omega

private lemma dg_exp_two_le (b : ℕ) : 2 ≤ 2 * (b + 1) := by omega

private lemma dg_exp_tree_eq (a b : ℕ) : 3 * a + 40 * b + 40 = a * 3 + (b + 1) * 40 := by omega

private lemma dg_exp_s3_eq (b c : ℕ) :
    28 * b + 6 * c + 46 = (b + 1) * 10 + (6 * b + 2 * c + 12) * 3 := by omega

private lemma mul_const_pair (k a b c d : ℝ) :
    k * (a * b) * (c * d) = (k * a * c) * (b * d) := by ring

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
    have := one_le_add_two_pow L (p_r + 1); dsimp only [E]; linarith only [hCE1, this,
        mul_nonneg (sub_nonneg.2 hCE1) (sub_nonneg.2 this)]
  have hB1 : 1 ≤ B := by
    have := one_le_add_two_pow L P_B; dsimp only [B]; linarith only [hCB1, this,
        mul_nonneg (sub_nonneg.2 hCB1) (sub_nonneg.2 this)]
  have hF1 : 1 ≤ F := by
    have hpow := one_le_add_two_pow L (6 * p_r + 2 * p_δ + 12)
    dsimp only [F]; linarith only [hCF1, hpow, mul_nonneg (sub_nonneg.2 hCF1) (sub_nonneg.2 hpow)]
  have hL_E : (L : ℝ) ≤ E :=
    (show (L : ℝ) ≤ 1 * ((L : ℝ) + 2) ^ 1 by rw [one_mul, pow_one]; linarith only []).trans
      (mul_le_mul hCE1 (pow_add_two_mono (Nat.le_add_left 1 p_r)) (pow_nonneg hL2nn 1) hCE0)
  have hq2_E : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ E := le_mul_add_two_pow_of_const hCE0 hq2_C
  have hq_E : (q : ℝ) ≤ E :=
    (by exact_mod_cast (show q ≤ q ^ 2 + 2 by nlinarith only) : (q : ℝ) ≤ _).trans hq2_E
  have hD_E : (D : ℝ) ≤ E := le_mul_add_two_pow_of_const hCE0 hD_C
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
    have h1 := hτ.trans (mul_le_mul hC (pow_add_two_mono (dg_exp_two_le p_r))
      (pow_nonneg hL2nn 2) (sq_nonneg C_E))
    exact h1.trans_eq (by dsimp only [E]; rw [mul_pow, ← pow_mul, mul_comm (p_r + 1) 2])
  have hleaf_E : (leafSpaceCost q width : ℝ) ≤ E := le_mul_add_two_pow_of_const hCE0 hleaf_C
  have hBref_F : ((max (dgTreeNodeBond q width D s xi) Bout : ℕ) : ℝ) ≤ F := by
    rw [Nat.cast_max]
    exact max_le
      (hBn.trans (mul_le_mul hBn_F (pow_add_two_mono (dg_exp_bn_le p_r p_δ))
        (pow_nonneg hL2nn _) hCF0))
      (hBout.trans (mul_le_mul_of_nonneg_right hCout_F (pow_nonneg hL2nn _)))
  have hBout_F : (Bout : ℝ) ≤ F :=
    hBout.trans (mul_le_mul_of_nonneg_right hCout_F (pow_nonneg hL2nn _))
  have hE : E = C_E * ((L : ℝ) + 2) ^ (p_r + 1) := rfl
  have hB : B = C_B * ((L : ℝ) + 2) ^ P_B := rfl
  have hF : F = C_F * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) := rfl
  change (Bop : ℝ) ≤ B at hBop
  clear_value E B F
  have hnode := dgMergeNodeCost_le_mul_pow hE1 hB1 hBn1 hL_E hq_E hD_E hc1_E hDs_E hs0_E hDs0_E
    hD2s0_E hBn_E hBl_E hBop
  have htree : ((max 1 L * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) :
      ℕ) : ℝ) ≤ 12 * B ^ 3 * E ^ 40 := by
    rw [max_eq_right (by omega : 1 ≤ L), Nat.cast_mul, Nat.cast_add]
    have hleaf' : (leafSpaceCost q width : ℝ) ≤ B ^ 3 * E ^ 39 :=
      hleaf_E.trans ((le_self_pow₀ hE1 (by decide : 39 ≠ 0)).trans
        (le_mul_of_one_le_left (pow_nonneg (by linarith only [hE1]) 39) (one_le_pow₀ hB1)))
    have hmul40 : E * (12 * B ^ 3 * E ^ 39) = 12 * B ^ 3 * E ^ 40 := by
      rw [mul_left_comm E (12 * B ^ 3), ← pow_succ']
    calc (L : ℝ) * ((leafSpaceCost q width : ℝ) + (dgMergeNodeCost L q width D Bop c s xi : ℝ))
        ≤ E * (12 * B ^ 3 * E ^ 39) :=
          mul_le_mul hL_E (by linarith only [hleaf', hnode])
            (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hE1])
      _ = 12 * B ^ 3 * E ^ 40 := hmul40
  have hs3 := dgStep3Cost_le_mul_pow hE1 hF1 hL_E hq_E hq2_E hDs_E hτ_E hBref_F hBout_F
  have htree_poly : 12 * B ^ 3 * E ^ 40 ≤
      (12 * C_B ^ 3 * C_E ^ 40) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
    have heq : 12 * B ^ 3 * E ^ 40 =
        (12 * C_B ^ 3 * C_E ^ 40) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 40) := by
      rw [hB, hE, mul_pow, mul_pow, ← pow_mul, ← pow_mul, dg_exp_tree_eq P_B p_r, pow_add]
      exact mul_const_pair 12 _ _ _ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_add_two_mono (dg_exp_tree_le P_B p_r p_δ))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCB0 3)) (pow_nonneg hCE0 40))
  have hs3_poly : 6 * E ^ 10 * F ^ 3 ≤
      (6 * C_E ^ 10 * C_F ^ 3) * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
    have heq : 6 * E ^ 10 * F ^ 3 =
        (6 * C_E ^ 10 * C_F ^ 3) * ((L : ℝ) + 2) ^ (28 * p_r + 6 * p_δ + 46) := by
      rw [hE, hF, mul_pow, mul_pow, ← pow_mul, ← pow_mul, dg_exp_s3_eq p_r p_δ, pow_add]
      exact mul_const_pair 6 _ _ _ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_add_two_mono (dg_exp_s3_le P_B p_r p_δ))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCE0 10)) (pow_nonneg hCF0 3))
  have htotal : (dgAlgorithmCostBound L q width D Bop c s τ xi Bout : ℝ) ≤
      12 * B ^ 3 * E ^ 40 + 6 * E ^ 10 * F ^ 3 := by
    rw [dgAlgorithmCostBound, add_assoc, Nat.cast_add]
    exact add_le_add htree hs3
  exact (htotal.trans (add_le_add htree_poly hs3_poly)).trans_eq (add_mul _ _ _).symm

end DegenerateGroundNodeCostBounds

end TNLean.MPS.AreaLaw.ALVV
