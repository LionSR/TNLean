/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgramSpec
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability

/-!
# Universal-degree polynomial query-complexity theorem for unique frustration-free ground states

This module combines the valid-oracle specification `FFTreeProgramSpec` with the universal-degree
declared-cost bounds `FFTreeCostBounds` to establish the headline ALVV Theorem `t:unique`
statements in the CSLib `FreeM` query-program framework:

- `unit_overlap_of_isCloseTo_span_singleton`: translates one-dimensional subspace closeness
  `IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ)` between unit vectors `z` and `Γ` into the fidelity overlap
  bound `1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖`.
- `exists_ffAlgorithmProgram_success_poly_cost`: at fixed `q ≥ 2`, spectral gap `γ > 0`, and
  polynomial inverse precision `1 / δ ≤ C_δ (L + 1)^{p_δ}`, supplies constants
  `C_out, C_tr, C_cost > 0` independent of `(L, Φ, Γ, δ, o)` such that for every chain length
  `L ≥ 2`, there exist oracle-independent merge-tree and full query programs `progTree` and `prog`
  linked by `∃ step3, ∀ U, prog U = progTree U >>= step3` such that for **every valid oracle `o`**:
  1. `ForallQueries o ALVVQuery.IsBondBounded` holds for both `progTree U` and `prog U` at every
     sample `U`;
  2. `FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)`;
  3. `progTree U` has universal-degree declared cost `≤ C_tr * (L + 2)^6`;
  4. `prog U` has universal `(q, γ)`-independent declared cost `≤ C_cost * (L + 2)^{6 p_δ + 18}`
     and output MPS bond `Bout ≤ C_out * (L + 2)^{2 p_δ + 6}`;
  5. on a Borel event `Good` of probability strictly greater than `1 - 1 / L`, the merge-tree root
     subspace `nativeFullIntervalSpace L q (FreeM.eval o (progTree U))` is `3 / 200`-close to
     `ℂ ∙ Γ`, and `z := FreeM.eval o (prog U) 0` is a unit open-MPS of bond `≤ Bout` with overlap
     `1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖`, mutual `δ / 2`-closeness to `ℂ ∙ Γ`, and energy at most `δ`.
- `exists_ffAlgorithmProgram_honest_success_poly_cost`: direct specialization to
  `ALVVQuery.honestOracle`.

**Scope restriction (cost model):** bounds are on the declared textbook polynomial oracle cost
`FreeM.cost o ALVVQuery.queryCost` in exact arithmetic rather than bit-level running time; see
`docs/paper-gaps/alvv16_cost_model.tex` and `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisff` (lines 1580–1609) and Theorem `t:unique`
(lines 1829–1855).
-/

open Cslib
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section HeadlineFFTheorems

/-- **Fidelity overlap from one-dimensional subspace closeness.**
If unit vectors `z` and `Γ` satisfy `IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ)` with `0 ≤ δ`, then
`1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem unit_overlap_of_isCloseTo_span_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {z Γ : E} {δ : ℝ}
    (hz : ‖z‖ = 1) (hΓ : ‖Γ‖ = 1) (hδ0 : 0 ≤ δ)
    (hclose : Submodule.IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ)) :
    1 - δ ≤ ‖inner ℂ z Γ‖ := by
  have hzz : inner ℂ z z = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hz]; norm_num
  have horth : Γ - inner ℂ z Γ • z ∈ (ℂ ∙ z)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, hzz, mul_one]
    ring
  have hproj_mem : (ℂ ∙ z).starProjection (inner ℂ z Γ • z) = inner ℂ z Γ • z :=
    (ℂ ∙ z).starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
  have hproj_orth : (ℂ ∙ z).starProjection (Γ - inner ℂ z Γ • z) = 0 :=
    (ℂ ∙ z).starProjection_apply_eq_zero_iff.mpr horth
  have hproj : (ℂ ∙ z).starProjection Γ = inner ℂ z Γ • z := by
    have hdecomp : Γ = inner ℂ z Γ • z + (Γ - inner ℂ z Γ • z) := by abel
    conv_lhs => rw [hdecomp]
    rw [map_add, hproj_mem, hproj_orth, add_zero]
  have hsq : (1 - δ / 2) * ‖Γ‖ ^ 2 ≤ ‖(ℂ ∙ z).starProjection Γ‖ ^ 2 :=
    Submodule.isCloseTo_iff.mp hclose Γ (Submodule.mem_span_singleton_self Γ)
  rw [hΓ, hproj, norm_smul, hz, mul_one, one_pow, mul_one] at hsq
  have hcs : ‖inner ℂ z Γ‖ ≤ 1 := by
    simpa only [hz, hΓ, mul_one] using norm_inner_le_norm (𝕜 := ℂ) z Γ
  have hnn : 0 ≤ ‖inner ℂ z Γ‖ := norm_nonneg _
  nlinarith only [hsq, hcs, hnn, hδ0]

/-- **Headline Theorem `t:unique` in the CSLib `FreeM` query model (valid-oracle form).**
At fixed local dimension `q ≥ 2`, spectral gap `γ > 0`, and polynomial inverse precision
`1 / δ ≤ C_δ (L + 1)^{p_δ}`, supplies constants `C_out, C_tr, C_cost > 0` independent of
`(L, Φ, Γ, δ, o)` such that for every chain length `L ≥ 2`, every frustration-free
nearest-neighbour interaction `0 ≤ hᵢ ≤ 1` with unique normalized ground state `Γ` and gap `γ`,
there exist oracle-independent query programs `progTree` and `prog` linked by
`∃ step3, ∀ U, prog U = progTree U >>= step3` such that for **every valid oracle `o`**:
- unconditional MPS/MPO bond certification `ForallQueries o ALVVQuery.IsBondBounded` for both
  `progTree U` and `prog U`;
- unconditional query count and universal `(q, γ)`-independent declared cost bounds:
  merge-tree cost `≤ C_tr * (L + 2)^6` and full algorithm cost `≤ C_cost * (L + 2)^{6 p_δ + 18}`;
- certified output open-MPS bond `Bout ≤ C_out * (L + 2)^{2 p_δ + 6}`; and
- a Borel event `Good` of probability strictly greater than `1 - 1 / L` on which
  `nativeFullIntervalSpace L q (FreeM.eval o (progTree U))` is `3 / 200`-close to `ℂ ∙ Γ`, and
  `z := FreeM.eval o (prog U) 0` is a unit open-MPS of bond `≤ Bout` with overlap
  `1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖`, mutual `δ / 2`-closeness to `ℂ ∙ Γ`, and energy at most `δ`.

ALVV, arXiv:1602.08828v2, Theorem `t:aisff` (lines 1580–1609) and Theorem `t:unique`
(lines 1829–1855). -/
theorem exists_ffAlgorithmProgram_success_poly_cost
    (q p_δ : ℕ) (γ C_δ : ℝ)
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) :
    ∃ (C_out C_tr C_cost : ℝ),
      0 < C_out ∧ 0 < C_tr ∧ 0 < C_cost ∧
      ∀ (L : ℕ) (_hL : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
        ‖Γ‖ = 1 →
        Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
          Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
        ∀ (δ : ℝ), 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        ∃ (Bout : ℕ)
          (progTree : IntervalSamplingChoices L q →
            ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q))))
          (prog : IntervalSamplingChoices L q →
            ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (2 * p_δ + 6) ∧
          (∃ step3 :
              Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q)) →
                ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)),
            ∀ U, prog U = progTree U >>= step3) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (progTree U)) ∧
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
            (∀ U, ((FreeM.cost o ALVVQuery.queryCost (progTree U) : ℕ) : ℝ) ≤
              C_tr * ((L : ℝ) + 2) ^ 6) ∧
            (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ (6 * p_δ + 18)) ∧
            ∃ Good : Set (IntervalSamplingChoices L q),
              MeasurableSet Good ∧
              intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
              1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
              1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
              ∀ U ∈ Good,
                Submodule.IsCloseTo (3 / 200 : ℝ)
                  (nativeFullIntervalSpace L q (FreeM.eval o (progTree U))) (ℂ ∙ Γ) ∧
                let z := FreeM.eval o (prog U) 0
                ‖z‖ = 1 ∧
                IsOpenMPS L q Bout (fun x ↦ z x) ∧
                1 - δ ≤ ‖inner ℂ z Γ‖ ∧
                Submodule.IsCloseTo (δ / 2) (ℂ ∙ Γ) (ℂ ∙ z) ∧
                Submodule.IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ) ∧
                (inner ℂ z (Matrix.toEuclideanLin Φ.hamiltonian z)).re ≤ δ := by
  obtain ⟨K, hK, hspec⟩ := exists_ffAlgorithmProgram_valid_oracle_spec
  obtain ⟨C_out, C_tr, C_cost, hCout, hCtr, hCcost, hcostBound⟩ :=
    ffAlgorithmCostBound_le_poly (K' := K) (γ := γ) (C_δ := C_δ) (q := q) (p_δ := p_δ)
      hK hq hγ hCδ
  refine ⟨C_out, C_tr, C_cost, hCout, hCtr, hCcost, ?_⟩
  intro L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδ_hi
  have hΓ0 : Γ ≠ 0 := by intro h; rw [h, norm_zero] at hΓ1; norm_num at hΓ1
  have hbeta0 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : 1 / (L : ℝ) ^ 2 < 1 := by
    have hL2 : (1 : ℝ) < (L : ℝ) ^ 2 := by exact_mod_cast (show 1 < L ^ 2 by nlinarith only [hL])
    exact (div_lt_one (by positivity)).mpr hL2
  obtain ⟨hwidth, _, hall⟩ := hspec K le_rfl L q hL hq Φ h0 h1 γ hγ Γ hΓ0 hΓ huniq hgap
    (1 / (L : ℝ) ^ 2) δ hbeta0 hbeta1 hδ hδ1
  obtain ⟨hBout_le, hTree_le, hCost_le⟩ := hcostBound L δ hL hδ hδ1 hδ_hi
  let ell := ffHalfScaleEll q γ
  let width := 4 * ell
  let D := ffHalfScaleCount q γ
  let Bop := ffHalfScaleMPOBond q γ
  let Dref := dgReferenceBond K L q 1 γ (1 / 10000)
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let count := D ^ power * s
  let delta' := dgStep3TargetCloseness δ γ L
  let A := affineFilterScale L γ
  let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
  let xiR := dgAffineRefinementTrimRadius K L q 1 γ δ
  let Bout := dgAffineRefinementOutputBond K L q count 1 γ δ
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let step3 :
      Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q)) →
        ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) := fun S₀ ↦ do
    let R ← ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count
      (max (ldTreeNodeBond q width count xi) Bout) xiR S₀ τ
    FreeM.lift (ALVVQuery.ritzExtract count Bout 1 Φ.hamiltonian hRaw R)
  refine ⟨Bout,
    fun U ↦ ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi U 0 L
      (Nat.zero_le L) le_rfl,
    fun U ↦ ffAlgorithmProgram hq Φ h0 γ width hwidth D Bop power s count xi A τ Bout xiR U,
    hBout_le, ⟨step3, fun _ ↦ rfl⟩, ?_⟩
  intro o ho
  obtain ⟨hBond, hCnt, hCostNat, Good, hGoodMeas, hGoodCompl, hGoodSpec⟩ := hall o ho
  refine ⟨fun U ↦ ((ALVVQuery.forallQueries_bind o ALVVQuery.IsBondBounded _ step3).mp
    (hBond U)).1, hBond, hCnt, ?_, ?_, Good, hGoodMeas, ?_⟩
  · intro U
    have htr_nat : FreeM.cost o ALVVQuery.queryCost
        (ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi U 0 L
          (Nat.zero_le L) le_rfl) ≤
        max 1 L * (leafSpaceCost q width + ldMergeNodeCost L q width D Bop power s count xi) := by
      simpa only [Nat.sub_zero] using cost_ffMergeTreeProgram_le o hq Φ h0 γ width hwidth D Bop
        power s count xi U 0 L (Nat.zero_le L) le_rfl
    exact (Nat.cast_le.mpr htr_nat).trans hTree_le
  · intro U
    exact (Nat.cast_le.mpr (hCostNat U)).trans hCost_le
  · obtain ⟨hComplLt, _, hProbGt, hRealGt⟩ :=
      one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (μ := intervalSamplingMeasure L q) hL
        hGoodMeas hGoodCompl
    refine ⟨hComplLt, hProbGt, hRealGt, fun U hU ↦ ?_⟩
    obtain ⟨hTreeClose, hz1, hMPS, hclose1, hclose2, henergy⟩ := hGoodSpec U hU
    exact ⟨hTreeClose, hz1, hMPS,
      unit_overlap_of_isCloseTo_span_singleton hz1 hΓ1 hδ.le hclose2,
      hclose1, hclose2, henergy⟩

/-- **Headline Theorem `t:unique` specialized to `ALVVQuery.honestOracle`.**
Same universal `(q, γ)`-independent polynomial degrees (`6 p_δ + 18` total, `6` merge-tree,
`2 p_δ + 6` output MPS bond), structural link `prog U = progTree U >>= step3`, merge-tree root
`3 / 200`-closeness, and fidelity overlap `1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖` at `P(Good) > 1 - 1 / L` for the
canonical constructive oracle.

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ffAlgorithmProgram_honest_success_poly_cost
    (q p_δ : ℕ) (γ C_δ : ℝ)
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) :
    ∃ (C_out C_tr C_cost : ℝ),
      0 < C_out ∧ 0 < C_tr ∧ 0 < C_cost ∧
      ∀ (L : ℕ) (_hL : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
        ‖Γ‖ = 1 →
        Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
          Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
        ∀ (δ : ℝ), 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        ∃ (Bout : ℕ)
          (progTree : IntervalSamplingChoices L q →
            ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q))))
          (prog : IntervalSamplingChoices L q →
            ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (2 * p_δ + 6) ∧
          (∃ step3 :
              Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q)) →
                ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)),
            ∀ U, prog U = progTree U >>= step3) ∧
          let o : {ι : Type} → ALVVQuery L q ι → ι := fun op ↦ ALVVQuery.honestOracle op
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (progTree U)) ∧
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (progTree U) : ℕ) : ℝ) ≤
            C_tr * ((L : ℝ) + 2) ^ 6) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
            C_cost * ((L : ℝ) + 2) ^ (6 * p_δ + 18)) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ U ∈ Good,
              Submodule.IsCloseTo (3 / 200 : ℝ)
                (nativeFullIntervalSpace L q (FreeM.eval o (progTree U))) (ℂ ∙ Γ) ∧
              let z := FreeM.eval o (prog U) 0
              ‖z‖ = 1 ∧
              IsOpenMPS L q Bout (fun x ↦ z x) ∧
              1 - δ ≤ ‖inner ℂ z Γ‖ ∧
              Submodule.IsCloseTo (δ / 2) (ℂ ∙ Γ) (ℂ ∙ z) ∧
              Submodule.IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ) ∧
              (inner ℂ z (Matrix.toEuclideanLin Φ.hamiltonian z)).re ≤ δ := by
  obtain ⟨C_out, C_tr, C_cost, hCout, hCtr, hCcost, hall⟩ :=
    exists_ffAlgorithmProgram_success_poly_cost q p_δ γ C_δ hq hγ hCδ
  refine ⟨C_out, C_tr, C_cost, hCout, hCtr, hCcost, ?_⟩
  intro L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδ_hi
  obtain ⟨Bout, progTree, prog, hBout, hlink, hvalid⟩ :=
    hall L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδ_hi
  exact ⟨Bout, progTree, prog, hBout, hlink, hvalid _ (ALVVQuery.isValidOracle_honestOracle L q)⟩

end HeadlineFFTheorems

end TNLean.MPS.AreaLaw.ALVV
