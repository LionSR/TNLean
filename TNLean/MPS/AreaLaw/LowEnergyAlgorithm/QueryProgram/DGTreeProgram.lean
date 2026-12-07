/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.FactorDMacroStep
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability

/-!
# CSLib `FreeM` query program for the ALVV degenerate-ground-space algorithm (`t:alg1`)

This module defines the concrete deterministic CSLib `FreeM (ALVVQuery L q)` query program for the
degenerate-ground-space algorithm of Arad, Landau, Vazirani, and Vidick (ALVV, arXiv:1602.08828v2,
Figure `fig:algo1` and Theorem 6.1 `t:alg1`, lines 1777–1818), using the Iterated Factor-`D`
Sample-Improve-Trim repair of `FactorDMacroStep` (`R = c + 1` macro-rounds with `power = 1` ONLY
and decreasing sample sizes `s_j = D^{c - j} s`, keeping node output dimension at most `D s` and
avoiding any `Bop ^ c` MPO bond blowup):

- `MultiRoundIntervalSamplingChoices` and `multiRoundIntervalSamplingMeasure`: product Haar
  sampling space supplying `R` independent unitaries per interval.
- `dgMacroLoopProgram`, `dgMergeTreeProgram`, and `dgAlgorithmProgram`: query programs composing
  the `c + 1`-round factor-`D` macro-loop, balanced merge tree, Step 3 `ldFilterTrimLoopProgram`
  (reused from `LDTreeProgram`), and `ALVVQuery.ritzExtract`.
- `dgMergeNodeCost` and `dgAlgorithmCostBound`: explicit declared polynomial cost envelopes.
- `eval_dgMergeTreeProgram_of_valid`, `forallQueries_isBondBounded_dgAlgorithmProgram_of_valid`,
  and `cost_dgAlgorithmProgram_le`: evaluation, unconditional MPS/MPO bond certification under
  every valid oracle, and unconditional declared cost bound under every oracle.

**Scope restriction (cost model):** the cost bounds (`dgMacroStepCost`, `dgMergeNodeCost`,
`dgAlgorithmCostBound`, `cost_dgMergeTreeProgram_le`, and `cost_dgAlgorithmProgram_le`) charge
declared textbook polynomial query costs in exact arithmetic rather than a bit-level running time;
see `docs/paper-gaps/alvv16_cost_model.tex`.
-/

open ManyBody (interval)
open Cslib MeasureTheory
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section MultiRoundSamplingAndBonds

/-- Product Haar sampling space supplying `R` independent rank-indexed Haar unitaries on every
subinterval of `[0, L)`. -/
abbrev MultiRoundIntervalSamplingChoices (L q R : ℕ) :=
  ∀ J : Fin (L + 1) × Fin (L + 1),
    Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q))

/-- Product probability measure on `MultiRoundIntervalSamplingChoices L q R`. -/
noncomputable def multiRoundIntervalSamplingMeasure (L q R : ℕ) :
    Measure (MultiRoundIntervalSamplingChoices L q R) :=
  Measure.pi fun J ↦ Measure.pi fun _ : Fin R ↦
    Matrix.rankUnitaryHaar (Fintype.card (interval L J.1.val J.2.val → Fin q))

instance instIsProbabilityMeasureMultiRoundIntervalSamplingMeasure (L q R : ℕ) :
    IsProbabilityMeasure (multiRoundIntervalSamplingMeasure L q R) := by
  dsimp only [multiRoundIntervalSamplingMeasure]; infer_instance

/-- Uniform open-MPS bond bound for every node output (short leaf or final round `c`) of
`dgMergeTreeProgram` (dimension at most `D * s`). -/
noncomputable def dgTreeNodeBond (q width D s : ℕ) (xi : ℝ) : ℕ :=
  max (q ^ width) ((D * s) * ⌈((D * s : ℕ) : ℝ) / xi ^ 2⌉₊)

/-- Uniform open-MPS bond bound entering any macro-round `j ≤ c` (covering both the initial
merge `W₀` and every intermediate collective trim `W₁, …, W_c` of dimension at most `D * s₀`). -/
noncomputable def dgTreeLoopBond (q width D c s : ℕ) (xi : ℝ) : ℕ :=
  let s0 := dgMacroSampleSize D c s 0
  let Bnode := dgTreeNodeBond q width D s xi
  max ((D * s) * (D * s) * max 1 Bnode) ((D * s0) * ⌈((D * s0 : ℕ) : ℝ) / xi ^ 2⌉₊)

/-- Open-MPS bond bound after applying a single round (`power = 1`) of at most `D` interval MPOs
of bond at most `Bop` to a macro-round sample of dimension at most `s₀`. -/
noncomputable def dgTreeWordImageBond (q width D Bop c s : ℕ) (xi : ℝ) : ℕ :=
  let s0 := dgMacroSampleSize D c s 0
  D * s0 * (Bop * dgTreeLoopBond q width D c s xi)

/-- Uniform per-round declared cost upper bound for one factor-`D` macro-round (`sampleSubspace`,
`applyWordFamily` at `power = 1`, and `collectiveTrim`). -/
noncomputable def dgMacroStepCost (L q width D Bop c s : ℕ) (xi : ℝ) : ℕ :=
  let s0 := dgMacroSampleSize D c s 0
  let Bloop := dgTreeLoopBond q width D c s xi
  let Bword := dgTreeWordImageBond q width D Bop c s xi
  sampleSubspaceCost L q (D ^ 2 * s0) Bloop s0 +
    applyWordFamilyCost L q D Bop 1 s0 Bloop +
    collectiveTrimCost L q (D * s0) Bword

/-- Declared cost upper bound for one internal long node of `dgMergeTreeProgram` (`mergeSubspaces`,
`generateMPOFamily`, and `c + 1` factor-`D` macro-rounds). -/
noncomputable def dgMergeNodeCost (L q width D Bop c s : ℕ) (xi : ℝ) : ℕ :=
  let Bnode := dgTreeNodeBond q width D s xi
  mergeSubspacesCost L q (D * s) (D * s) Bnode Bnode +
    generateMPOCost L q D Bop +
    (c + 1) * dgMacroStepCost L q width D Bop c s xi

/-- Explicit declared-cost upper bound for `dgAlgorithmProgram`. -/
noncomputable def dgAlgorithmCostBound (L q width D Bop c s τ : ℕ) (xi : ℝ) (Bout : ℕ) : ℕ :=
  let Bnode := dgTreeNodeBond q width D s xi
  let BrefIn := max Bnode Bout
  max 1 L * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) +
    τ * (applyAffineFilterCost L q (q ^ 2 + 2) (D * s) BrefIn +
      collectiveTrimCost L q (D * s) ((q ^ 2 + 2) * BrefIn)) +
    ritzExtractCost L q (D * s) Bout

end MultiRoundSamplingAndBonds

section ProgramDefinitions

/-- Query program executing `m ≤ c + 1` sequential factor-`D` macro-rounds (`sampleSubspace`,
`applyWordFamily` at `power = 1`, `collectiveTrim`) on `[p, r)` using a fixed MPO family `fam`. -/
noncomputable def dgMacroLoopProgram {L q : ℕ} (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (width D Bop c s : ℕ) (xi : ℝ)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    (m : ℕ) → m ≤ c + 1 →
      ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  | 0, _ => pure W₀
  | m + 1, hm =>
      let Bloop := dgTreeLoopBond q width D c s xi
      let Bword := dgTreeWordImageBond q width D Bop c s xi
      let sm := dgMacroSampleSize D c s m
      do
        let Wm ← dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m (Nat.le_of_succ_le hm)
        let Samp ← FreeM.lift (ALVVQuery.sampleSubspace p r hpr hrL
          (dgMacroInputDim D c s m) Bloop sm Wm (u ⟨m, hm⟩))
        let V ← FreeM.lift (ALVVQuery.applyWordFamily p r hpr hrL D Bop 1 sm Bloop
          fam.1 fam.2 Samp)
        FreeM.lift (ALVVQuery.collectiveTrim p r hpr hrL (D * sm) Bword xi V)

/-- Balanced recursive query program computing the factor-`D` iterated merge tree on `[p, r)` at
multi-round Haar sample `U`. Independent of the oracle. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`
and Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
noncomputable def dgMergeTreeProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (D Bop c s : ℕ) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1))
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :=
  if hshort : r - p ≤ width then
    FreeM.lift (ALVVQuery.leafSpace p r hpr hrL width)
  else
    let k := p + (r - p) / 2
    have hpk : p ≤ k := by omega
    have hkr : k ≤ r := by omega
    let Bnode := dgTreeNodeBond q width D s xi
    do
      let S1 ← dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
        U p k hpk (hkr.trans hrL)
      let S2 ← dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
        U k r hkr hrL
      let W₀ ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL
        (D * s) (D * s) Bnode Bnode S1 S2)
      let fam ← FreeM.lift (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD D Bop)
      dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl
termination_by r - p
decreasing_by all_goals omega

/-- Complete deterministic CSLib `FreeM` query program for the ALVV degenerate-ground-space
algorithm: iterated factor-`D` merge tree on `[0, L)`, `τ`-step affine filter-and-trim root
refinement (`ldFilterTrimLoopProgram`), and orthonormal Ritz extraction of `kOut` states.
ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
noncomputable def dgAlgorithmProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (D Bop c s : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) :
    ALVVProgram L q (Fin kOut → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let BrefIn := max (dgTreeNodeBond q width D s xi) Bout
  do
    let S₀ ← dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
      U 0 L (Nat.zero_le L) le_rfl
    let R ← ldFilterTrimLoopProgram (affineFilterMatrix Φ A) (D * s) BrefIn xiR S₀ τ
    FreeM.lift (ALVVQuery.ritzExtract (D * s) Bout kOut Φ.hamiltonian hRaw R)

/-- Independent-interval merge operation corresponding to `dgMergeTreeProgram` under oracle `o`. -/
noncomputable def dgFactorDTreeOperation {L q : ℕ} (width : ℕ)
    (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (D Bop c s : ℕ) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) : IntervalMergeOperation L q :=
  independentIntervalOperation
    (Ω := fun J ↦ Fin (c + 1) →
      Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    (fun J W v ↦ dgFactorDMacroLoop L q J.val.1 J.val.2
      (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop J)
      (dgMacroSampleSize D c s) xi W v (c + 1) le_rfl) U

end ProgramDefinitions

section EvaluationBondAndCost

private theorem eval_dgMacroLoopProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (width D Bop c s : ℕ) (xi : ℝ)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (m : ℕ) (hm : m ≤ c + 1) :
    FreeM.eval o (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m hm) =
      dgFactorDMacroLoop L q p r
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.2 j))
        (dgMacroSampleSize D c s) xi W₀ u m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [dgMacroLoopProgram, dgFactorDMacroLoop]
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
      FreeM.eval_lift, ih (Nat.le_of_succ_le hm), ho.sampleSubspace, ho.applyWordFamily,
      ho.collectiveTrim]
    rfl

/-- Under any valid oracle `o`, evaluating `dgMergeTreeProgram` yields `balancedIntervalSpace`
for `dgFactorDTreeOperation`. -/
theorem eval_dgMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width) (D Bop c s : ℕ) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL) =
      balancedIntervalSpace (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U)
        width hwidth p r := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL) =
      balancedIntervalSpace (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U)
        width hwidth p r from this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p r hpr hrL hlen
    rw [dgMergeTreeProgram, balancedIntervalSpace]
    split_ifs with hshort
    · rw [FreeM.eval_lift, ho.leafSpace]
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have ih1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have ih2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
        FreeM.eval_lift, FreeM.eval_lift, ih1, ih2, ho.mergeSubspaces,
        eval_dgMacroLoopProgram_of_valid ho]
      have hlong : width < r - p := by omega
      dsimp only [dgFactorDTreeOperation, independentIntervalOperation]
      rw [dite_eq_left_of_eq_true (eq_true hrL), dite_eq_left_of_eq_true (eq_true hlong)]
      rfl

private theorem forallQueries_isBondBounded_dgMacroLoopProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    {p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) {width D Bop c s : ℕ} (hD : 1 ≤ D)
    {xi : ℝ} (hxi : 0 < xi)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hfamN : fam.1 ≤ D) (hfamB : ∀ i, IsIntervalOpenMPO hpr hrL Bop (fam.2 i))
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW₀dim : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0)
    (hW₀B : ∀ v ∈ W₀, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v)
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (m : ℕ) (hm : m ≤ c + 1) :
    let prog := dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m hm
    let out := FreeM.eval o prog
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded prog ∧
      (m ≤ c → Module.finrank ℂ out ≤ dgMacroInputDim D c s m ∧
        ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v) ∧
      (m = c + 1 → Module.finrank ℂ out ≤ D * s ∧
        ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeNodeBond q width D s xi) v) := by
  induction m with
  | zero =>
    refine ⟨trivial, fun _ ↦ ⟨hW₀dim, hW₀B⟩, fun h ↦ absurd h (by omega)⟩
  | succ m ih =>
    have hmc : m ≤ c := by omega
    obtain ⟨hQm, hprev, _⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hdimm, hBm⟩ := hprev hmc
    set Wm := FreeM.eval o
      (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m (Nat.le_of_succ_le hm))
    set sm := dgMacroSampleSize D c s m
    set s0 := dgMacroSampleSize D c s 0
    have hsm_le_s0 : sm ≤ s0 := by
      dsimp only [sm, s0, dgMacroSampleSize]
      exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right hD (by omega))
    set Samp := canonicalIntervalRangeSample L q p r sm Wm (u ⟨m, hm⟩)
    have hdimS : Module.finrank ℂ Samp ≤ sm := finrank_canonicalIntervalRangeSample L q p r sm Wm _
    have hBS : ∀ v ∈ Samp, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v :=
      fun v hv ↦ hBm v (canonicalIntervalRangeSample_le Wm _ hv)
    set V := ⨆ i, Samp.map
      (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.2 j)) 1 i).toLinearMap
    have hdimV : Module.finrank ℂ V ≤ D * sm := by
      have h1V := Submodule.finrank_iSup_map_le_card_mul Samp
        (fun i ↦ (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.2 j)) 1 i).toLinearMap)
      simp only [Fintype.card_fin, pow_one] at h1V
      exact h1V.trans (Nat.mul_le_mul hfamN hdimS)
    have hBV : ∀ v ∈ V, IsIntervalOpenMPS hpr hrL (dgTreeWordImageBond q width D Bop c s xi) v := by
      intro v hv
      have hraw := isIntervalOpenMPS_iSup_wordFamily hpr hrL fam.2 hfamB hdimS hBS hv
      rw [pow_one, pow_one] at hraw
      exact IsOpenMPS.mono hraw
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hfamN hsm_le_s0))
    have hspan : IsIntervalSpanWithRankBound L q p r (D * sm) xi
        (intervalTrimSubspace L q p r xi (fun i ↦
          ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))) :=
      isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ V) hdimV
    have htrim_dim : Module.finrank ℂ (intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))) ≤ D * sm :=
      (finrank_intervalTrimSubspace_le L q p r xi _).trans hdimV
    have htrim_B : ∀ v ∈ intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q))),
        IsIntervalOpenMPS hpr hrL ((D * sm) * ⌈((D * sm : ℕ) : ℝ) / xi ^ 2⌉₊) v :=
      fun _ hv ↦ isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxi hpr hrL hspan hv
    have heval : FreeM.eval o (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u
        (m + 1) hm) = intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q))) := by
      dsimp only [dgMacroLoopProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
        FreeM.eval_lift, ho.sampleSubspace, ho.applyWordFamily, ho.collectiveTrim]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [dgMacroLoopProgram]
      rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
        ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift,
        FreeM.eval_lift, FreeM.eval_lift, ho.sampleSubspace, ho.applyWordFamily]
      exact ⟨hQm, ⟨hdimm, hBm⟩, ⟨hfamN, hfamB, hdimS, hBS⟩, ⟨hxi, hdimV, hBV⟩⟩
    · intro hsucc
      rw [heval]
      have hdim_next : D * sm = dgMacroInputDim D c s (m + 1) := by
        dsimp only [sm, dgMacroInputDim, dgMacroSampleSize]
        have hsub : c - m = (c - (m + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hceil_mono : ⌈((D * sm : ℕ) : ℝ) / xi ^ 2⌉₊ ≤ ⌈((D * s0 : ℕ) : ℝ) / xi ^ 2⌉₊ := by
        apply Nat.ceil_mono
        gcongr
      refine ⟨hdim_next ▸ htrim_dim, fun v hv ↦ IsOpenMPS.mono (htrim_B v hv) ?_⟩
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left D hsm_le_s0) hceil_mono).trans (le_max_right _ _)
    · intro hlast
      have hmc_eq : m = c := by omega
      have hsm_eq : sm = s := by subst hmc_eq; simp [sm, dgMacroSampleSize]
      rw [heval]
      refine ⟨hsm_eq ▸ htrim_dim, fun v hv ↦ ?_⟩
      have h1 := htrim_B v hv
      rw [hsm_eq] at h1
      exact IsOpenMPS.mono h1 (le_max_right _ _)

/-- **Unconditional MPS and MPO bond certification of `dgMergeTreeProgram`.** -/
theorem forallQueries_isBondBounded_dgMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD)
    {width : ℕ} (hwidth_eq : 4 * softLDTreeEll q w etaLD = width) (hwidth : 1 ≤ width)
    {D Bop c s : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ D) (hD1 : 1 ≤ D)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ D * s) (hsDc : s ≤ D ^ c) (hxi : 0 < xi)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL
    let out := FreeM.eval o prog
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ D * s ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeNodeBond q width D s xi) v := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
        (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL) ∧
        Module.finrank ℂ (↥(FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth
          D Bop c s xi U p r hpr hrL))) ≤ D * s ∧
        ∀ v ∈ FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
          U p r hpr hrL),
          IsIntervalOpenMPS hpr hrL (dgTreeNodeBond q width D s xi) v from
    this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p r hpr hrL hlen
    rw [dgMergeTreeProgram]
    by_cases hshort : r - p ≤ width
    · rw [dite_eq_left_of_eq_true (eq_true hshort)]
      refine ⟨by simpa [ALVVQuery.IsBondBounded] using hshort, ?_, ?_⟩
      · rw [FreeM.eval_lift, ho.leafSpace, finrank_top]
        have hcard : Fintype.card (↥(interval L p r) → Fin q) = q ^ (r - p) := by
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Fintype.card_congr (intervalShiftOrderIso hpr hrL).toEquiv.symm, Fintype.card_fin]
        rw [finrank_euclideanSpace, hcard]
        exact (Nat.pow_le_pow_right (by omega) hshort).trans hleaf
      · rw [FreeM.eval_lift, ho.leafSpace]
        intro v _
        exact IsOpenMPS.mono (isIntervalOpenMPS_of_mem_top (by omega) hpr hrL hshort v)
          (le_max_left _ _)
    · rw [dite_eq_right_of_eq_false (eq_false hshort)]
      have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      obtain ⟨hQ1, hdim1, hB1⟩ := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2)
        hpk (hkr.trans hrL) rfl
      obtain ⟨hQ2, hdim2, hB2⟩ := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r
        hkr hrL rfl
      set S1 := FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
        U p (p + (r - p) / 2) hpk (hkr.trans hrL))
      set S2 := FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
        U (p + (r - p) / 2) r hkr hrL)
      set W₀ := adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2
      have hdimW₀ : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0 := by
        calc Module.finrank ℂ W₀ ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
              finrank_adjacentIntervalMerge_le hpk hkr S1 S2
          _ ≤ (D * s) * (D * s) := Nat.mul_le_mul hdim1 hdim2
          _ = D ^ 2 * (s * s) := by ring
          _ ≤ D ^ 2 * (D ^ c * s) := Nat.mul_le_mul_left (D ^ 2) (Nat.mul_le_mul_right s hsDc)
          _ = dgMacroInputDim D c s 0 := by simp [dgMacroInputDim, dgMacroSampleSize]
      have hBW₀ : ∀ v ∈ W₀, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v := by
        intro v hv
        have h1 := isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL hdim1 hdim2 hB1 hB2 hv
        rw [max_self] at h1
        exact IsOpenMPS.mono h1 (le_max_left _ _)
      have hlong_ell : 4 * softLDTreeEll q w etaLD < r - p := by omega
      obtain ⟨hfamN, hfamB, _⟩ := ho.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD D Bop
        hw heta hlong_ell h1 hD hB
      set fam := o (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD D Bop)
      obtain ⟨hQloop, _, hlast⟩ := forallQueries_isBondBounded_dgMacroLoopProgram_of_valid ho
        hpr hrL hD1 hxi fam hfamN hfamB W₀ hdimW₀ hBW₀
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl
      obtain ⟨hdimOut, hBOut⟩ := hlast rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
          ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
          ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift,
          FreeM.eval_lift, FreeM.eval_lift, ho.mergeSubspaces]
        exact ⟨hQ1, hQ2, ⟨hdim1, hdim2, hB1, hB2⟩, trivial, hQloop⟩
      · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
          FreeM.eval_lift, FreeM.eval_lift, ho.mergeSubspaces]
        exact hdimOut
      · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
          FreeM.eval_lift, FreeM.eval_lift, ho.mergeSubspaces]
        exact hBOut

/-- **Unconditional MPS and MPO bond certification of the full `dgAlgorithmProgram`.** -/
theorem forallQueries_isBondBounded_dgAlgorithmProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD)
    {width : ℕ} (hwidth_eq : 4 * softLDTreeEll q w etaLD = width) (hwidth : 1 ≤ width)
    {D Bop c s : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ D) (hD1 : 1 ≤ D)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ D * s) (hsDc : s ≤ D ^ c) (hxi : 0 < xi)
    (A : ℝ) {τ Bout kOut : ℕ} {xiR : ℝ} (hτ : 1 ≤ τ) (hxiR : 0 < xiR)
    (hBout_eq : Bout = (D * s) * ⌈((D * s : ℕ) : ℝ) / xiR ^ 2⌉₊)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) :
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
      (dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi A τ Bout kOut xiR U) := by
  obtain ⟨hQtree, hdim0, hB0⟩ := forallQueries_isBondBounded_dgMergeTreeProgram_of_valid ho hq Φ
    h0 h1 hw heta hwidth_eq hwidth hD hD1 hB hleaf hsDc hxi U 0 L (Nat.zero_le L) le_rfl
  let BrefIn := max (dgTreeNodeBond q width D s xi) Bout
  have hK := isOpenMPS_affineFilterMatrix (by omega : 1 ≤ q) Φ A
  have hBout_le : (D * s) * ⌈((D * s : ℕ) : ℝ) / xiR ^ 2⌉₊ ≤ BrefIn := by
    rw [← hBout_eq]; exact le_max_right _ _
  obtain ⟨hQloop, hdimR, _, hBR⟩ := forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid
    ho (affineFilterMatrix Φ A) hK hxiR hBout_le _ hdim0
    (fun v hv ↦ IsOpenMPS.mono (hB0 v hv) (le_max_left _ _)) τ
  dsimp only [dgAlgorithmProgram]
  rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_lift]
  exact ⟨hQtree, hQloop, hdimR, fun v hv ↦ by rw [hBout_eq]; exact hBR hτ v hv⟩

private theorem cost_dgMacroLoopProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (width D Bop c s : ℕ) (hD1 : 1 ≤ D) (xi : ℝ)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (m : ℕ) (hm : m ≤ c + 1) :
    FreeM.cost o ALVVQuery.queryCost
        (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m hm) ≤
      m * dgMacroStepCost L q width D Bop c s xi := by
  induction m with
  | zero => simp [dgMacroLoopProgram]
  | succ m ih =>
    dsimp only [dgMacroLoopProgram]
    rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_lift,
      FreeM.cost_lift]
    dsimp only [ALVVQuery.queryCost]
    have hsm_le : dgMacroSampleSize D c s m ≤ dgMacroSampleSize D c s 0 := by
      dsimp only [dgMacroSampleSize]
      exact Nat.mul_le_mul_right s (Nat.pow_le_pow_right hD1 (by omega))
    have hQ_le : dgMacroInputDim D c s m ≤ D ^ 2 * dgMacroSampleSize D c s 0 :=
      Nat.mul_le_mul_left (D ^ 2) hsm_le
    have hSamp : sampleSubspaceCost L q (dgMacroInputDim D c s m)
        (dgTreeLoopBond q width D c s xi) (dgMacroSampleSize D c s m) ≤
        sampleSubspaceCost L q (D ^ 2 * dgMacroSampleSize D c s 0)
          (dgTreeLoopBond q width D c s xi) (dgMacroSampleSize D c s 0) := by
      dsimp only [sampleSubspaceCost]
      gcongr
    have hWord : applyWordFamilyCost L q D Bop 1 (dgMacroSampleSize D c s m)
        (dgTreeLoopBond q width D c s xi) ≤
        applyWordFamilyCost L q D Bop 1 (dgMacroSampleSize D c s 0)
          (dgTreeLoopBond q width D c s xi) := by
      dsimp only [applyWordFamilyCost]
      gcongr
    have hTrim : collectiveTrimCost L q (D * dgMacroSampleSize D c s m)
        (dgTreeWordImageBond q width D Bop c s xi) ≤
        collectiveTrimCost L q (D * dgMacroSampleSize D c s 0)
          (dgTreeWordImageBond q width D Bop c s xi) := by
      dsimp only [collectiveTrimCost]
      gcongr
    have hstep : sampleSubspaceCost L q (dgMacroInputDim D c s m)
          (dgTreeLoopBond q width D c s xi) (dgMacroSampleSize D c s m) +
        (applyWordFamilyCost L q D Bop 1 (dgMacroSampleSize D c s m)
          (dgTreeLoopBond q width D c s xi) +
          collectiveTrimCost L q (D * dgMacroSampleSize D c s m)
            (dgTreeWordImageBond q width D Bop c s xi)) ≤
        dgMacroStepCost L q width D Bop c s xi := by
      dsimp only [dgMacroStepCost]; omega
    have hprev := ih (Nat.le_of_succ_le hm)
    rw [Nat.add_one_mul]
    omega

/-- Unconditional declared-cost upper bound for `dgMergeTreeProgram` under **every** oracle `o`. -/
theorem cost_dgMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (D Bop c s : ℕ) (hD1 : 1 ≤ D) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost
        (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width + dgMergeNodeCost L q width D Bop c s xi) := by
  let Cleaf := leafSpaceCost q width
  let Cnode := dgMergeNodeCost L q width D Bop c s xi
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.cost o ALVVQuery.queryCost
          (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p r hpr hrL) + Cnode ≤
        max 1 (r - p) * (Cleaf + Cnode) from
    Nat.le_of_add_right_le (hstrong (r - p) p r hpr hrL rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p r hpr hrL hlen
    rw [dgMergeTreeProgram]
    split_ifs with hshort
    · rw [FreeM.cost_lift]
      change Cleaf + Cnode ≤ max 1 (r - p) * (Cleaf + Cnode)
      calc Cleaf + Cnode = 1 * (Cleaf + Cnode) := (one_mul _).symm
        _ ≤ max 1 (r - p) * (Cleaf + Cnode) := Nat.mul_le_mul_right _ (le_max_left 1 _)
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have h1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have h2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      have hm1 : max 1 (p + (r - p) / 2 - p) = p + (r - p) / 2 - p := by omega
      have hm2 : max 1 (r - (p + (r - p) / 2)) = r - (p + (r - p) / 2) := by omega
      have hm : max 1 (r - p) = (p + (r - p) / 2 - p) + (r - (p + (r - p) / 2)) := by omega
      rw [hm1] at h1; rw [hm2] at h2; rw [hm, Nat.add_mul]
      rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind,
        FreeM.cost_lift, FreeM.cost_lift, FreeM.eval_lift, FreeM.eval_lift]
      dsimp only [ALVVQuery.queryCost]
      have hloop := cost_dgMacroLoopProgram_le o p r hpr hrL width D Bop c s hD1 xi
        (o (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD D Bop))
        (o (ALVVQuery.mergeSubspaces p (p + (r - p) / 2) r hpk hkr hrL (D * s) (D * s)
          (dgTreeNodeBond q width D s xi) (dgTreeNodeBond q width D s xi)
          (FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U p
            (p + (r - p) / 2) hpk (hkr.trans hrL)))
          (FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U
            (p + (r - p) / 2) r hkr hrL))))
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl
      have hCnode : mergeSubspacesCost L q (D * s) (D * s) (dgTreeNodeBond q width D s xi)
            (dgTreeNodeBond q width D s xi) +
          (generateMPOCost L q D Bop + (c + 1) * dgMacroStepCost L q width D Bop c s xi) =
          Cnode := by
        dsimp only [Cnode, dgMergeNodeCost]; omega
      omega

/-- Unconditional declared-cost upper bound for `dgAlgorithmProgram` under **every** oracle `o`. -/
theorem cost_dgAlgorithmProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (D Bop c s : ℕ) (hD1 : 1 ≤ D) (xi : ℝ)
    (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) :
    FreeM.cost o ALVVQuery.queryCost
        (dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi A τ Bout kOut xiR U) ≤
      dgAlgorithmCostBound L q width D Bop c s τ xi Bout := by
  dsimp only [dgAlgorithmProgram, dgAlgorithmCostBound]
  rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_lift, cost_ldFilterTrimLoopProgram_eq]
  dsimp only [ALVVQuery.queryCost]
  have htree := cost_dgMergeTreeProgram_le o hq Φ h0 w etaLD width hwidth D Bop c s hD1 xi
    U 0 L (Nat.zero_le L) le_rfl
  rw [Nat.sub_zero] at htree
  omega

end EvaluationBondAndCost

end TNLean.MPS.AreaLaw.ALVV
