/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.FactorDMacroStep
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Analysis.Subspace.FamilyImage

/-!
# CSLib `FreeM` query program for the ALVV degenerate-ground-space algorithm (`t:alg1`)

This module instantiates the shared `genericMergeTreeProgram` / `treeFilterRitzProgram` engine of
`LDTreeProgram.lean` to the concrete deterministic CSLib `FreeM (ALVVQuery L q)` query program for
the degenerate-ground-space algorithm of Arad, Landau, Vazirani, and Vidick (ALVV,
arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 `t:alg1`, lines 1777–1818), using the
Iterated Factor-`D` Sample-Improve-Trim repair of `FactorDMacroStep` (`R = c + 1` macro-rounds
with `power = 1` ONLY and decreasing sample sizes `s_j = D^{c - j} s`, keeping node output
dimension at most `D s` and avoiding any `Bop ^ c` MPO bond blowup):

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

@[expose] public section

open ManyBody (interval)
open Cslib MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section MultiRoundSamplingAndBonds

/-- Product Haar sampling space supplying `R` independent rank-indexed Haar unitaries on every
subinterval of `[0, L)`. -/
abbrev MultiRoundIntervalSamplingChoices (L q R : ℕ) :=
  ∀ J : Fin (L + 1) × Fin (L + 1),
    Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L J.fst.val J.snd.val → Fin q))

/-- Product probability measure on `MultiRoundIntervalSamplingChoices L q R`. -/
noncomputable def multiRoundIntervalSamplingMeasure (L q R : ℕ) :
    Measure (MultiRoundIntervalSamplingChoices L q R) :=
  Measure.pi fun J ↦ Measure.pi fun _ : Fin R ↦
    Matrix.rankUnitaryHaar (Fintype.card (interval L J.fst.val J.snd.val → Fin q))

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
          fam.fst fam.snd Samp)
        FreeM.lift (ALVVQuery.collectiveTrim p r hpr hrL (D * sm) Bword xi V)

/-- One merging step of the tree program for degenerate ground spaces: merge the two subspaces,
sample, and trim. -/
noncomputable def dgNodeStep {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width D Bop c s : ℕ) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) : MergeTreeNodeStep L q width :=
  fun p k r hpk hkr hrL _ S1 S2 ↦
    let hpr : p ≤ r := hpk.trans hkr
    let Bnode := dgTreeNodeBond q width D s xi
    do
      let W₀ ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL
        (D * s) (D * s) Bnode Bnode S1 S2)
      let fam ← FreeM.lift (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD D Bop)
      dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl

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
  genericMergeTreeProgram width hwidth (dgNodeStep hq Φ h0 w etaLD width D Bop c s xi U)
    p r hpr hrL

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
  treeFilterRitzProgram Φ h0 (D * s) (dgTreeNodeBond q width D s xi) A τ Bout kOut xiR
    (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U 0 L (Nat.zero_le L) le_rfl)

/-- Independent-interval merge operation corresponding to `dgMergeTreeProgram` under oracle `o`. -/
noncomputable def dgFactorDTreeOperation {L q : ℕ} (width : ℕ)
    (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (D Bop c s : ℕ) (xi : ℝ)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) : IntervalMergeOperation L q :=
  independentIntervalOperation
    (Ω := fun J ↦ Fin (c + 1) →
      Matrix.rankUnitaryProduct (Fintype.card (interval L J.fst.val J.snd.val → Fin q)))
    (fun J W v ↦ dgFactorDMacroLoop L q J.val.fst J.val.snd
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
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.snd j))
        (dgMacroSampleSize D c s) xi W₀ u m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dgMacroLoopProgram, dgFactorDMacroLoop, FreeM.eval_bind, FreeM.eval_lift,
      ih (Nat.le_of_succ_le hm), ho.sampleSubspace, ho.applyWordFamily, ho.collectiveTrim]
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
  refine eval_genericMergeTreeProgram_of_valid ho width hwidth _ _ (fun p k r hpk hkr hrL hlong
    S1 S2 ↦ ?_) p r hpr hrL
  simp only [dgNodeStep, FreeM.eval_bind, FreeM.eval_lift, ho.mergeSubspaces,
    eval_dgMacroLoopProgram_of_valid ho, dgFactorDTreeOperation, independentIntervalOperation,
    dite_eq_left_of_eq_true (eq_true hrL), dite_eq_left_of_eq_true (eq_true hlong)]
  rfl

private theorem forallQueries_isBondBounded_dgMacroLoopProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    {p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) {width D Bop c s : ℕ} (hD : 1 ≤ D)
    {xi : ℝ} (hxi : 0 < xi)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hfamN : fam.fst ≤ D) (hfamB : ∀ i, IsIntervalOpenMPO hpr hrL Bop (fam.snd i))
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW₀dim : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0)
    (hW₀B : ∀ v ∈ W₀, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v)
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (m : ℕ) (hm : m ≤ c + 1) :
    let prog := dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m hm
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      (m ≤ c → Module.finrank ℂ out ≤ dgMacroInputDim D c s m ∧
        ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v) ∧
      (m = c + 1 → Module.finrank ℂ out ≤ D * s ∧
        ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeNodeBond q width D s xi) v) := by
  induction m with
  | zero => exact ⟨trivial, fun _ ↦ ⟨hW₀dim, hW₀B⟩, fun h ↦ absurd h (by omega)⟩
  | succ m ih =>
    obtain ⟨hQm, hprev, _⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hdimm, hBm⟩ := hprev (by omega)
    set Wm := FreeM.eval o
      (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u m (Nat.le_of_succ_le hm))
    set sm := dgMacroSampleSize D c s m
    set s0 := dgMacroSampleSize D c s 0
    have hsm_le_s0 : sm ≤ s0 := Nat.mul_le_mul_right s (Nat.pow_le_pow_right hD (by omega))
    set Samp := canonicalIntervalRangeSample L q p r sm Wm (u ⟨m, hm⟩)
    have hdimS : Module.finrank ℂ Samp ≤ sm := finrank_canonicalIntervalRangeSample L q p r sm Wm _
    have hBS : ∀ v ∈ Samp, IsIntervalOpenMPS hpr hrL (dgTreeLoopBond q width D c s xi) v :=
      fun v hv ↦ hBm v (canonicalIntervalRangeSample_le Wm _ hv)
    set V := ⨆ i, Samp.map
      (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.snd j)) 1 i).toLinearMap
    have hdimV : Module.finrank ℂ V ≤ D * sm := by
      have h1V := Submodule.finrank_iSup_map_le_card_mul Samp
        (fun i ↦ (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.snd j)) 1 i).toLinearMap)
      simp only [Fintype.card_fin, pow_one] at h1V
      exact h1V.trans (Nat.mul_le_mul hfamN hdimS)
    have hBV : ∀ v ∈ V, IsIntervalOpenMPS hpr hrL (dgTreeWordImageBond q width D Bop c s xi) v := by
      intro v hv
      have hraw := isIntervalOpenMPS_iSup_wordFamily hpr hrL fam.snd hfamB hdimS hBS hv
      rw [pow_one, pow_one] at hraw
      exact IsOpenMPS.mono hraw (Nat.mul_le_mul_right _ (Nat.mul_le_mul hfamN hsm_le_s0))
    have hspan : IsIntervalSpanWithRankBound L q p r (D * sm) xi
        (intervalTrimSubspace L q p r xi (fun i ↦
          ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))) :=
      isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ V) hdimV
    have heval : FreeM.eval o (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u
        (m + 1) hm) = intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q))) := by
      simp only [dgMacroLoopProgram, FreeM.eval_bind, FreeM.eval_lift, ho.sampleSubspace,
        ho.applyWordFamily, ho.collectiveTrim]; rfl
    have htrim_dim : Module.finrank ℂ (↥(FreeM.eval o
        (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u (m + 1) hm))) ≤ D * sm :=
      heval ▸ (finrank_intervalTrimSubspace_le L q p r xi _).trans hdimV
    have htrim_B : ∀ v ∈ FreeM.eval o
        (dgMacroLoopProgram p r hpr hrL width D Bop c s xi fam W₀ u (m + 1) hm),
        IsIntervalOpenMPS hpr hrL ((D * sm) * ⌈((D * sm : ℕ) : ℝ) / xi ^ 2⌉₊) v :=
      fun _ hv ↦ isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxi hpr hrL hspan (heval ▸ hv)
    refine ⟨?_, ?_, ?_⟩
    · simp only [dgMacroLoopProgram, forallQueries_bind, forallQueries_lift,
        FreeM.eval_lift, ho.sampleSubspace, ho.applyWordFamily]
      exact ⟨hQm, ⟨hdimm, hBm⟩, ⟨hfamN, hfamB, hdimS, hBS⟩, ⟨hxi, hdimV, hBV⟩⟩
    · intro hsucc
      have hdim_next : D * sm = dgMacroInputDim D c s (m + 1) := by
        dsimp only [sm, dgMacroInputDim, dgMacroSampleSize]
        rw [show c - m = (c - (m + 1)) + 1 by omega, pow_succ]; ring
      have hceil_mono : ⌈((D * sm : ℕ) : ℝ) / xi ^ 2⌉₊ ≤ ⌈((D * s0 : ℕ) : ℝ) / xi ^ 2⌉₊ := by
        apply Nat.ceil_mono; gcongr
      exact ⟨hdim_next ▸ htrim_dim, fun v hv ↦ IsOpenMPS.mono (htrim_B v hv)
        ((Nat.mul_le_mul (Nat.mul_le_mul_left D hsm_le_s0) hceil_mono).trans (le_max_right _ _))⟩
    · intro hlast
      have hsm_eq : sm = s := by
        have hmc : m = c := by omega
        subst hmc; simp [sm, dgMacroSampleSize]
      exact ⟨hsm_eq ▸ htrim_dim, fun v hv ↦ IsOpenMPS.mono (hsm_eq ▸ htrim_B v hv)
        (le_max_right _ _)⟩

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
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ D * s ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dgTreeNodeBond q width D s xi) v := by
  refine forallQueries_isBondBounded_genericMergeTreeProgram_of_valid ho (by omega) width hwidth _
    (Bnode := dgTreeNodeBond q width D s xi) hleaf (le_max_left _ _)
    (fun p k r hpk hkr hrL hlong S1 S2 hdim1 hdim2 hB1 hB2 ↦ ?_) p r hpr hrL
  have hpr' : p ≤ r := hpk.trans hkr
  set W₀ := adjacentIntervalMerge L q p k r hpk hkr S1 S2
  have hdimW₀ : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0 := by
    calc Module.finrank ℂ W₀ ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
          finrank_adjacentIntervalMerge_le hpk hkr S1 S2
      _ ≤ (D * s) * (D * s) := Nat.mul_le_mul hdim1 hdim2
      _ = D ^ 2 * (s * s) := by ring
      _ ≤ D ^ 2 * (D ^ c * s) := Nat.mul_le_mul_left (D ^ 2) (Nat.mul_le_mul_right s hsDc)
      _ = dgMacroInputDim D c s 0 := by simp [dgMacroInputDim, dgMacroSampleSize]
  have hBW₀ : ∀ v ∈ W₀, IsIntervalOpenMPS hpr' hrL (dgTreeLoopBond q width D c s xi) v := by
    intro v hv
    have h1 := isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL hdim1 hdim2 hB1 hB2 hv
    rw [max_self] at h1
    exact IsOpenMPS.mono h1 (le_max_left _ _)
  obtain ⟨hfamN, hfamB, _⟩ := ho.generateMPOFamily p r hpr' hrL hq Φ h0 w etaLD D Bop
    hw heta (by omega) h1 hD hB
  obtain ⟨hQloop, _, hlast⟩ := forallQueries_isBondBounded_dgMacroLoopProgram_of_valid ho
    hpr' hrL hD1 hxi _ hfamN hfamB W₀ hdimW₀ hBW₀
    (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl
  obtain ⟨hdimOut, hBOut⟩ := hlast rfl
  have heval : FreeM.eval o (dgNodeStep hq Φ h0 w etaLD width D Bop c s xi U p k r hpk hkr hrL
      hlong S1 S2) = FreeM.eval o (dgMacroLoopProgram p r hpr' hrL width D Bop c s xi
      (o (ALVVQuery.generateMPOFamily p r hpr' hrL hq Φ h0 w etaLD D Bop)) W₀
      (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl) := by
    simp only [dgNodeStep, FreeM.eval_bind, FreeM.eval_lift, ho.mergeSubspaces]; rfl
  refine ⟨?_, heval ▸ hdimOut, heval ▸ hBOut⟩
  simp only [dgNodeStep, forallQueries_bind, forallQueries_lift,
    FreeM.eval_lift, ho.mergeSubspaces]
  exact ⟨⟨hdim1, hdim2, hB1, hB2⟩, trivial, hQloop⟩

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
    ForallQueries o ALVVQuery.IsBondBounded
      (dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi A τ Bout kOut xiR U) :=
  forallQueries_isBondBounded_treeFilterRitz_of_valid ho (by omega) Φ h0 A hτ hxiR hBout_eq
    (forallQueries_isBondBounded_dgMergeTreeProgram_of_valid ho hq Φ h0 h1 hw heta hwidth_eq
      hwidth hD hD1 hB hleaf hsDc hxi U 0 L (Nat.zero_le L) le_rfl)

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
    simp only [dgMacroLoopProgram, FreeM.cost_bind, FreeM.cost_lift, ALVVQuery.queryCost]
    have hsm_le : dgMacroSampleSize D c s m ≤ dgMacroSampleSize D c s 0 :=
      Nat.mul_le_mul_right s (Nat.pow_le_pow_right hD1 (by omega))
    have hQ_le : dgMacroInputDim D c s m ≤ D ^ 2 * dgMacroSampleSize D c s 0 :=
      Nat.mul_le_mul_left (D ^ 2) hsm_le
    have hstep : sampleSubspaceCost L q (dgMacroInputDim D c s m)
          (dgTreeLoopBond q width D c s xi) (dgMacroSampleSize D c s m) +
        (applyWordFamilyCost L q D Bop 1 (dgMacroSampleSize D c s m)
          (dgTreeLoopBond q width D c s xi) +
          collectiveTrimCost L q (D * dgMacroSampleSize D c s m)
            (dgTreeWordImageBond q width D Bop c s xi)) ≤
        dgMacroStepCost L q width D Bop c s xi := by
      dsimp only [dgMacroStepCost, sampleSubspaceCost, applyWordFamilyCost, collectiveTrimCost]
      rw [← Nat.add_assoc]; gcongr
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
  refine cost_genericMergeTreeProgram_le o width hwidth _ _ (fun p k r hpk hkr hrL _ S1 S2 ↦ ?_)
    p r hpr hrL
  simp only [dgNodeStep, FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift, ALVVQuery.queryCost,
    dgMergeNodeCost]
  have hloop := cost_dgMacroLoopProgram_le o p r (hpk.trans hkr) hrL width D Bop c s hD1 xi
    (o (ALVVQuery.generateMPOFamily p r (hpk.trans hkr) hrL hq Φ h0 w etaLD D Bop))
    (o (ALVVQuery.mergeSubspaces p k r hpk hkr hrL (D * s) (D * s)
      (dgTreeNodeBond q width D s xi) (dgTreeNodeBond q width D s xi) S1 S2))
    (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl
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
      dgAlgorithmCostBound L q width D Bop c s τ xi Bout :=
  cost_treeFilterRitz_le o Φ h0 width (D * s) (dgTreeNodeBond q width D s xi)
    (dgMergeNodeCost L q width D Bop c s xi) A τ Bout kOut xiR
    (by
      simpa only [Nat.sub_zero] using cost_dgMergeTreeProgram_le o hq Φ h0 w etaLD width hwidth
        D Bop c s hD1 xi U 0 L (Nat.zero_le L) le_rfl)

end EvaluationBondAndCost

end TNLean.MPS.AreaLaw.ALVV
