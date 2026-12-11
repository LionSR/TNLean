/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimCore
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterIteration

/-!
# CSLib `FreeM` merge-tree and Step 3 refinement programs for the ALVV low-density algorithm

This module defines the concrete deterministic CSLib `FreeM (ALVVQuery L q)` query programs for
the ALVV low-density algorithm (ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, `fig:merge-prime`,
Theorem `t:aisgaplessefficient`, and Theorem 6.3 `t:alg2`):

- `ldMergeTreeProgram`: the balanced recursive `D s²`-bounded merge tree powered by fourth-order
  soft-truncated `Generate` MPO families (`ALVVQuery.generateMPOFamily`).
- `ldFilterTrimLoopProgram`: the `τ`-step Step 3 loop applying the exact 2-local affine filter
  `K = 1 - A⁻¹ • H` (open-MPO bond `≤ q² + 2`) and collective trimming `Trim_{ξ_R}`.
- `ldAlgorithmProgram`: the full program composing `ldMergeTreeProgram`, `ldFilterTrimLoopProgram`,
  and `ALVVQuery.ritzExtract`.

For **every** valid oracle `o` (`ALVVQuery.IsValidOracle o`) and **every** Haar sample
`U : IntervalSamplingChoices L q`:
1. `eval_ldMergeTreeProgram_of_valid` identifies `FreeM.eval o (ldMergeTreeProgram ... U)` with
   the balanced canonical word-trim tree powered by `o`'s soft-`Generate` MPO families, and
   `eval_ldFilterTrimLoopProgram_of_valid` identifies `FreeM.eval o (ldFilterTrimLoopProgram ...)`
   with `fullIntervalFilterTrimIterate`.
2. `forallQueries_isBondBounded_ldAlgorithmProgram_of_valid` certifies both input open-MPS vector
   bonds and open-MPO operator bonds (`Generate` families and the Step 3 affine filter) at every
   query.
3. `cost_ldAlgorithmProgram_le` proves `FreeM.cost o ALVVQuery.queryCost ≤ ldAlgorithmCostBound`
   unconditionally for every oracle `o` and every `U`.

**Scope restriction (cost model):** the cost bounds (`ldMergeNodeCost`, `ldAlgorithmCostBound`,
`cost_ldMergeTreeProgram_le`, `cost_ldFilterTrimLoopProgram_eq`, and `cost_ldAlgorithmProgram_le`)
charge declared textbook polynomial query costs in exact arithmetic rather than a bit-level
running time or floating-point implementation; see `docs/paper-gaps/alvv16_cost_model.tex`.
-/

open ManyBody (interval)
open Cslib
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ProgramDefinitions

/-- Uniform open-MPS bond bound for every node output (leaf or collectively trimmed long node) of
the low-density merge tree. -/
noncomputable def ldTreeNodeBond (q width count : ℕ) (xi : ℝ) : ℕ :=
  max (q ^ width) (count * ⌈(count : ℝ) / xi ^ 2⌉₊)

/-- Open-MPS bond bound after merging two child subspaces of dimension at most `count` and bond at
most `ldTreeNodeBond q width count xi`. -/
noncomputable def ldTreeMergeBond (q width count : ℕ) (xi : ℝ) : ℕ :=
  count * count * max 1 (ldTreeNodeBond q width count xi)

/-- Open-MPS bond bound after applying all length-`power` words in at most `Dmax` interval MPOs
of bond at most `Bop` to a sample of dimension at most `s` and bond at most `ldTreeMergeBond`. -/
noncomputable def ldTreeWordImageBond (q width Dmax Bop power s count : ℕ) (xi : ℝ) : ℕ :=
  Dmax ^ power * s * (Bop ^ power * ldTreeMergeBond q width count xi)

/-- Declared cost of the five queries issued at one internal long node of `ldMergeTreeProgram`. -/
noncomputable def ldMergeNodeCost (L q width Dmax Bop power s count : ℕ) (xi : ℝ) : ℕ :=
  let Bnode := ldTreeNodeBond q width count xi
  let Bmerge := ldTreeMergeBond q width count xi
  let Bword := ldTreeWordImageBond q width Dmax Bop power s count xi
  mergeSubspacesCost L q count count Bnode Bnode +
  sampleSubspaceCost L q (count * count) Bmerge s +
  generateMPOCost L q Dmax Bop +
  applyWordFamilyCost L q Dmax Bop power s Bmerge +
  collectiveTrimCost L q count Bword

/-- Explicit declared-cost upper bound for `ldAlgorithmProgram`. -/
noncomputable def ldAlgorithmCostBound (L q width Dmax Bop power s count τ : ℕ)
    (xi : ℝ) (Bout : ℕ) : ℕ :=
  let Bnode := ldTreeNodeBond q width count xi
  let BrefIn := max Bnode Bout
  max 1 L * (leafSpaceCost q width + ldMergeNodeCost L q width Dmax Bop power s count xi) +
  τ * (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn +
    collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn)) +
  ritzExtractCost L q count Bout

/-- Balanced recursive query program computing the `D s²`-bounded low-density merge tree on
`[p, r)` at Haar sample `U`. Independent of the oracle. ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, `fig:merge-prime`, and Theorem 6.3 (`t:alg2`). -/
noncomputable def ldMergeTreeProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :=
  if hshort : r - p ≤ width then
    FreeM.lift (ALVVQuery.leafSpace p r hpr hrL width)
  else
    let k := p + (r - p) / 2
    have hpk : p ≤ k := by omega
    have hkr : k ≤ r := by omega
    let Bnode := ldTreeNodeBond q width count xi
    let Bmerge := ldTreeMergeBond q width count xi
    let Bword := ldTreeWordImageBond q width Dmax Bop power s count xi
    do
      let S1 ← ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        U p k hpk (hkr.trans hrL)
      let S2 ← ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        U k r hkr hrL
      let W ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL count count Bnode Bnode S1 S2)
      let Samp ← FreeM.lift (ALVVQuery.sampleSubspace p r hpr hrL (count * count) Bmerge s W
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)))
      let fam ← FreeM.lift (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD Dmax Bop)
      let V ← FreeM.lift (ALVVQuery.applyWordFamily p r hpr hrL Dmax Bop power s Bmerge
        fam.1 fam.2 Samp)
      FreeM.lift (ALVVQuery.collectiveTrim p r hpr hrL count Bword xi V)
termination_by r - p
decreasing_by all_goals omega

/-- Query program executing `τ` steps of the exact 2-local affine filter `Kmat` and collective
trimming `Trim_{xiR}` on the full chain `[0, L)`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1634–1640. -/
noncomputable def ldFilterTrimLoopProgram {L q : ℕ}
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (count BrefIn : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    ℕ → ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
  | 0 => pure S₀
  | t + 1 => do
      let St ← ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ t
      let Vt ← FreeM.lift (ALVVQuery.applyAffineFilter (q ^ 2 + 2) count BrefIn Kmat St)
      FreeM.lift (ALVVQuery.collectiveTrim 0 L (Nat.zero_le L) le_rfl count
        ((q ^ 2 + 2) * BrefIn) xiR Vt)

/-- Complete deterministic CSLib `FreeM` query program for the ALVV low-density algorithm:
merge tree on `[0, L)`, `τ`-step affine filter-and-trim root refinement, and orthonormal Ritz
extraction of `kOut` states. ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.3
(`t:alg2`, lines 1869–1878). -/
noncomputable def ldAlgorithmProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    (U : IntervalSamplingChoices L q) :
    ALVVProgram L q (Fin kOut → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let BrefIn := max (ldTreeNodeBond q width count xi) Bout
  do
    let S₀ ← ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
      U 0 L (Nat.zero_le L) le_rfl
    let R ← ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count BrefIn xiR S₀ τ
    FreeM.lift (ALVVQuery.ritzExtract count Bout kOut Φ.hamiltonian hRaw R)

end ProgramDefinitions

section ValidOracleEvaluationAndBonds

/-- Number of MPOs returned by oracle `o` at long interval `J`. -/
def oracleFamilyN {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) : ℕ :=
  (o (ALVVQuery.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1
    hq Φ h0 w etaLD Dmax Bop)).1

/-- Matrix family returned by oracle `o` at long interval `J`. -/
def oracleFamilyW {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFamilyN width o hq Φ h0 w etaLD Dmax Bop J) →
      Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ :=
  (o (ALVVQuery.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1
    hq Φ h0 w etaLD Dmax Bop)).2

/-- Continuous linear maps associated with the oracle's matrix family at long interval `J`. -/
noncomputable def oracleFamilyCLM {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFamilyN width o hq Φ h0 w etaLD Dmax Bop J) →
      EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
  fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (oracleFamilyW width o hq Φ h0 w etaLD Dmax Bop J i)

/-- Under any valid oracle `o`, evaluating `ldMergeTreeProgram` yields the balanced canonical
word-trim tree powered by `o`'s soft-`Generate` MPO families. -/
theorem eval_ldMergeTreeProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        U p r hpr hrL) =
      balancedIntervalSpace
        (canonicalWordTrimOperation
          (oracleFamilyN width o hq Φ h0 w etaLD Dmax Bop)
          (oracleFamilyCLM width o hq Φ h0 w etaLD Dmax Bop) power s xi U)
        width hwidth p r := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        U p r hpr hrL) =
      balancedIntervalSpace
        (canonicalWordTrimOperation
          (oracleFamilyN width o hq Φ h0 w etaLD Dmax Bop)
          (oracleFamilyCLM width o hq Φ h0 w etaLD Dmax Bop) power s xi U)
        width hwidth p r from this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ldMergeTreeProgram, balancedIntervalSpace]
    split_ifs with hshort
    · rw [FreeM.eval_lift, ho.leafSpace]
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have ih1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have ih2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
        FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift,
        FreeM.eval_lift, ih1, ih2, ho.mergeSubspaces, ho.sampleSubspace, ho.applyWordFamily,
        ho.collectiveTrim]
      set op := canonicalWordTrimOperation
        (oracleFamilyN width o hq Φ h0 w etaLD Dmax Bop)
        (oracleFamilyCLM width o hq Φ h0 w etaLD Dmax Bop) power s xi U
      set S1 := balancedIntervalSpace op width hwidth p (p + (r - p) / 2)
      set S2 := balancedIntervalSpace op width hwidth (p + (r - p) / 2) r
      have hlong : width < r - p := by omega
      have hop : op p (p + (r - p) / 2) r hpk hkr S1 S2 =
          canonicalSampledIntervalWordTrim L q p r
            (oracleFamilyCLM width o hq Φ h0 w etaLD Dmax Bop ⟨(p, r), hpk.trans hkr, hrL, hlong⟩)
            power s xi (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2)
            (U (⟨p, by omega⟩, ⟨r, by omega⟩)) := by
        dsimp only [op, canonicalWordTrimOperation, independentIntervalOperation]
        rw [dite_eq_left_of_eq_true (eq_true hrL), dite_eq_left_of_eq_true (eq_true hlong)]
        rfl
      rw [hop]
      rfl

/-- Under any valid oracle `o`, evaluating `ldFilterTrimLoopProgram` yields
`fullIntervalFilterTrimIterate` for `Matrix.toEuclideanCLM Kmat`. -/
theorem eval_ldFilterTrimLoopProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (count BrefIn : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (τ : ℕ) :
    FreeM.eval o (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ τ) =
      fullIntervalFilterTrimIterate L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat) xiR S₀ τ := by
  induction τ with
  | zero => rfl
  | succ t ih =>
    dsimp only [ldFilterTrimLoopProgram]
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift, ih,
      ho.applyAffineFilter, ho.collectiveTrim]
    rfl

/-- **Unconditional MPS and MPO bond certification of `ldMergeTreeProgram`.** Under every valid
oracle `o` and every Haar sample `U`, every query issued by `ldMergeTreeProgram` obeys
`ALVVQuery.IsBondBounded` (certifying both MPS vector bonds and `Generate` MPO operator bonds),
and the output subspace has dimension at most `count` and open-MPS bond at most
`ldTreeNodeBond q width count xi`. -/
theorem forallQueries_isBondBounded_ldMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD)
    {width : ℕ} (hwidth_eq : 4 * softLDTreeEll q w etaLD = width) (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ Dmax)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
      U p r hpr hrL
    let out := FreeM.eval o prog
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
        (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
          U p r hpr hrL) ∧
        Module.finrank ℂ (↥(FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop
          power s count xi U p r hpr hrL))) ≤ count ∧
        ∀ v ∈ FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s
          count xi U p r hpr hrL),
          IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v from
    this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ldMergeTreeProgram]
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
      set S1 := FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s
        count xi U p (p + (r - p) / 2) hpk (hkr.trans hrL))
      set S2 := FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s
        count xi U (p + (r - p) / 2) r hkr hrL)
      set W := adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2
      have hdimW : Module.finrank ℂ W ≤ count * count :=
        (finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans (Nat.mul_le_mul hdim1 hdim2)
      have hBW : ∀ v ∈ W, IsIntervalOpenMPS hpr hrL (ldTreeMergeBond q width count xi) v := by
        intro v hv
        simpa only [ldTreeMergeBond, max_self] using
          isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL hdim1 hdim2 hB1 hB2 hv
      set Samp := canonicalIntervalRangeSample L q p r s W (U (⟨p, by omega⟩, ⟨r, by omega⟩))
      have hdimS : Module.finrank ℂ Samp ≤ s := finrank_canonicalIntervalRangeSample L q p r s W _
      have hBS : ∀ v ∈ Samp, IsIntervalOpenMPS hpr hrL (ldTreeMergeBond q width count xi) v :=
        fun v hv ↦ hBW v (canonicalIntervalRangeSample_le W _ hv)
      have hlong_ell : 4 * softLDTreeEll q w etaLD < r - p := by omega
      obtain ⟨hfamN, hfamB, _⟩ := ho.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD Dmax Bop
        hw heta hlong_ell h1 hD hB
      set fam := o (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD Dmax Bop)
      set V := ⨆ i, Samp.map (wordFamily
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.2 j)) power i).toLinearMap
      have hdimV : Module.finrank ℂ V ≤ count := by
        have h1V := Submodule.finrank_iSup_map_le_card_mul Samp
          (fun i ↦ (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.2 j)) power
            i).toLinearMap)
        simp only [Fintype.card_fin] at h1V
        exact h1V.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hfamN power) hdimS).trans hcount)
      have hBV : ∀ v ∈ V,
          IsIntervalOpenMPS hpr hrL (ldTreeWordImageBond q width Dmax Bop power s count xi) v := by
        intro v hv
        exact IsOpenMPS.mono (isIntervalOpenMPS_iSup_wordFamily hpr hrL fam.2 hfamB hdimS hBS hv)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right s (Nat.pow_le_pow_left hfamN power)))
      have hspan : IsIntervalSpanWithRankBound L q p r count xi
          (intervalTrimSubspace L q p r xi (fun i ↦
            ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))) :=
        isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ V) hdimV
      refine ⟨?_, ?_, ?_⟩
      · rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
          ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
          ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
          ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift,
          ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift,
          ALVVQuery.forallQueries_lift, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift,
          FreeM.eval_lift, ho.mergeSubspaces, ho.sampleSubspace, ho.applyWordFamily]
        exact ⟨hQ1, hQ2, ⟨hdim1, hdim2, hB1, hB2⟩, ⟨hdimW, hBW⟩, trivial,
          ⟨hfamN, hfamB, hdimS, hBS⟩, ⟨hxi, hdimV, hBV⟩⟩
      · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
          FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift,
          FreeM.eval_lift, ho.mergeSubspaces, ho.sampleSubspace, ho.applyWordFamily,
          ho.collectiveTrim]
        exact (finrank_intervalTrimSubspace_le L q p r xi _).trans hdimV
      · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
          FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift, FreeM.eval_lift,
          FreeM.eval_lift, ho.mergeSubspaces, ho.sampleSubspace, ho.applyWordFamily,
          ho.collectiveTrim]
        intro v hv
        exact IsOpenMPS.mono (isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxi hpr hrL hspan hv)
          (le_max_right _ _)

/-- **Unconditional MPS and MPO bond certification of `ldFilterTrimLoopProgram`.** Under every
valid oracle `o`, every step applies the constant-bond MPO `Kmat` and collectively trims within
dimension `count` and bond `Bout = count * ⌈count / xiR²⌉₊`. -/
theorem forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : IsOpenMPS L (q * q) (q ^ 2 + 2) (fun w ↦ Kmat
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)))
    {count BrefIn : ℕ} {xiR : ℝ} (hxiR : 0 < xiR)
    (hBout_le : count * ⌈(count : ℝ) / xiR ^ 2⌉₊ ≤ BrefIn)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
    (hdim0 : Module.finrank ℂ S₀ ≤ count)
    (hB0 : ∀ v ∈ S₀, IsIntervalOpenMPS (Nat.zero_le L) le_rfl BrefIn v) (τ : ℕ) :
    let prog := ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ τ
    let out := FreeM.eval o prog
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      (∀ v ∈ out, IsIntervalOpenMPS (Nat.zero_le L) le_rfl BrefIn v) ∧
      (1 ≤ τ → ∀ v ∈ out,
        IsIntervalOpenMPS (Nat.zero_le L) le_rfl (count * ⌈(count : ℝ) / xiR ^ 2⌉₊) v) := by
  induction τ with
  | zero =>
    exact ⟨trivial, hdim0, hB0, fun h ↦ absurd h (by decide)⟩
  | succ t ih =>
    obtain ⟨hQt, hdimt, hBt, _⟩ := ih
    set St := FreeM.eval o (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ t)
    set Vt := St.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
    have hdimV : Module.finrank ℂ Vt ≤ count := (Submodule.finrank_map_le _ St).trans hdimt
    have hBV : ∀ v ∈ Vt, IsIntervalOpenMPS (Nat.zero_le L) le_rfl ((q ^ 2 + 2) * BrefIn) v := by
      rintro _ ⟨v, hv, rfl⟩
      exact isIntervalOpenMPS_fullIntervalFilter Kmat hK (hBt v hv)
    have hspan : IsIntervalSpanWithRankBound L q 0 L count xiR
        (intervalTrimSubspace L q 0 L xiR (fun i ↦
          ((stdOrthonormalBasis ℂ Vt) i : EuclideanSpace ℂ (interval L 0 L → Fin q)))) :=
      isIntervalSpanWithRankBound_intervalTrimSubspace hxiR (stdOrthonormalBasis ℂ Vt) hdimV
    dsimp only [ldFilterTrimLoopProgram]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind,
        ALVVQuery.forallQueries_lift, ALVVQuery.forallQueries_lift, FreeM.eval_lift,
        ho.applyAffineFilter]
      exact ⟨hQt, ⟨hK, hdimt, hBt⟩, ⟨hxiR, hdimV, hBV⟩⟩
    · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
        ho.applyAffineFilter, ho.collectiveTrim]
      exact (finrank_intervalTrimSubspace_le L q 0 L xiR _).trans hdimV
    · rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
        ho.applyAffineFilter, ho.collectiveTrim]
      intro v hv
      exact IsOpenMPS.mono
        (isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxiR (Nat.zero_le L) le_rfl hspan hv)
        hBout_le
    · intro _
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
        ho.applyAffineFilter, ho.collectiveTrim]
      intro v hv
      exact isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxiR (Nat.zero_le L) le_rfl hspan hv

/-- **Unconditional MPS and MPO bond certification of the full `ldAlgorithmProgram`.** -/
theorem forallQueries_isBondBounded_ldAlgorithmProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD)
    {width : ℕ} (hwidth_eq : 4 * softLDTreeEll q w etaLD = width) (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ Dmax)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (A : ℝ) {τ Bout kOut : ℕ} {xiR : ℝ} (hτ : 1 ≤ τ) (hxiR : 0 < xiR)
    (hBout_eq : Bout = count * ⌈(count : ℝ) / xiR ^ 2⌉₊)
    (U : IntervalSamplingChoices L q) :
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
      (ldAlgorithmProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        A τ Bout kOut xiR U) := by
  obtain ⟨hQtree, hdim0, hB0⟩ := forallQueries_isBondBounded_ldMergeTreeProgram_of_valid ho hq Φ
    h0 h1 hw heta hwidth_eq hwidth hD hB hleaf hcount hxi U 0 L (Nat.zero_le L) le_rfl
  let BrefIn := max (ldTreeNodeBond q width count xi) Bout
  have hK := isOpenMPS_affineFilterMatrix (by omega : 1 ≤ q) Φ A
  have hBout_le : count * ⌈(count : ℝ) / xiR ^ 2⌉₊ ≤ BrefIn := by
    rw [← hBout_eq]; exact le_max_right _ _
  obtain ⟨hQloop, hdimR, _, hBR⟩ := forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid
    ho (affineFilterMatrix Φ A) hK hxiR hBout_le _ hdim0
    (fun v hv ↦ IsOpenMPS.mono (hB0 v hv) (le_max_left _ _)) τ
  dsimp only [ldAlgorithmProgram]
  rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_lift]
  exact ⟨hQtree, hQloop, hdimR, fun v hv ↦ by rw [hBout_eq]; exact hBR hτ v hv⟩

/-- Unconditional declared-cost upper bound for `ldMergeTreeProgram` under **every** oracle `o`. -/
theorem cost_ldMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost
        (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
          U p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width +
        ldMergeNodeCost L q width Dmax Bop power s count xi) := by
  let Cleaf := leafSpaceCost q width
  let Cnode := ldMergeNodeCost L q width Dmax Bop power s count xi
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.cost o ALVVQuery.queryCost
          (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
            U p r hpr hrL) + Cnode ≤
        max 1 (r - p) * (Cleaf + Cnode) from
    Nat.le_of_add_right_le (hstrong (r - p) p r hpr hrL rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ldMergeTreeProgram]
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
      rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind,
        FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_lift, FreeM.cost_lift, FreeM.cost_lift,
        FreeM.cost_lift]
      dsimp only [ALVVQuery.queryCost]
      have hsum : mergeSubspacesCost L q count count (ldTreeNodeBond q width count xi)
            (ldTreeNodeBond q width count xi) +
          (sampleSubspaceCost L q (count * count) (ldTreeMergeBond q width count xi) s +
            (generateMPOCost L q Dmax Bop +
              (applyWordFamilyCost L q Dmax Bop power s (ldTreeMergeBond q width count xi) +
                collectiveTrimCost L q count
                  (ldTreeWordImageBond q width Dmax Bop power s count xi)))) = Cnode := by
        dsimp only [Cnode, ldMergeNodeCost]; omega
      omega

/-- Exact declared cost of `ldFilterTrimLoopProgram` under **every** oracle `o`. -/
theorem cost_ldFilterTrimLoopProgram_eq {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (count BrefIn : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (τ : ℕ) :
    FreeM.cost o ALVVQuery.queryCost (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ τ) =
      τ * (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn +
        collectiveTrimCost L q count ((q ^ 2 + 2) * BrefIn)) := by
  induction τ with
  | zero => simp [ldFilterTrimLoopProgram]
  | succ t ih =>
    dsimp only [ldFilterTrimLoopProgram]
    rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_lift, ih]
    dsimp only [ALVVQuery.queryCost]
    exact (Nat.add_one_mul t _).symm

/-- Unconditional declared-cost upper bound for `ldAlgorithmProgram` under **every** oracle `o`. -/
theorem cost_ldAlgorithmProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    (U : IntervalSamplingChoices L q) :
    FreeM.cost o ALVVQuery.queryCost
        (ldAlgorithmProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
          A τ Bout kOut xiR U) ≤
      ldAlgorithmCostBound L q width Dmax Bop power s count τ xi Bout := by
  dsimp only [ldAlgorithmProgram, ldAlgorithmCostBound]
  rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_lift, cost_ldFilterTrimLoopProgram_eq]
  dsimp only [ALVVQuery.queryCost]
  have htree := cost_ldMergeTreeProgram_le o hq Φ h0 w etaLD width hwidth Dmax Bop power s count
    xi U 0 L (Nat.zero_le L) le_rfl
  rw [Nat.sub_zero] at htree
  omega

end ValidOracleEvaluationAndBonds

end TNLean.MPS.AreaLaw.ALVV
