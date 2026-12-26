/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
public import QICLean.ManyBody.Hamiltonian.Models

/-!
# CSLib `FreeM` merge-tree and Step 3 refinement programs for the frustration-free algorithm

This module instantiates the shared `genericMergeTreeProgram` / `wordTrimNodeStep` /
`treeFilterRitzProgram` engine of `LDTreeProgram.lean` to the concrete deterministic CSLib
`FreeM (ALVVQuery L q)` query programs for the ALVV unique frustration-free ground-state algorithm
(ALVV, arXiv:1602.08828v2, Theorem `t:aisff`, lines 1580–1609, and Theorem `t:unique`, lines
1829–1855):

- `ffMergeTreeProgram`: the balanced recursive `D s²`-bounded merge tree powered by half-scale
  frustration-free improving MPO families (`ALVVQuery.generateFFMPOFamily`, reusing
  `ldTreeNodeBond`, `ldTreeMergeBond`, `ldTreeWordImageBond`, and `ldMergeNodeCost`).
- `ffAlgorithmProgram`: composes `ffMergeTreeProgram`, the `τ`-step affine filter-and-trim loop
  `ldFilterTrimLoopProgram`, and `ALVVQuery.ritzExtract` (at `kOut = 1`).
- `eval_ffMergeTreeProgram_of_valid`: identifies `FreeM.eval o (ffMergeTreeProgram ... U)` with
  `balancedIntervalSpace` for `canonicalWordTrimOperation` powered by `o`'s half-scale families.
- `forallQueries_isBondBounded_ffMergeTreeProgram_of_valid` and
  `forallQueries_isBondBounded_ffAlgorithmProgram_of_valid`: unconditional MPS and MPO bond
  certification for every valid oracle `o` and every Haar sample `U`.
- `cost_ffMergeTreeProgram_le` and `cost_ffAlgorithmProgram_le`: unconditional declared-cost
  upper bounds (reusing `ldMergeNodeCost` and `ldAlgorithmCostBound`) for every oracle `o`.

**Scope restriction (cost model):** `cost_ffMergeTreeProgram_le` and `cost_ffAlgorithmProgram_le`
charge declared textbook polynomial query costs in exact arithmetic rather than bit-level running
time; see `docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section FFProgramDefinitions

/-- Balanced recursive query program computing the `D s²`-bounded frustration-free merge tree on
`[p, r)` at Haar sample `U` using `ALVVQuery.generateFFMPOFamily`. Independent of the oracle.
ALVV, arXiv:1602.08828v2, Theorem `t:aisff` and Theorem `t:unique`, lines 1829–1855. -/
noncomputable def ffMergeTreeProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :=
  genericMergeTreeProgram width hwidth
    (wordTrimNodeStep width Dmax Bop power s count xi U
      (fun p r hpr hrL ↦ ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop))
    p r hpr hrL

/-- Complete deterministic CSLib `FreeM` query program for the ALVV unique frustration-free
ground-state algorithm: half-scale merge tree on `[0, L)`, `τ`-step affine filter-and-trim root
refinement (`ldFilterTrimLoopProgram`), and orthonormal Ritz extraction of `1` state. ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
noncomputable def ffAlgorithmProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout : ℕ) (xiR : ℝ)
    (U : IntervalSamplingChoices L q) :
    ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :=
  treeFilterRitzProgram Φ h0 count (ldTreeNodeBond q width count xi) A τ Bout 1 xiR
    (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U 0 L
      (Nat.zero_le L) le_rfl)

end FFProgramDefinitions

section FFEvaluationBondAndCost

/-- Number of half-scale frustration-free MPOs returned by oracle `o` at long interval `J`. -/
def oracleFFFamilyN {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) : ℕ :=
  (o (ALVVQuery.generateFFMPOFamily J.val.fst J.val.snd J.property.left J.property.right.left
    hq Φ h0 γ Dmax Bop)).fst

/-- Matrix family returned by oracle `o` at long interval `J` for `generateFFMPOFamily`. -/
def oracleFFFamilyW {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop J) →
      Matrix (interval L J.val.fst J.val.snd → Fin q)
        (interval L J.val.fst J.val.snd → Fin q) ℂ :=
  (o (ALVVQuery.generateFFMPOFamily J.val.fst J.val.snd J.property.left J.property.right.left
    hq Φ h0 γ Dmax Bop)).snd

/-- Continuous linear maps associated with the oracle's half-scale MPO family at `J`. -/
noncomputable def oracleFFFamilyCLM {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop J) →
      EuclideanSpace ℂ (interval L J.val.fst J.val.snd → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.fst J.val.snd → Fin q) :=
  fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (oracleFFFamilyW width o hq Φ h0 γ Dmax Bop J i)

/-- Under any valid oracle `o`, evaluating `ffMergeTreeProgram` yields the balanced canonical
word-trim tree powered by `o`'s half-scale frustration-free MPO families. -/
theorem eval_ffMergeTreeProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
        U p r hpr hrL) =
      balancedIntervalSpace
        (canonicalWordTrimOperation
          (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop)
          (oracleFFFamilyCLM width o hq Φ h0 γ Dmax Bop) power s xi U)
        width hwidth p r :=
  eval_wordTrimMergeTreeProgram_of_valid ho width hwidth Dmax Bop power s count xi U
    (fun p r hpr hrL ↦ ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
    p r hpr hrL

/-- **Unconditional MPS and MPO bond certification of `ffMergeTreeProgram`.** -/
theorem forallQueries_isBondBounded_ffMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hff : ∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧
      Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z))
    {width : ℕ} (hwidth_eq : 4 * ffHalfScaleEll q γ = width) (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : ffHalfScaleCount q γ ≤ Dmax) (hB : ffHalfScaleMPOBond q γ ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U p r hpr hrL
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v :=
  forallQueries_isBondBounded_wordTrimMergeTreeProgram_of_valid ho (by omega) width hwidth
    hleaf hcount hxi U
    (fun p r hpr hrL ↦ ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
    (fun _ _ _ _ ↦ trivial)
    (fun p r hpr hrL hlong ↦
      let ⟨hN, hBnd, _⟩ := ho.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop
        hγ (by omega) h1 hff hD hB
      ⟨hN, hBnd⟩)
    p r hpr hrL

/-- **Unconditional MPS and MPO bond certification of the full `ffAlgorithmProgram`.** -/
theorem forallQueries_isBondBounded_ffAlgorithmProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hff : ∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧
      Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z))
    {width : ℕ} (hwidth_eq : 4 * ffHalfScaleEll q γ = width) (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : ffHalfScaleCount q γ ≤ Dmax) (hB : ffHalfScaleMPOBond q γ ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (A : ℝ) {τ Bout : ℕ} {xiR : ℝ} (hτ : 1 ≤ τ) (hxiR : 0 < xiR)
    (hBout_eq : Bout = count * ⌈(count : ℝ) / xiR ^ 2⌉₊)
    (U : IntervalSamplingChoices L q) :
    ForallQueries o ALVVQuery.IsBondBounded
      (ffAlgorithmProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi A τ Bout xiR U) :=
  forallQueries_isBondBounded_treeFilterRitz_of_valid ho (by omega) Φ h0 A hτ hxiR hBout_eq
    (forallQueries_isBondBounded_ffMergeTreeProgram_of_valid ho hq Φ h0 h1 hγ hff hwidth_eq
      hwidth hD hB hleaf hcount hxi U 0 L (Nat.zero_le L) le_rfl)

/-- Unconditional declared-cost upper bound for `ffMergeTreeProgram` under **every** oracle `o`. -/
theorem cost_ffMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost
        (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width +
        ldMergeNodeCost L q width Dmax Bop power s count xi) :=
  cost_wordTrimMergeTreeProgram_le o width hwidth Dmax Bop power s count xi U
    (fun p r hpr hrL ↦ ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
    (fun _ _ _ _ ↦ rfl) p r hpr hrL

/-- Unconditional declared-cost upper bound for `ffAlgorithmProgram` under **every** oracle `o`. -/
theorem cost_ffAlgorithmProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout : ℕ) (xiR : ℝ)
    (U : IntervalSamplingChoices L q) :
    FreeM.cost o ALVVQuery.queryCost
        (ffAlgorithmProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi A τ Bout xiR U) ≤
      ldAlgorithmCostBound L q width Dmax Bop power s count τ xi Bout :=
  cost_treeFilterRitz_le o Φ h0 width count (ldTreeNodeBond q width count xi)
    (ldMergeNodeCost L q width Dmax Bop power s count xi) A τ Bout 1 xiR
    (by
      simpa only [Nat.sub_zero] using cost_ffMergeTreeProgram_le o hq Φ h0 γ width hwidth Dmax
        Bop power s count xi U 0 L (Nat.zero_le L) le_rfl)

end FFEvaluationBondAndCost

end TNLean.MPS.AreaLaw.ALVV
