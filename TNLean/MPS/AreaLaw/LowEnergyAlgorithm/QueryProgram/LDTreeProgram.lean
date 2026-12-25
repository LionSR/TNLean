/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyTreeProgram
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimCore
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterIteration
public import TNLean.MPS.AreaLaw.QueryProgram.ForallQueries
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Analysis.Subspace.FamilyImage

/-!
# CSLib `FreeM` merge-tree and Step 3 refinement programs for the ALVV low-density algorithm

This module defines the parameterized balanced recursive merge-tree engine
(`genericMergeTreeProgram`, `wordTrimNodeStep`, `treeFilterRitzProgram`) and its three generic
induction theorems (evaluation, unconditional MPS/MPO bond certification, and declared cost),
which serve the frustration-free algorithm (`ffMergeTreeProgram`, `FFTreeProgram.lean`), and
instantiates `energyMergeTreeProgram`, whose merges also compute the energy estimates, to the
concrete deterministic CSLib `FreeM (ALVVQuery L q)` query programs
for the ALVV low-density algorithm (ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
`fig:merge-prime`, Theorem `t:aisgaplessefficient`, and Theorem 6.3 `t:alg2`):

- `sampleWordTrimProgram`: one round of a merge, which samples, applies all words of a fixed length
  and trims. All three algorithms use it: the low-density and the frustration-free one once per
  merge, with long words; the one for degenerate ground spaces (`DGTreeProgram.lean`) in `c + 1`
  rounds with words of length one. The reason why neither schedule serves both is given there.
- `ldMergeTreeProgram`: the balanced recursive `D s²`-bounded merge tree powered by fourth-order
  soft-truncated `Generate` MPO families (`ALVVQuery.generateMPOFamily`), with the energy estimate
  of every interval.
- `ldFilterTrimLoopProgram`: the `τ`-step Step 3 loop applying the exact 2-local affine filter
  `K = 1 - A⁻¹ • H` (open-MPO bond `≤ q² + 2`) and collective trimming `Trim_{ξ_R}`.
- `ldAlgorithmProgram`: the full program composing `ldMergeTreeProgram`, `ldFilterTrimLoopProgram`,
  and `ALVVQuery.ritzExtract`.

For **every** valid oracle `o` (`ALVVQuery.IsValidOracle o`) and **every** Haar sample
`U : IntervalSamplingChoices L q`:
1. `eval_ldMergeTreeProgram_of_valid` identifies `FreeM.eval o (ldMergeTreeProgram ... U)` with
   the merge tree with energy estimates powered by `o`'s soft-`Generate` MPO families, and
   `eval_ldFilterTrimLoopProgram_of_valid` identifies `FreeM.eval o (ldFilterTrimLoopProgram ...)`
   with `fullIntervalFilterTrimIterate`.
2. `forallQueries_isBondBounded_ldAlgorithmProgram_of_valid` certifies both input open-MPS vector
   bonds and open-MPO operator bonds (`Generate` families and the Step 3 affine filter) at every
   query.
3. `cost_ldAlgorithmProgram_le` bounds `FreeM.cost o ALVVQuery.queryCost` by
   `ldAlgorithmCostBound` plus the cost of the energy estimates,
   unconditionally for every oracle `o` and every `U`.

**Scope restriction (cost model):** the cost bounds (`ldMergeNodeCost`, `ldAlgorithmCostBound`,
`cost_genericMergeTreeProgram_le`, `cost_ldMergeTreeProgram_le`, `cost_ldFilterTrimLoopProgram_eq`,
and `cost_ldAlgorithmProgram_le`) charge declared textbook polynomial query costs in exact
arithmetic rather than a bit-level running time or floating-point implementation; see
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section GenericMergeTreeEngine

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

/-- Internal long-node step type for `genericMergeTreeProgram`. -/
abbrev MergeTreeNodeStep (L q width : ℕ) :=
  (p k r : ℕ) → p ≤ k → k ≤ r → r ≤ L → width < r - p →
    Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)) →
    Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)) →
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))

/-- Interval MPO-family query constructor type of `ffMergeTreeProgram`. -/
abbrev IntervalMPOGenQuery (L q : ℕ) :=
  (p r : ℕ) → p ≤ r → r ≤ L →
    ALVVQuery L q (Σ n : ℕ, Fin n →
      Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)

/-- Parameterized balanced recursive merge-tree query program on `[p, r)`: initializes leaves of
length `r - p ≤ width` with `ALVVQuery.leafSpace` and combines recursive child subspaces `S1, S2`
on `[p, k)` and `[k, r)` via `nodeStep`. Core of `ffMergeTreeProgram` (ALVV, arXiv:1602.08828v2,
Figure `fig:algo1` and Theorem 6.2), where no energy estimates are needed. -/
noncomputable def genericMergeTreeProgram {L q : ℕ} (width : ℕ) (hwidth : 1 ≤ width)
    (nodeStep : MergeTreeNodeStep L q width) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :=
  if hshort : r - p ≤ width then
    FreeM.lift (ALVVQuery.leafSpace p r hpr hrL width)
  else
    let k := p + (r - p) / 2
    have hpk : p ≤ k := by omega
    have hkr : k ≤ r := by omega
    do
      let S1 ← genericMergeTreeProgram width hwidth nodeStep p k hpk (hkr.trans hrL)
      let S2 ← genericMergeTreeProgram width hwidth nodeStep k r hkr hrL
      nodeStep p k r hpk hkr hrL (by omega) S1 S2
termination_by r - p
decreasing_by all_goals omega

/-- Generic valid-oracle evaluation theorem for `genericMergeTreeProgram`: if `nodeStep` evaluates
to `op` on every long interval `width < r - p`, then `genericMergeTreeProgram` evaluates to
`balancedIntervalSpace op width hwidth p r`. -/
theorem eval_genericMergeTreeProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (width : ℕ) (hwidth : 1 ≤ width)
    (nodeStep : MergeTreeNodeStep L q width) (op : IntervalMergeOperation L q)
    (hstep : ∀ p k r (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L) (hlong : width < r - p) S1 S2,
      FreeM.eval o (nodeStep p k r hpk hkr hrL hlong S1 S2) = op p k r hpk hkr S1 S2)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL) =
      balancedIntervalSpace op width hwidth p r := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.eval o (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL) =
        balancedIntervalSpace op width hwidth p r from this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [genericMergeTreeProgram, balancedIntervalSpace]
    split_ifs with hshort
    · rw [FreeM.eval_lift, ho.leafSpace]
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have ih1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have ih2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      rw [FreeM.eval_bind, FreeM.eval_bind, ih1, ih2, hstep]

/-- Generic unconditional MPS and MPO bond certification for `genericMergeTreeProgram`. -/
theorem forallQueries_isBondBounded_genericMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 1 ≤ q)
    (width : ℕ) (hwidth : 1 ≤ width) (nodeStep : MergeTreeNodeStep L q width)
    {dOut Bnode : ℕ} (hleaf : q ^ width ≤ dOut) (hBleaf : q ^ width ≤ Bnode)
    (hstep : ∀ p k r (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L) (hlong : width < r - p)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))),
      Module.finrank ℂ S1 ≤ dOut → Module.finrank ℂ S2 ≤ dOut →
      (∀ v ∈ S1, IsIntervalOpenMPS hpk (hkr.trans hrL) Bnode v) →
      (∀ v ∈ S2, IsIntervalOpenMPS hkr hrL Bnode v) →
      let prog := nodeStep p k r hpk hkr hrL hlong S1 S2
      let out := FreeM.eval o prog
      ForallQueries o ALVVQuery.IsBondBounded prog ∧
        Module.finrank ℂ out ≤ dOut ∧
        ∀ v ∈ out, IsIntervalOpenMPS (hpk.trans hkr) hrL Bnode v)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := genericMergeTreeProgram width hwidth nodeStep p r hpr hrL
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ dOut ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL Bnode v := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      ForallQueries o ALVVQuery.IsBondBounded
        (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL) ∧
        Module.finrank ℂ (↥(FreeM.eval o
          (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL))) ≤ dOut ∧
        ∀ v ∈ FreeM.eval o (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL),
          IsIntervalOpenMPS hpr hrL Bnode v from this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [genericMergeTreeProgram]
    by_cases hshort : r - p ≤ width
    · rw [dite_eq_left_of_eq_true (eq_true hshort)]
      refine ⟨by simpa [ALVVQuery.IsBondBounded] using hshort, ?_, ?_⟩
      · rw [FreeM.eval_lift, ho.leafSpace, finrank_top, finrank_euclideanSpace, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_congr (intervalShiftOrderIso hpr hrL).toEquiv.symm, Fintype.card_fin]
        exact (Nat.pow_le_pow_right hq hshort).trans hleaf
      · rw [FreeM.eval_lift, ho.leafSpace]
        exact fun v _ ↦ IsOpenMPS.mono (isIntervalOpenMPS_of_mem_top hq hpr hrL hshort v) hBleaf
    · rw [dite_eq_right_of_eq_false (eq_false hshort)]
      have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      obtain ⟨hQ1, hdim1, hB1⟩ := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2)
        hpk (hkr.trans hrL) rfl
      obtain ⟨hQ2, hdim2, hB2⟩ := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r
        hkr hrL rfl
      obtain ⟨hQstep, hdimOut, hBOut⟩ := hstep p (p + (r - p) / 2) r hpk hkr hrL (by omega) _ _
        hdim1 hdim2 hB1 hB2
      refine ⟨by simpa only [forallQueries_bind] using ⟨hQ1, hQ2, hQstep⟩, ?_, ?_⟩
      · rw [FreeM.eval_bind, FreeM.eval_bind]; exact hdimOut
      · rw [FreeM.eval_bind, FreeM.eval_bind]; exact hBOut

/-- Generic unconditional declared-cost upper bound for `genericMergeTreeProgram` under **every**
oracle `o`. -/
theorem cost_genericMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (width : ℕ) (hwidth : 1 ≤ width) (nodeStep : MergeTreeNodeStep L q width) (Cnode : ℕ)
    (hstep : ∀ p k r (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L) (hlong : width < r - p) S1 S2,
      FreeM.cost o ALVVQuery.queryCost (nodeStep p k r hpk hkr hrL hlong S1 S2) ≤ Cnode)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width + Cnode) := by
  let Cleaf := leafSpaceCost q width
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.cost o ALVVQuery.queryCost
          (genericMergeTreeProgram width hwidth nodeStep p r hpr hrL) + Cnode ≤
        max 1 (r - p) * (Cleaf + Cnode) from
    Nat.le_of_add_right_le (hstrong (r - p) p r hpr hrL rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [genericMergeTreeProgram]
    split_ifs with hshort
    · rw [FreeM.cost_lift]
      exact (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (le_max_left 1 _))
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have h1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have h2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      have hm1 : max 1 (p + (r - p) / 2 - p) = p + (r - p) / 2 - p := by omega
      have hm2 : max 1 (r - (p + (r - p) / 2)) = r - (p + (r - p) / 2) := by omega
      have hm : max 1 (r - p) = (p + (r - p) / 2 - p) + (r - (p + (r - p) / 2)) := by omega
      rw [hm1] at h1; rw [hm2] at h2; rw [hm, Nat.add_mul, FreeM.cost_bind, FreeM.cost_bind]
      have hst := hstep p (p + (r - p) / 2) r hpk hkr hrL (by omega)
        (FreeM.eval o (genericMergeTreeProgram width hwidth nodeStep p (p + (r - p) / 2) hpk
          (hkr.trans hrL)))
        (FreeM.eval o (genericMergeTreeProgram width hwidth nodeStep (p + (r - p) / 2) r hkr hrL))
      omega

/-- One round of a merge on `[p, r)`: sample `s` vectors of `W`, apply all words of length `power`
in the operators `fam`, and trim to dimension at most `dOut`. The numbers `dIn` and `BIn` bound the
dimension and the bonds of `W`, and `Bword` bounds the bonds before trimming. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1629–1630. -/
noncomputable def sampleWordTrimProgram {L q : ℕ} (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (dIn BIn s Dmax Bop power dOut Bword : ℕ) (xi : ℝ)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) := do
  let Samp ← FreeM.lift (ALVVQuery.sampleSubspace p r hpr hrL dIn BIn s W u)
  let V ← FreeM.lift (ALVVQuery.applyWordFamily p r hpr hrL Dmax Bop power s BIn fam.1 fam.2 Samp)
  FreeM.lift (ALVVQuery.collectiveTrim p r hpr hrL dOut Bword xi V)

/-- Under a valid oracle, every query of a round is within its declared bounds, and the resulting
space has dimension at most `dOut` and bonds at most `dOut * ⌈dOut / ξ²⌉`. -/
theorem forallQueries_isBondBounded_sampleWordTrimProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    {p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) {dIn BIn s Dmax Bop power dOut Bword : ℕ} {xi : ℝ}
    (hxi : 0 < xi) (hdOut : Dmax ^ power * s ≤ dOut)
    (hBword : Dmax ^ power * s * (Bop ^ power * BIn) ≤ Bword)
    (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hfamN : fam.1 ≤ Dmax) (hfamB : ∀ i, IsIntervalOpenMPO hpr hrL Bop (fam.2 i))
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hdimW : Module.finrank ℂ W ≤ dIn) (hBW : ∀ v ∈ W, IsIntervalOpenMPS hpr hrL BIn v)
    (u : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    let prog := sampleWordTrimProgram p r hpr hrL dIn BIn s Dmax Bop power dOut Bword xi fam W u
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ dOut ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (dOut * ⌈(dOut : ℝ) / xi ^ 2⌉₊) v := by
  set Samp := canonicalIntervalRangeSample L q p r s W u
  have hdimS : Module.finrank ℂ Samp ≤ s := finrank_canonicalIntervalRangeSample L q p r s W _
  have hBS : ∀ v ∈ Samp, IsIntervalOpenMPS hpr hrL BIn v :=
    fun v hv ↦ hBW v (canonicalIntervalRangeSample_le W _ hv)
  set V := ⨆ i, Samp.map (wordFamily
    (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.snd j)) power i).toLinearMap
  have hdimV : Module.finrank ℂ V ≤ dOut := by
    have h1V := Submodule.finrank_iSup_map_le_card_mul Samp
      (fun i ↦ (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fam.snd j)) power
        i).toLinearMap)
    simp only [Fintype.card_fin] at h1V
    exact h1V.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hfamN power) hdimS).trans hdOut)
  have hBV : ∀ v ∈ V, IsIntervalOpenMPS hpr hrL Bword v := by
    intro v hv
    exact IsOpenMPS.mono (isIntervalOpenMPS_iSup_wordFamily hpr hrL fam.snd hfamB hdimS hBS hv)
      ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right s (Nat.pow_le_pow_left hfamN power))).trans hBword)
  have hspan : IsIntervalSpanWithRankBound L q p r dOut xi
      (intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))) :=
    isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ V) hdimV
  have heval : FreeM.eval o (sampleWordTrimProgram p r hpr hrL dIn BIn s Dmax Bop power dOut Bword
      xi fam W u) = intervalTrimSubspace L q p r xi (fun i ↦
        ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q))) := by
    simp only [sampleWordTrimProgram, FreeM.eval_bind, FreeM.eval_lift,
      ho.sampleSubspace, ho.applyWordFamily, ho.collectiveTrim]; rfl
  refine ⟨?_, heval ▸ (finrank_intervalTrimSubspace_le L q p r xi _).trans hdimV,
    fun v hv ↦ isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxi hpr hrL hspan (heval ▸ hv)⟩
  simp only [sampleWordTrimProgram, forallQueries_bind, forallQueries_lift,
    FreeM.eval_lift, ho.sampleSubspace, ho.applyWordFamily]
  exact ⟨⟨hdimW, hBW⟩, ⟨hfamN, hfamB, hdimS, hBS⟩, ⟨hxi, hdimV, hBV⟩⟩

/-- Internal long-node step of the single-round word-trim merge tree
`ffMergeTreeProgram`: tensor-merge children, query `genQuery` for an interval MPO family, and
perform one round `sampleWordTrimProgram`. -/
noncomputable def wordTrimNodeStep {L q : ℕ} (width Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (genQuery : IntervalMPOGenQuery L q) :
    MergeTreeNodeStep L q width :=
  fun p k r hpk hkr hrL _ S1 S2 ↦
    let hpr : p ≤ r := hpk.trans hkr
    let Bnode := ldTreeNodeBond q width count xi
    do
      let W ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL count count Bnode Bnode S1 S2)
      let fam ← FreeM.lift (genQuery p r hpr hrL)
      sampleWordTrimProgram p r hpr hrL (count * count) (ldTreeMergeBond q width count xi) s
        Dmax Bop power count (ldTreeWordImageBond q width Dmax Bop power s count xi) xi fam W
        (U (⟨p, by omega⟩, ⟨r, by omega⟩))

/-- Valid-oracle evaluation of `genericMergeTreeProgram` instantiated with `wordTrimNodeStep`. -/
theorem eval_wordTrimMergeTreeProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ) (U : IntervalSamplingChoices L q)
    (genQuery : IntervalMPOGenQuery L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (genericMergeTreeProgram width hwidth
        (wordTrimNodeStep width Dmax Bop power s count xi U genQuery) p r hpr hrL) =
      balancedIntervalSpace
        (canonicalWordTrimOperation
          (fun J : LongIntervalIndex L width ↦
            (o (genQuery J.val.fst J.val.snd J.property.left J.property.right.left)).fst)
          (fun J i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((o (genQuery J.val.fst J.val.snd J.property.left J.property.right.left)).snd i))
          power s xi U)
        width hwidth p r := by
  refine eval_genericMergeTreeProgram_of_valid ho width hwidth _ _ (fun p k r hpk hkr hrL hlong
    S1 S2 ↦ ?_) p r hpr hrL
  simp only [wordTrimNodeStep, sampleWordTrimProgram, FreeM.eval_bind, FreeM.eval_lift,
    ho.mergeSubspaces, ho.sampleSubspace, ho.applyWordFamily, ho.collectiveTrim,
    canonicalWordTrimOperation, independentIntervalOperation, dite_eq_left_of_eq_true (eq_true hrL),
    dite_eq_left_of_eq_true (eq_true hlong)]
  rfl

/-- Unconditional MPS and MPO bond certification for `genericMergeTreeProgram` instantiated with
`wordTrimNodeStep`. -/
theorem forallQueries_isBondBounded_wordTrimMergeTreeProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 1 ≤ q)
    (width : ℕ) (hwidth : 1 ≤ width) {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (U : IntervalSamplingChoices L q) (genQuery : IntervalMPOGenQuery L q)
    (hgenQ : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L), ALVVQuery.IsBondBounded (genQuery p r hpr hrL))
    (hgenRes : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L), width < r - p →
      (o (genQuery p r hpr hrL)).fst ≤ Dmax ∧
        ∀ i, IsIntervalOpenMPO hpr hrL Bop ((o (genQuery p r hpr hrL)).snd i))
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := genericMergeTreeProgram width hwidth
      (wordTrimNodeStep width Dmax Bop power s count xi U genQuery) p r hpr hrL
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v := by
  refine forallQueries_isBondBounded_genericMergeTreeProgram_of_valid ho hq width hwidth _
    (Bnode := ldTreeNodeBond q width count xi) hleaf (le_max_left _ _)
    (fun p k r hpk hkr hrL hlong S1 S2 hdim1 hdim2 hB1 hB2 ↦ ?_) p r hpr hrL
  have hpr' : p ≤ r := hpk.trans hkr
  set W := adjacentIntervalMerge L q p k r hpk hkr S1 S2
  have hdimW : Module.finrank ℂ W ≤ count * count :=
    (finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans (Nat.mul_le_mul hdim1 hdim2)
  have hBW : ∀ v ∈ W, IsIntervalOpenMPS hpr' hrL (ldTreeMergeBond q width count xi) v :=
    fun v hv ↦ by simpa only [ldTreeMergeBond, max_self] using
      isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL hdim1 hdim2 hB1 hB2 hv
  obtain ⟨hfamN, hfamB⟩ := hgenRes p r hpr' hrL hlong
  obtain ⟨hQ, hdim, hB⟩ := forallQueries_isBondBounded_sampleWordTrimProgram_of_valid ho hpr' hrL
    (Bword := ldTreeWordImageBond q width Dmax Bop power s count xi) hxi hcount le_rfl
    (o (genQuery p r hpr' hrL)) hfamN hfamB W hdimW hBW (U (⟨p, by omega⟩, ⟨r, by omega⟩))
  have heval : FreeM.eval o (wordTrimNodeStep width Dmax Bop power s count xi U genQuery p k r
      hpk hkr hrL hlong S1 S2) = FreeM.eval o (sampleWordTrimProgram p r hpr' hrL (count * count)
        (ldTreeMergeBond q width count xi) s Dmax Bop power count
        (ldTreeWordImageBond q width Dmax Bop power s count xi) xi (o (genQuery p r hpr' hrL)) W
        (U (⟨p, by omega⟩, ⟨r, by omega⟩))) := by
    simp only [wordTrimNodeStep, FreeM.eval_bind, FreeM.eval_lift, ho.mergeSubspaces]
    rfl
  refine ⟨?_, heval ▸ hdim, fun v hv ↦ IsOpenMPS.mono (hB v (heval ▸ hv)) (le_max_right _ _)⟩
  simp only [wordTrimNodeStep, forallQueries_bind, forallQueries_lift, FreeM.eval_lift,
    ho.mergeSubspaces]
  exact ⟨⟨hdim1, hdim2, hB1, hB2⟩, hgenQ p r hpr' hrL, hQ⟩

/-- Unconditional declared-cost upper bound for `genericMergeTreeProgram` instantiated with
`wordTrimNodeStep`. -/
theorem cost_wordTrimMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (width : ℕ) (hwidth : 1 ≤ width) (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (genQuery : IntervalMPOGenQuery L q)
    (hgenCost : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L),
      (genQuery p r hpr hrL).queryCost = generateMPOCost L q Dmax Bop)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost (genericMergeTreeProgram width hwidth
        (wordTrimNodeStep width Dmax Bop power s count xi U genQuery) p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width +
        ldMergeNodeCost L q width Dmax Bop power s count xi) := by
  refine cost_genericMergeTreeProgram_le o width hwidth _ _ (fun p k r hpk hkr hrL _ S1 S2 ↦ ?_)
    p r hpr hrL
  simp only [wordTrimNodeStep, sampleWordTrimProgram, FreeM.cost_bind, FreeM.cost_lift, hgenCost]
  dsimp only [ALVVQuery.queryCost, ldMergeNodeCost]
  omega

end GenericMergeTreeEngine

section ProgramDefinitions

/-- The part of a merge under low density that turns the tensor product `W` of the spaces of the two
halves into the new space: sample `s` vectors of `W`, apply all words of length `power` in the
operators returned by `Generate`, and trim. ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime` and
Figure `fig:algo1`, lines 1629–1630. -/
noncomputable def ldSpaceStep {L q : ℕ} (width Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) : MergedSpaceStep L q :=
  fun p r hpr hrL fam W ↦
    sampleWordTrimProgram p r hpr hrL (count * count) (ldTreeMergeBond q width count xi) s
      Dmax Bop power count (ldTreeWordImageBond q width Dmax Bop power s count xi) xi fam W
      (U (⟨p, by omega⟩, ⟨r, by omega⟩))

/-- Balanced recursive query program computing the `D s²`-bounded low-density merge tree on
`[p, r)`, with an estimate of the least energy of every interval, at Haar sample `U`. Independent
of the oracle. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, `fig:merge-prime`, and Theorem 6.3
(`t:alg2`). -/
noncomputable def ldMergeTreeProgram {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) × ℤ) :=
  energyMergeTreeProgram hq Φ h0 w etaLD Dmax Bop count (ldTreeNodeBond q width count xi)
    (ldSpaceStep width Dmax Bop power s count xi U) width hwidth p r hpr hrL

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

/-- Generic deterministic ALVV algorithm program composing a `[0, L)` merge tree `treeProg`, the
`τ`-step affine filter-and-trim loop `ldFilterTrimLoopProgram`, and `ALVVQuery.ritzExtract`. -/
noncomputable abbrev treeFilterRitzProgram {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (count Bnode : ℕ) (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    (treeProg : ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))) :
    ALVVProgram L q (Fin kOut → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let BrefIn := max Bnode Bout
  do
    let S₀ ← treeProg
    let R ← ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count BrefIn xiR S₀ τ
    FreeM.lift (ALVVQuery.ritzExtract count Bout kOut Φ.hamiltonian hRaw R)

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
  treeFilterRitzProgram Φ h0 count (ldTreeNodeBond q width count xi) A τ Bout kOut xiR do
    let X ← ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi U 0 L
      (Nat.zero_le L) le_rfl
    pure X.1

end ProgramDefinitions

section ValidOracleEvaluationAndBonds

/-- The new space at a merge under low density, from the sum `e` of the energy estimates of the two
halves, the tensor product `W` of their spaces and the random choice `u`. -/
noncomputable def ldTreeSpace {L q : ℕ} {width : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (Dmax Bop power s : ℕ) (xi : ℝ) (J : LongIntervalIndex L width) (e : ℤ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (u : Matrix.rankUnitaryProduct
      (Fintype.card (interval L J.coordinate.1.val J.coordinate.2.val → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) :=
  canonicalSampledIntervalWordTrim L q J.val.1 J.val.2
    (oracleFamilyCLM o hq Φ h0 w etaLD Dmax Bop J e) power s xi W u

/-- Under any valid oracle `o`, evaluating `ldMergeTreeProgram` yields the merge tree with energy
estimates whose spaces are sampled, improved by the operators returned by `o`, and trimmed. -/
theorem eval_ldMergeTreeProgram_of_valid {L q : ℕ} {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        U p r hpr hrL) =
      energyIntervalTree hwidth (ldTreeSpace o hq Φ h0 w etaLD Dmax Bop power s xi)
        (oracleTreeEnergy o hq Φ h0 w etaLD Dmax Bop count (ldTreeNodeBond q width count xi))
        U p r := by
  refine eval_energyMergeTreeProgram_of_valid hq Φ h0 w etaLD Dmax Bop ho _ _ _ hwidth U _
    (fun J e W ↦ ?_) p r hpr hrL
  simp only [ldSpaceStep, sampleWordTrimProgram, FreeM.eval_bind, FreeM.eval_lift,
    ho.sampleSubspace, ho.applyWordFamily, ho.collectiveTrim]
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
    simp only [ldFilterTrimLoopProgram, FreeM.eval_bind, FreeM.eval_lift, ih, ho.applyAffineFilter,
      ho.collectiveTrim]
    rfl

/-- Under a valid oracle, `treeFilterRitzProgram` returns orthonormal Ritz vectors of the space that
the filter-and-trim steps make from the space `S₀` of the merge tree, and hence every property `P`
that all such families have. -/
theorem eval_treeFilterRitzProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (count Bnode : ℕ) (A : ℝ) (τ Bout k : ℕ) (xiR : ℝ)
    {treeProg : ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))}
    {S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hS₀ : FreeM.eval o treeProg = S₀)
    {P : (Fin k → EuclideanSpace ℂ (Fin L → Fin q)) → Prop}
    (hdim : k ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)))
    (hP : ∀ ψ : Fin k → EuclideanSpace ℂ (Fin L → Fin q), Orthonormal ℂ ψ →
      (∀ i, ψ i ∈ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr (show Φ.hamiltonian.IsHermitian from
            (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian)) k) →
        P ψ) :
    let ψ := FreeM.eval o (treeFilterRitzProgram Φ h0 count Bnode A τ Bout k xiR treeProg)
    Orthonormal ℂ ψ ∧ P ψ := by
  have heval := eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) count
    (max Bnode Bout) xiR S₀ τ
  dsimp only [treeFilterRitzProgram]
  rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, hS₀, heval]
  obtain ⟨horth, hmem⟩ := ho.ritzExtract count Bout k Φ.hamiltonian _
    (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim
  exact ⟨horth, hP _ horth hmem⟩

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
    {width : ℕ} (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ Dmax)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := ldMergeTreeProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
      U p r hpr hrL
    let out := (FreeM.eval o prog).1
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v := by
  refine forallQueries_isBondBounded_energyMergeTreeProgram_of_valid ho hq Φ h0 h1 hw heta hwidth
    hD hB hleaf (le_max_left _ _) _ (fun p r hpr hrL _ fam W hfamN hfamB hdimW hBW ↦ ?_) p r hpr hrL
  obtain ⟨hQ, hdim, hB⟩ := forallQueries_isBondBounded_sampleWordTrimProgram_of_valid ho hpr hrL
    (Bword := ldTreeWordImageBond q width Dmax Bop power s count xi) hxi hcount le_rfl
    fam hfamN hfamB W hdimW hBW (U (⟨p, by omega⟩, ⟨r, by omega⟩))
  exact ⟨hQ, hdim, fun v hv ↦ IsOpenMPS.mono (hB v hv) (le_max_right _ _)⟩

/-- **Unconditional MPS and MPO bond certification of `ldFilterTrimLoopProgram`.** Under every
valid oracle `o`, every step applies the constant-bond MPO `Kmat` and collectively trims within
dimension `count` and bond `Bout = count * ⌈count / xiR²⌉₊`. -/
theorem forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : IsOpenMPS L (q * q) (q ^ 2 + 2) (fun w ↦ Kmat
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).fst)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).snd)))
    {count BrefIn : ℕ} {xiR : ℝ} (hxiR : 0 < xiR)
    (hBout_le : count * ⌈(count : ℝ) / xiR ^ 2⌉₊ ≤ BrefIn)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
    (hdim0 : Module.finrank ℂ S₀ ≤ count)
    (hB0 : ∀ v ∈ S₀, IsIntervalOpenMPS (Nat.zero_le L) le_rfl BrefIn v) (τ : ℕ) :
    let prog := ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ τ
    let out := FreeM.eval o prog
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      (∀ v ∈ out, IsIntervalOpenMPS (Nat.zero_le L) le_rfl BrefIn v) ∧
      (1 ≤ τ → ∀ v ∈ out,
        IsIntervalOpenMPS (Nat.zero_le L) le_rfl (count * ⌈(count : ℝ) / xiR ^ 2⌉₊) v) := by
  induction τ with
  | zero => exact ⟨trivial, hdim0, hB0, fun h ↦ absurd h (by decide)⟩
  | succ t ih =>
    obtain ⟨hQt, hdimt, hBt, _⟩ := ih
    set St := FreeM.eval o (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ t)
    set Vt := St.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
    have hdimV : Module.finrank ℂ Vt ≤ count := (Submodule.finrank_map_le _ St).trans hdimt
    have hBV : ∀ v ∈ Vt, IsIntervalOpenMPS (Nat.zero_le L) le_rfl ((q ^ 2 + 2) * BrefIn) v := by
      rintro _ ⟨v, hv, rfl⟩; exact isIntervalOpenMPS_fullIntervalFilter Kmat hK (hBt v hv)
    have hspan : IsIntervalSpanWithRankBound L q 0 L count xiR
        (intervalTrimSubspace L q 0 L xiR (fun i ↦
          ((stdOrthonormalBasis ℂ Vt) i : EuclideanSpace ℂ (interval L 0 L → Fin q)))) :=
      isIntervalSpanWithRankBound_intervalTrimSubspace hxiR (stdOrthonormalBasis ℂ Vt) hdimV
    have heval : FreeM.eval o (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ (t + 1)) =
        intervalTrimSubspace L q 0 L xiR (fun i ↦
          ((stdOrthonormalBasis ℂ Vt) i : EuclideanSpace ℂ (interval L 0 L → Fin q))) := by
      simp only [ldFilterTrimLoopProgram, FreeM.eval_bind, FreeM.eval_lift, ho.applyAffineFilter,
        ho.collectiveTrim]; rfl
    have hB : ∀ v ∈ FreeM.eval o (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ (t + 1)),
        IsIntervalOpenMPS (Nat.zero_le L) le_rfl (count * ⌈(count : ℝ) / xiR ^ 2⌉₊) v :=
      fun v hv ↦ isIntervalOpenMPS_of_isIntervalSpanWithRankBound hxiR (Nat.zero_le L) le_rfl
        hspan (heval ▸ hv)
    refine ⟨?_, heval ▸ (finrank_intervalTrimSubspace_le L q 0 L xiR _).trans hdimV,
      fun v hv ↦ IsOpenMPS.mono (hB v hv) hBout_le, fun _ ↦ hB⟩
    simp only [ldFilterTrimLoopProgram, forallQueries_bind, forallQueries_lift,
      FreeM.eval_lift, ho.applyAffineFilter]
    exact ⟨hQt, ⟨hK, hdimt, hBt⟩, ⟨hxiR, hdimV, hBV⟩⟩

/-- Generic bond certification for `treeFilterRitzProgram` from a bond-certified root merge tree. -/
theorem forallQueries_isBondBounded_treeFilterRitz_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {count Bnode : ℕ} (A : ℝ) {τ Bout kOut : ℕ} {xiR : ℝ}
    (hτ : 1 ≤ τ) (hxiR : 0 < xiR) (hBout_eq : Bout = count * ⌈(count : ℝ) / xiR ^ 2⌉₊)
    {treeProg : ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))}
    (htree : ForallQueries o ALVVQuery.IsBondBounded treeProg ∧
      Module.finrank ℂ (↥(FreeM.eval o treeProg)) ≤ count ∧
      ∀ v ∈ FreeM.eval o treeProg, IsIntervalOpenMPS (Nat.zero_le L) le_rfl Bnode v) :
    ForallQueries o ALVVQuery.IsBondBounded
      (treeFilterRitzProgram Φ h0 count Bnode A τ Bout kOut xiR treeProg) := by
  obtain ⟨hQtree, hdim0, hB0⟩ := htree
  obtain ⟨hQloop, hdimR, _, hBR⟩ := forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid
    ho (affineFilterMatrix Φ A) (isOpenMPS_affineFilterMatrix hq Φ A) hxiR
    (by rw [← hBout_eq]; exact le_max_right _ _) _ hdim0
    (fun v hv ↦ IsOpenMPS.mono (hB0 v hv) (le_max_left _ _)) τ
  simp only [treeFilterRitzProgram, forallQueries_bind, forallQueries_lift]
  exact ⟨hQtree, hQloop, hdimR, fun v hv ↦ by rw [hBout_eq]; exact hBR hτ v hv⟩

/-- **Unconditional MPS and MPO bond certification of the full `ldAlgorithmProgram`.** -/
theorem forallQueries_isBondBounded_ldAlgorithmProgram_of_valid {L q : ℕ}
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD)
    {width : ℕ} (hwidth : 1 ≤ width)
    {Dmax Bop power s count : ℕ} {xi : ℝ}
    (hD : softLDGenerateCount q w etaLD ≤ Dmax)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (hleaf : q ^ width ≤ count) (hcount : Dmax ^ power * s ≤ count) (hxi : 0 < xi)
    (A : ℝ) {τ Bout kOut : ℕ} {xiR : ℝ} (hτ : 1 ≤ τ) (hxiR : 0 < xiR)
    (hBout_eq : Bout = count * ⌈(count : ℝ) / xiR ^ 2⌉₊)
    (U : IntervalSamplingChoices L q) :
    ForallQueries o ALVVQuery.IsBondBounded
      (ldAlgorithmProgram hq Φ h0 w etaLD width hwidth Dmax Bop power s count xi
        A τ Bout kOut xiR U) := by
  have h := forallQueries_isBondBounded_ldMergeTreeProgram_of_valid ho hq Φ h0 h1 hw heta
    hwidth hD hB hleaf hcount hxi U 0 L (Nat.zero_le L) le_rfl
  refine forallQueries_isBondBounded_treeFilterRitz_of_valid ho (by omega) Φ h0 A hτ hxiR hBout_eq
    ⟨?_, ?_⟩
  · rw [forallQueries_bind]
    exact ⟨h.1, trivial⟩
  · rw [FreeM.eval_bind]
    exact h.2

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
        (ldMergeNodeCost L q width Dmax Bop power s count xi +
          energyEstimateCost L q Dmax Bop count (ldTreeNodeBond q width count xi))) := by
  have h := cost_energyMergeTreeProgram_le o hq Φ h0 w etaLD width hwidth Dmax Bop count
    (ldTreeNodeBond q width count xi)
    (sampleSubspaceCost L q (count * count) (ldTreeMergeBond q width count xi) s +
      (applyWordFamilyCost L q Dmax Bop power s (ldTreeMergeBond q width count xi) +
        collectiveTrimCost L q count (ldTreeWordImageBond q width Dmax Bop power s count xi)))
    (ldSpaceStep width Dmax Bop power s count xi U) (fun p r hpr hrL fam W ↦ by
      simp only [ldSpaceStep, sampleWordTrimProgram, FreeM.cost_bind, FreeM.cost_lift]
      exact le_rfl) p r hpr hrL
  refine h.trans_eq ?_
  dsimp only [ldMergeNodeCost]
  ring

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
    simp only [ldFilterTrimLoopProgram, FreeM.cost_bind, FreeM.cost_lift, ih, ALVVQuery.queryCost]
    exact (Nat.add_one_mul t _).symm

/-- Generic unconditional declared-cost upper bound for `treeFilterRitzProgram`. -/
theorem cost_treeFilterRitz_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (width count Bnode Cnode : ℕ) (A : ℝ) (τ Bout kOut : ℕ) (xiR : ℝ)
    {treeProg : ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))}
    (htree : FreeM.cost o ALVVQuery.queryCost treeProg ≤
      max 1 L * (leafSpaceCost q width + Cnode)) :
    FreeM.cost o ALVVQuery.queryCost
        (treeFilterRitzProgram Φ h0 count Bnode A τ Bout kOut xiR treeProg) ≤
      max 1 L * (leafSpaceCost q width + Cnode) +
        τ * (applyAffineFilterCost L q (q ^ 2 + 2) count (max Bnode Bout) +
          collectiveTrimCost L q count ((q ^ 2 + 2) * max Bnode Bout)) +
        ritzExtractCost L q count Bout := by
  simp only [treeFilterRitzProgram, FreeM.cost_bind, FreeM.cost_lift,
    cost_ldFilterTrimLoopProgram_eq, ALVVQuery.queryCost]
  omega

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
      max 1 L * energyEstimateCost L q Dmax Bop count (ldTreeNodeBond q width count xi) +
        ldAlgorithmCostBound L q width Dmax Bop power s count τ xi Bout := by
  refine (cost_treeFilterRitz_le o Φ h0 width count (ldTreeNodeBond q width count xi)
    (ldMergeNodeCost L q width Dmax Bop power s count xi +
      energyEstimateCost L q Dmax Bop count (ldTreeNodeBond q width count xi)) A τ Bout kOut xiR
    ?_).trans_eq ?_
  · rw [FreeM.cost_bind, FreeM.cost_pure, add_zero]
    simpa only [Nat.sub_zero] using cost_ldMergeTreeProgram_le o hq Φ h0 w etaLD width hwidth
      Dmax Bop power s count xi U 0 L (Nat.zero_le L) le_rfl
  · dsimp only [ldAlgorithmCostBound]
    ring

/-- The declared cost bound is monotone in the width of the leaves. -/
theorem ldAlgorithmCostBound_mono_width {width width' : ℕ} (hq : 1 ≤ q) (h : width ≤ width')
    (L Dmax Bop power s count τ : ℕ) (xi : ℝ) (Bout : ℕ) :
    ldAlgorithmCostBound L q width Dmax Bop power s count τ xi Bout ≤
      ldAlgorithmCostBound L q width' Dmax Bop power s count τ xi Bout := by
  have hnode : ldTreeNodeBond q width count xi ≤ ldTreeNodeBond q width' count xi :=
    max_le_max (Nat.pow_le_pow_right hq h) le_rfl
  have hleaf : leafSpaceCost q width ≤ leafSpaceCost q width' :=
    Nat.add_le_add_left (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left 2 h)) 1
  dsimp only [ldAlgorithmCostBound, ldMergeNodeCost, ldTreeWordImageBond, ldTreeMergeBond,
    mergeSubspacesCost, sampleSubspaceCost, applyWordFamilyCost, collectiveTrimCost,
    applyAffineFilterCost]
  gcongr

end ValidOracleEvaluationAndBonds

end TNLean.MPS.AreaLaw.ALVV
