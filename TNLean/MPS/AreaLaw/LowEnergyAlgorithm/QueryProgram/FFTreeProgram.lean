/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram

/-!
# CSLib `FreeM` merge-tree and Step 3 refinement programs for the frustration-free algorithm

This module defines the concrete deterministic CSLib `FreeM (ALVVQuery L q)` query programs for
the ALVV unique frustration-free ground-state algorithm (ALVV, arXiv:1602.08828v2, Theorem
`t:aisff`, lines 1580–1609, and Theorem `t:unique`, lines 1829–1855):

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

open ManyBody (interval)
open Cslib
open scoped MatrixOrder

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
      let S1 ← ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
        U p k hpk (hkr.trans hrL)
      let S2 ← ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
        U k r hkr hrL
      let W ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL count count Bnode Bnode S1 S2)
      let Samp ← FreeM.lift (ALVVQuery.sampleSubspace p r hpr hrL (count * count) Bmerge s W
        (U (⟨p, by omega⟩, ⟨r, by omega⟩)))
      let fam ← FreeM.lift (ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
      let V ← FreeM.lift (ALVVQuery.applyWordFamily p r hpr hrL Dmax Bop power s Bmerge
        fam.1 fam.2 Samp)
      FreeM.lift (ALVVQuery.collectiveTrim p r hpr hrL count Bword xi V)
termination_by r - p
decreasing_by all_goals omega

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
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let BrefIn := max (ldTreeNodeBond q width count xi) Bout
  do
    let S₀ ← ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
      U 0 L (Nat.zero_le L) le_rfl
    let R ← ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count BrefIn xiR S₀ τ
    FreeM.lift (ALVVQuery.ritzExtract count Bout 1 Φ.hamiltonian hRaw R)

end FFProgramDefinitions

section FFEvaluationBondAndCost

/-- Number of half-scale frustration-free MPOs returned by oracle `o` at long interval `J`. -/
def oracleFFFamilyN {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) : ℕ :=
  (o (ALVVQuery.generateFFMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1
    hq Φ h0 γ Dmax Bop)).1

/-- Matrix family returned by oracle `o` at long interval `J` for `generateFFMPOFamily`. -/
def oracleFFFamilyW {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop J) →
      Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ :=
  (o (ALVVQuery.generateFFMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1
    hq Φ h0 γ Dmax Bop)).2

/-- Continuous linear maps associated with the oracle's half-scale MPO family at `J`. -/
noncomputable def oracleFFFamilyCLM {L q : ℕ} (width : ℕ) (o : {ι : Type} → ALVVQuery L q ι → ι)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (Dmax Bop : ℕ) (J : LongIntervalIndex L width) :
    Fin (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop J) →
      EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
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
        width hwidth p r := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
        U p r hpr hrL) =
      balancedIntervalSpace
        (canonicalWordTrimOperation
          (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop)
          (oracleFFFamilyCLM width o hq Φ h0 γ Dmax Bop) power s xi U)
        width hwidth p r from this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ffMergeTreeProgram, balancedIntervalSpace]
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
        (oracleFFFamilyN width o hq Φ h0 γ Dmax Bop)
        (oracleFFFamilyCLM width o hq Φ h0 γ Dmax Bop) power s xi U
      set S1 := balancedIntervalSpace op width hwidth p (p + (r - p) / 2)
      set S2 := balancedIntervalSpace op width hwidth (p + (r - p) / 2) r
      have hlong : width < r - p := by omega
      have hop : op p (p + (r - p) / 2) r hpk hkr S1 S2 =
          canonicalSampledIntervalWordTrim L q p r
            (oracleFFFamilyCLM width o hq Φ h0 γ Dmax Bop ⟨(p, r), hpk.trans hkr, hrL, hlong⟩)
            power s xi (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2)
            (U (⟨p, by omega⟩, ⟨r, by omega⟩)) := by
        dsimp only [op, canonicalWordTrimOperation, independentIntervalOperation]
        rw [dite_eq_left_of_eq_true (eq_true hrL), dite_eq_left_of_eq_true (eq_true hlong)]
        rfl
      rw [hop]
      rfl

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
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ out ≤ count ∧
      ∀ v ∈ out, IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
        (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U p r hpr hrL) ∧
        Module.finrank ℂ (↥(FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop
          power s count xi U p r hpr hrL))) ≤ count ∧
        ∀ v ∈ FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi
          U p r hpr hrL),
          IsIntervalOpenMPS hpr hrL (ldTreeNodeBond q width count xi) v from
    this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ffMergeTreeProgram]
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
      set S1 := FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s
        count xi U p (p + (r - p) / 2) hpk (hkr.trans hrL))
      set S2 := FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s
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
      have hlong_ell : 4 * ffHalfScaleEll q γ < r - p := by omega
      obtain ⟨hfamN, hfamB, _⟩ := ho.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop
        hγ hlong_ell h1 hff hD hB
      set fam := o (ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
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
    ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded
      (ffAlgorithmProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi A τ Bout xiR U) := by
  obtain ⟨hQtree, hdim0, hB0⟩ := forallQueries_isBondBounded_ffMergeTreeProgram_of_valid ho hq Φ
    h0 h1 hγ hff hwidth_eq hwidth hD hB hleaf hcount hxi U 0 L (Nat.zero_le L) le_rfl
  let BrefIn := max (ldTreeNodeBond q width count xi) Bout
  have hK := isOpenMPS_affineFilterMatrix (by omega : 1 ≤ q) Φ A
  have hBout_le : count * ⌈(count : ℝ) / xiR ^ 2⌉₊ ≤ BrefIn := by
    rw [← hBout_eq]; exact le_max_right _ _
  obtain ⟨hQloop, hdimR, _, hBR⟩ := forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid
    ho (affineFilterMatrix Φ A) hK hxiR hBout_le _ hdim0
    (fun v hv ↦ IsOpenMPS.mono (hB0 v hv) (le_max_left _ _)) τ
  dsimp only [ffAlgorithmProgram]
  rw [ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_bind, ALVVQuery.forallQueries_lift]
  exact ⟨hQtree, hQloop, hdimR, fun v hv ↦ by rw [hBout_eq]; exact hBR hτ v hv⟩

/-- Unconditional declared-cost upper bound for `ffMergeTreeProgram` under **every** oracle `o`. -/
theorem cost_ffMergeTreeProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o ALVVQuery.queryCost
        (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width +
        ldMergeNodeCost L q width Dmax Bop power s count xi) := by
  let Cleaf := leafSpaceCost q width
  let Cnode := ldMergeNodeCost L q width Dmax Bop power s count xi
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.cost o ALVVQuery.queryCost
          (ffMergeTreeProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi U p r hpr hrL) +
          Cnode ≤
        max 1 (r - p) * (Cleaf + Cnode) from
    Nat.le_of_add_right_le (hstrong (r - p) p r hpr hrL rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [ffMergeTreeProgram]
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
      have hCnode : mergeSubspacesCost L q count count (ldTreeNodeBond q width count xi)
            (ldTreeNodeBond q width count xi) +
          (sampleSubspaceCost L q (count * count) (ldTreeMergeBond q width count xi) s +
            (generateMPOCost L q Dmax Bop +
              (applyWordFamilyCost L q Dmax Bop power s (ldTreeMergeBond q width count xi) +
                collectiveTrimCost L q count
                  (ldTreeWordImageBond q width Dmax Bop power s count xi)))) = Cnode := by
        dsimp only [Cnode, ldMergeNodeCost]; omega
      omega

/-- Unconditional declared-cost upper bound for `ffAlgorithmProgram` under **every** oracle `o`. -/
theorem cost_ffAlgorithmProgram_le {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (γ : ℝ) (width : ℕ) (hwidth : 1 ≤ width)
    (Dmax Bop power s count : ℕ) (xi : ℝ)
    (A : ℝ) (τ Bout : ℕ) (xiR : ℝ)
    (U : IntervalSamplingChoices L q) :
    FreeM.cost o ALVVQuery.queryCost
        (ffAlgorithmProgram hq Φ h0 γ width hwidth Dmax Bop power s count xi A τ Bout xiR U) ≤
      ldAlgorithmCostBound L q width Dmax Bop power s count τ xi Bout := by
  dsimp only [ffAlgorithmProgram, ldAlgorithmCostBound]
  rw [FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_lift, cost_ldFilterTrimLoopProgram_eq]
  dsimp only [ALVVQuery.queryCost]
  have htree := cost_ffMergeTreeProgram_le o hq Φ h0 γ width hwidth Dmax Bop power s count xi
    U 0 L (Nat.zero_le L) le_rfl
  rw [Nat.sub_zero] at htree
  omega

end FFEvaluationBondAndCost

end TNLean.MPS.AreaLaw.ALVV
