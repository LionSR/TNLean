/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
public import TNLean.MPS.AreaLaw.QueryProgram.ForallQueries
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Analysis.Subspace.FamilyImage
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.EnergyIntervalTree

/-!
# The merge-tree program with energy estimates

The algorithm of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1620–1645) returns, on every
interval, a space and an estimate of the least energy of the interval. Single sites have the
estimate `0`. At a merge the sum `e` of the estimates of the two halves is the input of `Generate`,
which returns a family of operators and an operator `Z`; the family improves the tensor product `W`
of the two spaces, and the new estimate is `⌊e - 10 + y⌋`, where `y` is the least energy of `Z` on
the space `V` spanned by the images of `W` under the family.

The program below does this for any procedure that turns `W` and the family into the new space, so
that it serves both the degenerate ground space and the low-density regime.

**Local fix (energy estimates):** the source computes `y` on the images of `W` under all words of
length `4 ⌈log (1 / γ)⌉` (line 1631). One application of the family suffices here, since the family
is stronger than required there, and the estimates are rounded to integers; see
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.energyMergeTreeProgram`
* `TNLean.MPS.AreaLaw.ALVV.oracleTreeEnergy`
* `TNLean.MPS.AreaLaw.ALVV.energyEstimateCost`

## Main results

* `TNLean.MPS.AreaLaw.ALVV.eval_energyMergeTreeProgram_of_valid`
* `TNLean.MPS.AreaLaw.ALVV.forallQueries_isBondBounded_energyMergeTreeProgram_of_valid`
* `TNLean.MPS.AreaLaw.ALVV.cost_energyMergeTreeProgram_le`
-/

@[expose] public section

open ManyBody (interval)
open Cslib
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- The part of a merge that turns the tensor product of the spaces of the two halves, with the
operators returned by `Generate`, into the space of the interval. -/
abbrev MergedSpaceStep (L q : ℕ) :=
  (p r : ℕ) → p ≤ r → r ≤ L →
    (Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) →
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) →
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))

/-- Open-MPS bond bound of the space on which the energy is estimated. -/
def energyEstimateBond (D Bop d b : ℕ) : ℕ :=
  D * (d * d) * (Bop * (d * d * max 1 b))

/-- Declared cost of the energy estimate at one merge: the energy operator, one application of the
family to the tensor product of the two spaces, and the least energy on the result. -/
noncomputable def energyEstimateCost (L q D Bop d b : ℕ) : ℕ :=
  L * q ^ 2 * regionalEnergyMPOBond L q ^ 2 +
    applyWordFamilyCost L q D Bop 1 (d * d) (d * d * max 1 b) +
    compressedEnergyCost L q (regionalEnergyMPOBond L q) (D * (d * d))
      (energyEstimateBond D Bop d b)

section Program

variable (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
  (w etaLD : ℝ) (D Bop d b : ℕ) (step : MergedSpaceStep L q)

/-- One merge: the tensor product of the spaces of the two halves, `Generate` at the sum of their
energy estimates, the new space and the new estimate. The numbers `d` and `b` bound the dimension
and the bonds of the spaces of the two halves. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1626–1633. -/
noncomputable def energyNodeProgram (p k r : ℕ) (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L)
    (X₁ : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)) × ℤ)
    (X₂ : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)) × ℤ) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) × ℤ) :=
  let hpr : p ≤ r := hpk.trans hkr
  let BE := regionalEnergyMPOBond L q
  do
    let W ← FreeM.lift (ALVVQuery.mergeSubspaces p k r hpk hkr hrL d d b b X₁.1 X₂.1)
    let gen ← FreeM.lift
      (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD (X₁.2 + X₂.2) D Bop BE)
    let S ← step p r hpr hrL gen.1 W
    let V ← FreeM.lift (ALVVQuery.applyWordFamily p r hpr hrL D Bop 1 (d * d) (d * d * max 1 b)
      gen.1.1 gen.1.2 W)
    let y ← FreeM.lift (ALVVQuery.compressedEnergy p r hpr hrL (D * (d * d))
      (energyEstimateBond D Bop d b) BE gen.2 V)
    pure (S, ⌊((X₁.2 + X₂.2 : ℤ) : ℝ) - 10 + y⌋)

/-- The merge tree with energy estimates on `[p, r)`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1620–1645. -/
noncomputable def energyMergeTreeProgram (width : ℕ) (hwidth : 1 ≤ width) (p r : ℕ) (hpr : p ≤ r)
    (hrL : r ≤ L) :
    ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) × ℤ) :=
  if hshort : r - p ≤ width then do
    let S ← FreeM.lift (ALVVQuery.leafSpace p r hpr hrL width)
    pure (S, 0)
  else
    let k := p + (r - p) / 2
    have hpk : p ≤ k := by omega
    have hkr : k ≤ r := by omega
    do
      let X₁ ← energyMergeTreeProgram width hwidth p k hpk (hkr.trans hrL)
      let X₂ ← energyMergeTreeProgram width hwidth k r hkr hrL
      energyNodeProgram hq Φ h0 w etaLD D Bop d b step p k r hpk hkr hrL X₁ X₂
termination_by r - p
decreasing_by all_goals omega

end Program

section Evaluation

variable (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
  (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ) (D Bop : ℕ) {width : ℕ}

/-- The answer of the oracle `o` to `Generate` on a long interval at the estimate `e`. -/
noncomputable def oracleGenerate (J : LongIntervalIndex L width) (e : ℤ) :
    (Σ n : ℕ, Fin n → Matrix (interval L J.val.1 J.val.2 → Fin q)
      (interval L J.val.1 J.val.2 → Fin q) ℂ) ×
      Matrix (Fin (J.val.2 - J.val.1) → Fin q) (Fin (J.val.2 - J.val.1) → Fin q) ℂ :=
  o (ALVVQuery.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD e
    D Bop (regionalEnergyMPOBond L q))

/-- The operators returned by the oracle `o` on a long interval at the estimate `e`. -/
noncomputable def oracleFamilyCLM (J : LongIntervalIndex L width) (e : ℤ) :
    Fin (oracleGenerate o hq Φ h0 w etaLD D Bop J e).1.1 →
      EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
  fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) ((oracleGenerate o hq Φ h0 w etaLD D Bop J e).1.2 i)

/-- The new energy estimate at a merge, from the sum `e` of the estimates of the two halves and the
tensor product `W` of their spaces. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1631–1632. -/
noncomputable def oracleTreeEnergy (d b : ℕ) (J : LongIntervalIndex L width) (e : ℤ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) : ℤ :=
  ⌊(e : ℝ) - 10 + o (ALVVQuery.compressedEnergy J.val.1 J.val.2 J.property.1 J.property.2.1
    (D * (d * d)) (energyEstimateBond D Bop d b) (regionalEnergyMPOBond L q)
    (oracleGenerate o hq Φ h0 w etaLD D Bop J e).2
    (⨆ i, W.map (wordFamily (oracleFamilyCLM o hq Φ h0 w etaLD D Bop J e) 1 i).toLinearMap))⌋

variable {o}

/-- The value of a merge under a valid oracle. -/
theorem eval_energyNodeProgram_of_valid (ho : ALVVQuery.IsValidOracle o) (d b : ℕ)
    (step : MergedSpaceStep L q) {p k r : ℕ} (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L)
    (hlong : width < r - p) (X₁ X₂) :
    let J : LongIntervalIndex L width := ⟨(p, r), hpk.trans hkr, hrL, hlong⟩
    let W := adjacentIntervalMerge L q p k r hpk hkr X₁.1 X₂.1
    FreeM.eval o (energyNodeProgram hq Φ h0 w etaLD D Bop d b step p k r hpk hkr hrL X₁ X₂) =
      (FreeM.eval o (step p r (hpk.trans hkr) hrL
        (oracleGenerate o hq Φ h0 w etaLD D Bop J (X₁.2 + X₂.2)).1 W),
        oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b J (X₁.2 + X₂.2) W) := by
  intro J W
  simp only [energyNodeProgram, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
    ho.mergeSubspaces, ho.applyWordFamily]
  rfl

/-- Under a valid oracle the program computes the merge tree with energy estimates. -/
theorem eval_energyMergeTreeProgram_of_valid (ho : ALVVQuery.IsValidOracle o) (d b : ℕ)
    (step : MergedSpaceStep L q) (hwidth : 1 ≤ width)
    {Ω : Fin (L + 1) × Fin (L + 1) → Type*} (U : ∀ I, Ω I)
    (space : ∀ J : LongIntervalIndex L width, ℤ →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → Ω J.coordinate →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hstep : ∀ (J : LongIntervalIndex L width) e W,
      FreeM.eval o (step J.val.1 J.val.2 J.property.1 J.property.2.1
        (oracleGenerate o hq Φ h0 w etaLD D Bop J e).1 W) = space J e W (U J.coordinate))
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.eval o
        (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL) =
      energyIntervalTree hwidth space (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) U p r := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n → FreeM.eval o
      (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL) =
        energyIntervalTree hwidth space (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) U p r from
    this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [energyMergeTreeProgram]
    split_ifs with hshort
    · rw [energyIntervalTree_of_short hwidth _ _ U hshort, FreeM.eval_bind, FreeM.eval_lift,
        ho.leafSpace, FreeM.eval_pure]
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have ih1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) rfl
      have ih2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r hkr hrL rfl
      rw [FreeM.eval_bind, FreeM.eval_bind, ih1, ih2,
        eval_energyNodeProgram_of_valid (width := width) hq Φ h0 w etaLD D Bop ho d b step hpk hkr
          hrL (by omega)]
      have h := energyIntervalTree_of_long hwidth space
        (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) U ⟨(p, r), hpr, hrL, by omega⟩
      dsimp only at h
      rw [h]
      exact Prod.ext (hstep ⟨(p, r), hpr, hrL, by omega⟩ _ _) rfl

end Evaluation

section BondsAndCost

variable {o : {ι : Type} → ALVVQuery L q ι → ι}

/-- **Bonds along the merge tree with energy estimates.** If the procedure `step` turns every space
of dimension at most `d²` and bond at most `d² b` into one of dimension at most `d` and bond at most
`b`, with queries within their declared bounds, then so does every merge, and all queries of the
tree are within their declared bounds. -/
theorem forallQueries_isBondBounded_energyMergeTreeProgram_of_valid
    (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {w etaLD : ℝ} (hw : 0 < w) (heta : 0 ≤ etaLD) {width : ℕ} (hwidth : 1 ≤ width)
    {D Bop d b : ℕ} (hD : softLDGenerateCount q w etaLD ≤ D)
    (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop) (hleaf : q ^ width ≤ d) (hBleaf : q ^ width ≤ b)
    (step : MergedSpaceStep L q)
    (hstep : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L), width < r - p →
      ∀ (fam : Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
        (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))), fam.1 ≤ D →
      (∀ i, IsIntervalOpenMPO hpr hrL Bop (fam.2 i)) → Module.finrank ℂ W ≤ d * d →
      (∀ v ∈ W, IsIntervalOpenMPS hpr hrL (d * d * max 1 b) v) →
      ForallQueries o ALVVQuery.IsBondBounded (step p r hpr hrL fam W) ∧
        Module.finrank ℂ (↥(FreeM.eval o (step p r hpr hrL fam W))) ≤ d ∧
        ∀ v ∈ FreeM.eval o (step p r hpr hrL fam W), IsIntervalOpenMPS hpr hrL b v)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let prog := energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL
    ForallQueries o ALVVQuery.IsBondBounded prog ∧
      Module.finrank ℂ (FreeM.eval o prog).1 ≤ d ∧
      ∀ v ∈ (FreeM.eval o prog).1, IsIntervalOpenMPS hpr hrL b v := by
  suffices ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      let prog := energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL
      ForallQueries o ALVVQuery.IsBondBounded prog ∧
        Module.finrank ℂ (FreeM.eval o prog).1 ≤ d ∧
        ∀ v ∈ (FreeM.eval o prog).1, IsIntervalOpenMPS hpr hrL b v from
    this (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    dsimp only
    rw [energyMergeTreeProgram]
    by_cases hshort : r - p ≤ width
    · rw [dite_eq_left_of_eq_true (eq_true hshort)]
      have heval : FreeM.eval o (FreeM.lift (ALVVQuery.leafSpace p r hpr hrL width) >>= fun S ↦
          (pure (S, 0) : ALVVProgram L q
            (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) × ℤ))) = (⊤, 0) := by
        rw [FreeM.eval_bind, FreeM.eval_lift, ho.leafSpace, FreeM.eval_pure]
      rw [heval]
      simp only [forallQueries_bind, forallQueries_lift]
      refine ⟨⟨hshort, trivial⟩, ?_, fun v _ ↦
        IsOpenMPS.mono (isIntervalOpenMPS_of_mem_top (by omega) hpr hrL hshort v) hBleaf⟩
      rw [finrank_top, finrank_euclideanSpace, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_congr (intervalShiftOrderIso hpr hrL).toEquiv.symm, Fintype.card_fin]
      exact (Nat.pow_le_pow_right (by omega) hshort).trans hleaf
    · rw [dite_eq_right_of_eq_false (eq_false hshort)]
      have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have hlong : width < r - p := by omega
      obtain ⟨hQ1, hdim1, hB1⟩ := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2)
        hpk (hkr.trans hrL) rfl
      obtain ⟨hQ2, hdim2, hB2⟩ := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r
        hkr hrL rfl
      rw [forallQueries_bind, forallQueries_bind, FreeM.eval_bind, FreeM.eval_bind]
      set X₁ := FreeM.eval o (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p
        (p + (r - p) / 2) hpk (hkr.trans hrL))
      set X₂ := FreeM.eval o (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth
        (p + (r - p) / 2) r hkr hrL)
      set W := adjacentIntervalMerge L q p _ r hpk hkr X₁.1 X₂.1
      have hdimW : Module.finrank ℂ W ≤ d * d :=
        (finrank_adjacentIntervalMerge_le hpk hkr X₁.1 X₂.1).trans (Nat.mul_le_mul hdim1 hdim2)
      have hBW : ∀ v ∈ W, IsIntervalOpenMPS hpr hrL (d * d * max 1 b) v := fun v hv ↦ by
        simpa only [max_self] using
          isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL hdim1 hdim2 hB1 hB2 hv
      obtain ⟨hN, hfamB, hZ, -⟩ := ho.generateMPOFamily p r (by omega) hrL hq Φ h0 w etaLD
        (X₁.2 + X₂.2) D Bop (regionalEnergyMPOBond L q) hw heta h1 hD hB le_rfl
      set gen := o (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD (X₁.2 + X₂.2) D Bop
        (regionalEnergyMPOBond L q))
      obtain ⟨hQstep, hdimS, hBS⟩ := hstep p r hpr hrL hlong gen.1 W hN hfamB hdimW hBW
      set V := ⨆ i, W.map (wordFamily
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (gen.1.2 j)) 1 i).toLinearMap
      have hdimV : Module.finrank ℂ V ≤ D * (d * d) := by
        have h := Submodule.finrank_iSup_map_le_card_mul W (fun i ↦ (wordFamily
          (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (gen.1.2 j)) 1 i).toLinearMap)
        simp only [Fintype.card_fin, pow_one] at h
        exact h.trans (Nat.mul_le_mul hN hdimW)
      have hBV : ∀ v ∈ V, IsIntervalOpenMPS hpr hrL (energyEstimateBond D Bop d b) v := by
        intro v hv
        have h := isIntervalOpenMPS_iSup_wordFamily hpr hrL gen.1.2 hfamB hdimW hBW hv
        rw [pow_one, pow_one] at h
        exact IsOpenMPS.mono h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN))
      have heval := eval_energyNodeProgram_of_valid (width := width) hq Φ h0 w etaLD D Bop ho d b
        step hpk hkr hrL hlong X₁ X₂
      dsimp only at heval
      refine ⟨⟨hQ1, hQ2, ?_⟩, ?_, ?_⟩
      · simp only [energyNodeProgram, forallQueries_bind, forallQueries_lift,
          FreeM.eval_lift, ho.mergeSubspaces, ho.applyWordFamily]
        exact ⟨⟨hdim1, hdim2, hB1, hB2⟩, trivial, hQstep, ⟨hN, hfamB, hdimW, hBW⟩,
          ⟨hZ, hdimV, hBV⟩, trivial⟩
      · rw [heval]; exact hdimS
      · rw [heval]; exact hBS

/-- A quantity attached to the intervals of a chain which is at most `Cleaf` on intervals of length
at most `width`, and otherwise at most the sum over the two halves plus `Cnode`, is at most
`max 1 (r - p) * (Cleaf + Cnode)` on `[p, r)`. Supporting ALVV, arXiv:1602.08828v2,
Theorem 6.1 (`t:alg1`). -/
theorem le_of_interval_halving (C : ∀ p r : ℕ, p ≤ r → r ≤ L → ℕ) {width Cleaf Cnode : ℕ}
    (hwidth : 1 ≤ width)
    (hleaf : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L), r - p ≤ width → C p r hpr hrL ≤ Cleaf)
    (hnode : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L), width < r - p →
      C p r hpr hrL ≤ C p (p + (r - p) / 2) (by omega) (by omega) +
        C (p + (r - p) / 2) r (by omega) hrL + Cnode)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    C p r hpr hrL ≤ max 1 (r - p) * (Cleaf + Cnode) := by
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      C p r hpr hrL + Cnode ≤ max 1 (r - p) * (Cleaf + Cnode) from
    Nat.le_of_add_right_le (hstrong (r - p) p r hpr hrL rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    by_cases hshort : r - p ≤ width
    · exact (Nat.add_le_add_right (hleaf p r hpr hrL hshort) _).trans
        ((one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (le_max_left 1 _)))
    · have h1 := ih (p + (r - p) / 2 - p) (by omega) p (p + (r - p) / 2) (by omega) (by omega) rfl
      have h2 := ih (r - (p + (r - p) / 2)) (by omega) (p + (r - p) / 2) r (by omega) hrL rfl
      have h3 := hnode p r hpr hrL (by omega)
      rw [show max 1 (p + (r - p) / 2 - p) = p + (r - p) / 2 - p by omega] at h1
      rw [show max 1 (r - (p + (r - p) / 2)) = r - (p + (r - p) / 2) by omega] at h2
      rw [show max 1 (r - p) = (p + (r - p) / 2 - p) + (r - (p + (r - p) / 2)) by omega,
        Nat.add_mul]
      omega

/-- **Declared cost of the merge tree with energy estimates**, under every oracle. -/
theorem cost_energyMergeTreeProgram_le (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ)
    (width : ℕ) (hwidth : 1 ≤ width) (D Bop d b Cstep : ℕ) (step : MergedSpaceStep L q)
    (hstep : ∀ p r hpr hrL fam W,
      FreeM.cost o ALVVQuery.queryCost (step p r hpr hrL fam W) ≤ Cstep)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let Cnode := mergeSubspacesCost L q d d b b + generateMPOCost L q D Bop + Cstep +
      energyEstimateCost L q D Bop d b
    FreeM.cost o ALVVQuery.queryCost
        (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width + Cnode) := by
  intro Cnode
  have hnode (p k r : ℕ) (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L) (X₁ X₂) :
      FreeM.cost o ALVVQuery.queryCost
        (energyNodeProgram hq Φ h0 w etaLD D Bop d b step p k r hpk hkr hrL X₁ X₂) ≤ Cnode := by
    simp only [energyNodeProgram, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure,
      ALVVQuery.queryCost]
    dsimp only [Cnode, energyEstimateCost]
    grw [hstep]
    omega
  refine le_of_interval_halving (fun p r hpr hrL ↦ FreeM.cost o ALVVQuery.queryCost
    (energyMergeTreeProgram hq Φ h0 w etaLD D Bop d b step width hwidth p r hpr hrL)) hwidth
    (fun p r hpr hrL hshort ↦ ?_) (fun p r hpr hrL hlong ↦ ?_) p r hpr hrL
  · rw [energyMergeTreeProgram, dite_eq_left_of_eq_true (eq_true hshort), FreeM.cost_bind,
      FreeM.cost_lift, FreeM.cost_pure]
    exact le_rfl
  · rw [energyMergeTreeProgram, dite_eq_right_of_eq_false (eq_false hlong.not_ge),
      FreeM.cost_bind, FreeM.cost_bind, ← Nat.add_assoc]
    exact Nat.add_le_add_left (hnode _ _ _ _ _ _ _ _) _

end BondsAndCost

end TNLean.MPS.AreaLaw.ALVV
