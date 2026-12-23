/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDFilterTrimRefinement
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SoftLDPrintedNodeTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree

/-!
# Valid-oracle and honest-oracle specifications of `ldAlgorithmProgram`

This module combines the unconditional bond and cost guarantees of `LDTreeProgram` with the
fourth-order soft-`Generate` tree failure bound (`SoftLDTreeFamily`, `CanonicalWordTrimTree`)
and Step 3 affine filter-and-trim root refinement (`LDFilterTrimRefinement`) to establish:

- `valid_oracle_soft_ld_tree_good`: Borel measurability and failure probability at most `(L - 1) β`
  for the canonical merge tree powered by any valid oracle's soft-`Generate` MPO families.
- `exists_ldAlgorithmProgram_valid_oracle_spec`: for **every** valid oracle `o` (any valid
  fourth-order soft-`Generate` MPO generator and any orthonormal Ritz eigensolver), simultaneous
  unconditional MPS/MPO bond certification, unconditional declared-cost bound
  `countQueries ≤ cost ≤ ldAlgorithmCostBound`, and high-probability (`≥ 1 - (L - 1) β`)
  orthonormal open-MPS Ritz output of bond `≤ Bout` and energy `≤ E₀ + c₀ + δ`.
- `exists_ldAlgorithmProgram_honest_oracle_spec`: specialization to `ALVVQuery.honestOracle`.

**Scope restriction (cost model and modified tree):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`; tree conventions (full leaves of width `4 ℓ`, one
collective trim per long node, `q ≥ 2`, strictly interior upper cutoff `c₁ < η_LD`, and
lower-estimate soft truncation) follow `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, `fig:merge-prime`, Theorem
`t:aisgaplessefficient` (lines 1424–1437), and Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

open ManyBody (interval)
open Cslib Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ValidOracleTreeAndSpec

/-- Borel measurability, failure probability at most `(L - 1) β`, and root viability/dimension
control for the canonical word-trim merge tree powered by any valid oracle's soft-`Generate` MPO
families. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem valid_oracle_soft_ld_tree_good {L q : ℕ} {K' etaLD w beta : ℝ}
    (hLD : 0 < etaLD) (hq : 2 ≤ q) (hw : 0 < w)
    (hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hUref :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
      let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
      1 ≤ Dref ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ Nat.clog 2 L →
          ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
            Submodule.IsCloseTo (1 / 10000 : ℝ) (G (etaLD - 3 * w * (m : ℝ))) U ∧
            Submodule.IsCloseTo (1 / 10000 : ℝ) U (G (etaLD - 3 * w * (m : ℝ))) ∧
            ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z))
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
    let rG := Module.finrank ℂ (G etaLD)
    let ell := softLDTreeEll q w etaLD
    let width := 4 * ell
    let D := softLDGenerateCount q w etaLD
    let Bop := softLDGenerateMPOBond L q w etaLD
    let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
    let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
    let power := Nat.clog D s
    let count := D ^ power * s
    ∃ (hwidth : 1 ≤ width),
      let N := oracleFamilyN width o hq Φ h0 w etaLD D Bop
      let F := oracleFamilyCLM width o hq Φ h0 w etaLD D Bop
      let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
      let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
      (100 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧ q ^ width ≤ count ∧
        0 < xi ∧ xi ≤ 1) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      (∀ U, Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
        width hwidth 0 L) ≤ count) ∧
      ∀ U ∈ Good,
        Submodule.IsCloseTo (3 / 200 : ℝ)
          (nativeFullIntervalSpace L q (balancedIntervalSpace
            (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L))
          (G (etaLD - 3 * w * Nat.clog 2 L)) := by
  classical
  intro config hRaw G rG ell width D Bop Etree Dref xi s power count
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hell100, _, hD2, _⟩ := softLDTree_parameter_summary (L := L) hq hw hLD.le
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  refine ⟨hwidth, ?_⟩
  intro N F target Good
  obtain ⟨⟨hcount1, hcountPrinted, hleaf, hxi, hxi1⟩, hGoodMeas, hGoodCompl, hfinrank⟩ :=
    soft_ld_tree_good_of_word_families hLD hq hw hdepth hbeta hbeta1 Φ h0 hUref.1 hUref.2 hwidth
      (N := N) (oracleFamilyW width o hq Φ h0 w etaLD D Bop)
      (fun J ↦ (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD
        D Bop hw hLD.le J.property.2.2 h1 le_rfl le_rfl).1)
      (fun J ↦ (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD
        D Bop hw hLD.le J.property.2.2 h1 le_rfl le_rfl).2.2)
  exact ⟨⟨hell100, hD2, hcount1, hcountPrinted, hleaf, hxi, hxi1⟩, hGoodMeas, hGoodCompl,
    fun U ↦ hfinrank U 0 L (Nat.zero_le L) le_rfl,
    fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp
      (by simpa only [Nat.sub_zero, target] using hU.1)⟩

/-- **Valid-oracle high-probability specification of `ldAlgorithmProgram`.** One universal constant
`K > 0` quantified before `etaLD > 0` supplies, for every `K' ≥ K`, `etaLD > 0`, `L, q ≥ 2`,
`w > 0` with `3 w ⌈log₂ L⌉ ≤ etaLD`, `0 ≤ c₀ < c₁ = etaLD - 3 w ⌈log₂ L⌉`, `0 < β < 1`,
`0 < δ < 1`, and **every valid oracle `o`**:
- unconditional MPS/MPO bond certification `ForallQueries o IsBondBounded` and declared cost bound
  `countQueries ≤ cost ≤ ldAlgorithmCostBound` for every Haar sample `U`; and
- a Borel event `Good` of failure at most `(L - 1) β` on which `FreeM.eval o (prog U)` returns
  `dim G(c₀)` orthonormal open-MPS Ritz vectors of bond `≤ Bout` and energy `≤ E₀ + c₀ + δ`.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, Theorem `t:aisgaplessefficient`, and Theorem 6.3
(`t:alg2`, lines 1869–1878). -/
theorem exists_ldAlgorithmProgram_valid_oracle_spec :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hL : 2 ≤ L) (hq : 2 ≤ q) (hw : 0 < w),
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let c₁ := etaLD - 3 * w * (Nat.clog 2 L : ℝ)
      ∀ (c₀ : ℝ), 0 ≤ c₀ → c₀ < c₁ →
      ∀ (beta δ : ℝ), 0 < beta → beta < 1 → 0 < δ → δ < 1 →
      let rG := Module.finrank ℂ (G etaLD)
      let ell := softLDTreeEll q w etaLD
      let width := 4 * ell
      let D := softLDGenerateCount q w etaLD
      let Bop := softLDGenerateMPOBond L q w etaLD
      let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
      let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      let s := Nat.ceil (4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
      let power := Nat.clog D s
      let count := D ^ power * s
      let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
      let A := affineFilterScale L etaLD
      let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
      let xiR := ldAffineRefinementTrimRadius K' L q rG etaLD c₀ c₁ delta'
      let Bout := ldAffineRefinementOutputBond K' L q count rG etaLD c₀ c₁ delta'
      ∃ (hwidth : 1 ≤ width),
        (100 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ Dref ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧
          1 ≤ τ ∧ 0 < xi ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          let prog := fun U : IntervalSamplingChoices L q ↦
            ldAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop power s count xi
              A τ Bout (Module.finrank ℂ (G c₀)) xiR U
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
            ldAlgorithmCostBound L q width D Bop power s count τ xi Bout) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + c₀ + δ := by
  classical
  obtain ⟨K1, hK1, htreeRef⟩ := exists_uniform_bandwidth_ld_tree_reference_bond_log_bound
  obtain ⟨K2, hK2, hrefine⟩ := exists_affine_filter_trim_root_refinement_orthonormal_ritz_output
  refine ⟨max K1 K2, lt_of_lt_of_le hK1 (le_max_left _ _), ?_⟩
  intro K' hKK' etaLD hLD L q w hL hq hw hdepth Φ h0 h1 config hRaw G c₁ c₀ hc₀ hc₀₁
    beta δ hbeta hbeta1 hδ hδ1 rG ell width D Bop Etree Dref xi s power count delta' A τ xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hK1' : K1 ≤ K' := (le_max_left _ _).trans hKK'
  have hK2' : K2 ≤ K' := (le_max_right _ _).trans hKK'
  obtain ⟨_, _, hDref, _, hUref⟩ := htreeRef K' hK1' etaLD hLD L q w (by omega) hw Φ h0 h1
  obtain ⟨hwidth, ⟨hell100, hD2, hcount1, hcountPrinted, hleaf, hxi, _⟩, _, _, _, _⟩ :=
    valid_oracle_soft_ld_tree_good hLD hq hw hdepth hbeta hbeta1 Φ h0 h1 ⟨hDref, hUref⟩
      (ALVVQuery.isValidOracle_honestOracle L q)
  have hDref' : 1 ≤ Dref := by with_reducible exact hDref
  replace hcount1 : 1 ≤ count := by with_reducible exact hcount1
  replace hcountPrinted : count ≤ D * s ^ 2 := by with_reducible exact hcountPrinted
  replace hleaf : q ^ width ≤ count := by with_reducible exact hleaf
  replace hxi : 0 < xi := by with_reducible exact hxi
  have hc₁_lt : c₁ < etaLD := by
    have hclog1 : 1 ≤ Nat.clog 2 L := by
      have : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
      omega
    have hclogR : (1 : ℝ) ≤ (Nat.clog 2 L : ℝ) := by exact_mod_cast hclog1
    dsimp only [c₁]; nlinarith only [hw, hclogR]
  obtain ⟨⟨_, _, hτ1, _, hxiR0, hBout1⟩, hstep3⟩ :=
    hrefine K' hK2' etaLD hLD L q (by omega) Φ h0 h1 c₀ c₁ hc₀ hc₀₁ hc₁_lt count hcount1 δ hδ hδ1
  replace hτ1 : 1 ≤ τ := by with_reducible exact hτ1
  replace hxiR0 : 0 < xiR := by with_reducible exact hxiR0
  replace hBout1 : 1 ≤ Bout := by with_reducible exact hBout1
  refine ⟨hwidth, ⟨hell100, hD2, hDref', hcount1, hcountPrinted, hτ1, hxi, hxiR0, hBout1⟩, ?_⟩
  intro o ho prog
  obtain ⟨_, _, hGoodMeas, hGoodCompl, hS0dim, hS0close⟩ :=
    valid_oracle_soft_ld_tree_good hLD hq hw hdepth hbeta hbeta1 Φ h0 h1 ⟨hDref, hUref⟩ ho
  let N := oracleFamilyN width o hq Φ h0 w etaLD D Bop
  let F := oracleFamilyCLM width o hq Φ h0 w etaLD D Bop
  let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi
    (fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))) (3 / 200)
  replace hGoodMeas : MeasurableSet Good := by with_reducible exact hGoodMeas
  replace hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    with_reducible exact hGoodCompl
  replace hS0dim : ∀ U, Module.finrank ℂ (balancedIntervalSpace
      (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L) ≤ count := by
    with_reducible exact hS0dim
  replace hS0close : ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ)
      (nativeFullIntervalSpace L q (balancedIntervalSpace
        (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L)) (G c₁) := by
    with_reducible exact hS0close
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact forallQueries_isBondBounded_ldAlgorithmProgram_of_valid ho hq Φ h0 h1 hw hLD.le rfl
      hwidth le_rfl le_rfl hleaf le_rfl hxi A hτ1 hxiR0 rfl U
  · intro U
    exact ALVVQuery.countQueries_le_cost o ALVVQuery.queryCost (fun op ↦ op.one_le_queryCost)
      (prog U)
  · intro U
    exact cost_ldAlgorithmProgram_le o hq Φ h0 w etaLD width hwidth D Bop power s count xi
      A τ Bout (Module.finrank ℂ (G c₀)) xiR U
  · refine ⟨_, hGoodMeas, hGoodCompl, fun U hU ↦ ?_⟩
    set S₀ := balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L
    obtain ⟨_, _, _, hdim_le, hritz⟩ := hstep3 S₀ (hS0close U hU) (hS0dim U)
    replace hdim_le : Module.finrank ℂ (G c₀) ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      with_reducible exact hdim_le
    replace hritz : ∀ ψ : Fin (Module.finrank ℂ (G c₀)) → EuclideanSpace ℂ (Fin L → Fin q),
        Orthonormal ℂ ψ →
        (∀ i, ψ i ∈ (nativeFullIntervalSpace L q
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) (Module.finrank ℂ (G c₀))) →
        (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
          minEigenvalue hRaw + c₀ + δ := by
      with_reducible exact hritz
    have heval_tree : FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop power s
        count xi U 0 L (Nat.zero_le L) le_rfl) = S₀ :=
      eval_ldMergeTreeProgram_of_valid ho hq Φ h0 w etaLD width hwidth D Bop power s count xi U 0 L
        (Nat.zero_le L) le_rfl
    have heval_loop : FreeM.eval o (ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count
        (max (ldTreeNodeBond q width count xi) Bout) xiR S₀ τ) =
        fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ :=
      eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) count _ xiR S₀ τ
    have heval_alg : FreeM.eval o (prog U) =
        o (ALVVQuery.ritzExtract count Bout (Module.finrank ℂ (G c₀)) Φ.hamiltonian hRaw
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      dsimp only [prog, ldAlgorithmProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, heval_tree, heval_loop]
    obtain ⟨horth, hmem⟩ := ho.ritzExtract count Bout (Module.finrank ℂ (G c₀)) Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim_le
    rw [heval_alg]
    exact ⟨horth, hritz _ horth hmem⟩

/-- Honest-oracle specialization of `exists_ldAlgorithmProgram_valid_oracle_spec`. -/
theorem exists_ldAlgorithmProgram_honest_oracle_spec :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hL : 2 ≤ L) (hq : 2 ≤ q) (hw : 0 < w),
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let c₁ := etaLD - 3 * w * (Nat.clog 2 L : ℝ)
      ∀ (c₀ : ℝ), 0 ≤ c₀ → c₀ < c₁ →
      ∀ (beta δ : ℝ), 0 < beta → beta < 1 → 0 < δ → δ < 1 →
      let rG := Module.finrank ℂ (G etaLD)
      let ell := softLDTreeEll q w etaLD
      let width := 4 * ell
      let D := softLDGenerateCount q w etaLD
      let Bop := softLDGenerateMPOBond L q w etaLD
      let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
      let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      let s := Nat.ceil (4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
      let power := Nat.clog D s
      let count := D ^ power * s
      let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
      let A := affineFilterScale L etaLD
      let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
      let xiR := ldAffineRefinementTrimRadius K' L q rG etaLD c₀ c₁ delta'
      let Bout := ldAffineRefinementOutputBond K' L q count rG etaLD c₀ c₁ delta'
      ∃ (hwidth : 1 ≤ width),
        let o : {ι : Type} → ALVVQuery L q ι → ι := ALVVQuery.honestOracle (L := L) (q := q)
        let prog := fun U : IntervalSamplingChoices L q ↦
          ldAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop power s count xi
            A τ Bout (Module.finrank ℂ (G c₀)) xiR U
        (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
        (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
        (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
          ldAlgorithmCostBound L q width D Bop power s count τ xi Bout) ∧
        ∃ Good : Set (IntervalSamplingChoices L q),
          MeasurableSet Good ∧
          intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
          ∀ U ∈ Good,
            let ψ := FreeM.eval o (prog U)
            Orthonormal ℂ ψ ∧
            (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
            ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
              minEigenvalue hRaw + c₀ + δ := by
  obtain ⟨K, hK, hspec⟩ := exists_ldAlgorithmProgram_valid_oracle_spec
  refine ⟨K, hK, fun K' hKK' etaLD hLD L q w hL hq hw hdepth Φ h0 h1 c₀ hc₀ hc₀₁ beta δ hbeta
    hbeta1 hδ hδ1 ↦ ?_⟩
  obtain ⟨hwidth, _, hall⟩ :=
    hspec K' hKK' etaLD hLD L q w hL hq hw hdepth Φ h0 h1 c₀ hc₀ hc₀₁ beta δ hbeta hbeta1 hδ hδ1
  exact ⟨hwidth, hall _ (ALVVQuery.isValidOracle_honestOracle L q)⟩

end ValidOracleTreeAndSpec

end TNLean.MPS.AreaLaw.ALVV
