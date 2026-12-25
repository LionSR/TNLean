/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDFilterTrimRefinement
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.Parameter.ViableRefinementParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SoftLDPrintedNodeTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyTreeSpec
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Specification of `ldAlgorithmProgram`

This module combines the unconditional bond and cost guarantees of `LDTreeProgram` with the
fourth-order soft-`Generate` tree failure bound (`SoftLDTreeFamily`, `CanonicalWordTrimTree`)
and Step 3 affine filter-and-trim root refinement (`LDFilterTrimRefinement`) to establish:

- `valid_oracle_soft_ld_tree_good`: failure probability at most `(L - 1) β` for the merge tree with
  energy estimates under any valid oracle.
- `exists_ldAlgorithmProgram_valid_oracle_spec`: for **every** valid oracle `o` (any valid
  fourth-order soft-`Generate` MPO generator and any orthonormal Ritz eigensolver), simultaneous
  unconditional MPS/MPO bond certification, unconditional declared-cost bound
  `countQueries ≤ cost ≤ ldAlgorithmCostBound`, and high-probability (`≥ 1 - (L - 1) β`)
  orthonormal open-MPS Ritz output of bond `≤ Bout` and energy `≤ E₀ + c₀ + δ`.

**Scope restriction (cost model and modified tree):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`; tree conventions (one collective
trim per node, `q ≥ 2`, strictly interior upper cutoff `c₁ < η_LD`, and lower-estimate soft
truncation) follow `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. As in the source, the tree starts at single
sites and calls `Generate` on every interval of two or more sites.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, `fig:merge-prime`, Theorem
`t:aisgaplessefficient` (lines 1424–1437), and Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

open ManyBody (interval)
open Cslib Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ValidOracleTreeAndSpec

/-- For every valid oracle, the space that the merge tree with energy estimates computes for the
whole chain is close to the states of energy at most `η_LD - 3 w ⌈log₂ L⌉` above the least one,
except with probability `(L - 1) β`, and its dimension is always bounded.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem valid_oracle_soft_ld_tree_good {L q : ℕ} {etaLD w beta : ℝ} {Dref : ℕ}
    (hLD : 0 < etaLD) (hq : 2 ≤ q) (hw : 0 < w)
    (hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hDref : 1 ≤ Dref)
    (hUref :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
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
    ∀ rG : ℕ, Module.finrank ℂ (G etaLD) ≤ rG →
    let ell := softLDTreeEll q w etaLD
    let D := softLDGenerateCount q w etaLD
    let Bop := softLDGenerateMPOBond L q w etaLD
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
    let power := Nat.clog D s
    let count := D ^ power * s
    let T := fun U : IntervalSamplingChoices L q ↦
      energyIntervalTree le_rfl (ldTreeSpace o hq Φ h0 w etaLD D Bop power s xi)
        (oracleTreeEnergy o hq Φ h0 w etaLD D Bop count (ldTreeNodeBond q 1 count xi)) U 0 L
    (100 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧ q ≤ count ∧
      0 < xi ∧ xi ≤ 1) ∧
    (∀ U, Module.finrank ℂ (T U).1 ≤ count) ∧
    ∃ Good : Set (IntervalSamplingChoices L q), MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (T U).1)
        (G (etaLD - 3 * w * Nat.clog 2 L)) := by
  classical
  intro config hRaw G rG hrG_le ell D Bop xi s power count T
  let : Nonempty (Fin L → Fin q) := config
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hell100, _, hD2, _⟩ := softLDTree_parameter_summary (L := L) hq hw hLD.le
  have hxi : 0 < xi := (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0)
    (Nat.zero_le L) hDref).1
  have hrG : 1 ≤ rG :=
    (Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)).trans hrG_le
  obtain ⟨hcount1, hcountPrinted, hleaf⟩ :=
    soft_ld_node_count_bounds (width := 1) hLD.le hq hw hrG hbeta hbeta1 (by omega)
  have hdim (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
      Module.finrank ℂ (energyIntervalTree le_rfl (ldTreeSpace o hq Φ h0 w etaLD D Bop power s xi)
        (oracleTreeEnergy o hq Φ h0 w etaLD D Bop count (ldTreeNodeBond q 1 count xi))
        U p r).1 ≤ count := by
    rw [← eval_ldMergeTreeProgram_of_valid ho hq Φ h0 w etaLD 1 le_rfl D Bop power s count xi U p r
      hpr hrL]
    exact (forallQueries_isBondBounded_ldMergeTreeProgram_of_valid ho hq Φ h0 h1 hw hLD.le le_rfl
      le_rfl le_rfl hleaf le_rfl hxi U p r hpr hrL).2.1
  refine ⟨⟨hell100, hD2, hcount1, hcountPrinted, (pow_one q).symm.trans_le hleaf, hxi,
    treeTrimRadius_le_one hDref⟩, fun U ↦ hdim U 0 L (Nat.zero_le L) le_rfl, ?_⟩
  obtain ⟨Good, hGoodMeas, hGoodCompl, hGood⟩ := energyTree_joint_failure_le ho hq h1 hw le_rfl
    le_rfl (fun I ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L I.1.val I.2.val → Fin q)))
    (ldTreeSpace o hq Φ h0 w etaLD D Bop power s xi)
    (fun J e W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalWordTrim _ power s xi W hW)
    (fun p r ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p)))
    (fun J ↦ by
      obtain ⟨⟨p, r⟩, hpr, hrL, hlong⟩ := J
      dsimp only at hpr hrL hlong ⊢
      obtain ⟨hleft, hright⟩ := clog_two_half_add_one_le (n := r - p) (by omega)
      have hKL : Nat.clog 2 (r - p) ≤ Nat.clog 2 L := Nat.clog_mono_right 2 (by omega)
      have hcast : ((Nat.clog 2 (r - p) - 1 : ℕ) : ℝ) + 1 ≤ Nat.clog 2 L := by
        exact_mod_cast (by omega : Nat.clog 2 (r - p) - 1 + 1 ≤ Nat.clog 2 L)
      refine ⟨etaLD - 3 * w * (Nat.clog 2 (r - p) - 1 : ℕ), ?_, ?_, ?_⟩
      · nlinarith only [hdepth, hcast, hw]
      · exact sub_le_self _ (by positivity)
      · intro x y hxy
        have hlog : Nat.clog 2 (y - x) ≤ Nat.clog 2 (r - p) - 1 := by
          rcases hxy with h | h <;> obtain ⟨hx, hy⟩ := Prod.mk.inj h <;> rw [hx, hy]
          · rw [Nat.add_sub_cancel_left]; omega
          · rw [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]; omega
        exact Submodule.spectralSpanLE_mono_cutoff _ _ (add_le_add_right (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hlog) (by positivity)) _) _))
    hdim (ENNReal.ofReal beta)
    (fun J e hF S₁ S₂ ↦ rankUnitaryHaar_soft_ld_node_failure_le hLD hq hw hdepth hbeta hbeta1 Φ h0
      hDref hUref hxi.le le_rfl J.property.2.1 (by have := J.property; omega) _ hF
      (by omega) (by have := J.property; omega) rG hrG_le S₁ S₂)
  exact ⟨Good, hGoodMeas, hGoodCompl, fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp
    (by simpa only [Nat.sub_zero] using hGood U hU)⟩

/-- **Valid-oracle high-probability specification of `ldAlgorithmProgram`.** One universal constant
`K > 0` quantified before `etaLD > 0` supplies, for every `K' ≥ K`, `etaLD > 0`, `L, q ≥ 2`,
`w > 0` with `3 w ⌈log₂ L⌉ ≤ etaLD`, `0 ≤ c₀ < c₁ = etaLD - 3 w ⌈log₂ L⌉`, `0 < β < 1`,
`0 < δ < 1`, every upper bound `rG` of `dim G(etaLD)`, `k = dim G(c₀)`, and **every valid oracle
`o`**:
- unconditional MPS/MPO bond certification `ForallQueries o IsBondBounded` and declared cost bound
  on `cost`, which is at least `countQueries`, for every Haar sample `U`; and
- a Borel event `Good` of failure at most `(L - 1) β` on which `FreeM.eval o (prog U)` returns
  `k` orthonormal open-MPS Ritz vectors of bond `≤ Bout` and energy `≤ E₀ + c₀ + δ`.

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
      ∀ rG k : ℕ, Module.finrank ℂ (G etaLD) ≤ rG → Module.finrank ℂ (G c₀) = k →
      let ell := softLDTreeEll q w etaLD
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
      (100 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ Dref ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧
        1 ≤ τ ∧ 0 < xi ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
      ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
        let prog := fun U : IntervalSamplingChoices L q ↦
          ldAlgorithmProgram hq Φ h0 w etaLD 1 le_rfl D Bop power s count xi
            A τ Bout k xiR U
        (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
        (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
        (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
          max 1 L * energyEstimateCost L q D Bop count (ldTreeNodeBond q 1 count xi) +
            ldAlgorithmCostBound L q 1 D Bop power s count τ xi Bout) ∧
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
  rintro K' hKK' etaLD hLD L q w hL hq hw hdepth Φ h0 h1 config hRaw G c₁ c₀ hc₀ hc₀₁
    beta δ hbeta hbeta1 hδ hδ1 rG _ hrG_le rfl ell D Bop Etree Dref xi s power count delta' A τ
    xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hK1' : K1 ≤ K' := (le_max_left _ _).trans hKK'
  have hK2' : K2 ≤ K' := (le_max_right _ _).trans hKK'
  obtain ⟨_, _, hD, _, hU⟩ := htreeRef K' hK1' etaLD hLD L q w (by omega) hw Φ h0 h1
  have hDle : Module.finrank ℂ (G etaLD) ^ 2 * ⌊Real.exp (uniformLDBasisLogBound K' L q
      (Module.finrank ℂ (G etaLD)) etaLD (3 * w) (1 / 10000))⌋₊ ≤ Dref :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hrG_le 2) (Nat.floor_mono (Real.exp_le_exp.mpr
      (uniformLDBasisLogBound_mono (hK1.trans_le hK1') le_rfl hLD (by positivity) le_rfl (by omega)
        hrG_le (by norm_num) (by norm_num))))
  have hDref : 1 ≤ Dref := le_trans (by with_reducible exact hD) hDle
  have hUref : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.clog 2 L →
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo (1 / 10000 : ℝ) (G (etaLD - 3 * w * (m : ℝ))) U ∧
        Submodule.IsCloseTo (1 / 10000 : ℝ) U (G (etaLD - 3 * w * (m : ℝ))) ∧
        ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z) := by
    intro m hm hmL
    obtain ⟨U, hGU, hUG, hMPS⟩ := hU m hm hmL
    exact ⟨U, by with_reducible exact hGU, by with_reducible exact hUG,
      fun y hy ↦ IsOpenMPS.mono (by with_reducible exact hMPS y hy) hDle⟩
  obtain ⟨⟨hell100, hD2, hcount1, hcountPrinted, hleaf, hxi, _⟩, _⟩ :=
    valid_oracle_soft_ld_tree_good hLD hq hw hdepth hbeta hbeta1 Φ h0 h1 hDref hUref
      (ALVVQuery.isValidOracle_honestOracle L q) rG hrG_le
  replace hcount1 : 1 ≤ count := by with_reducible exact hcount1
  replace hcountPrinted : count ≤ D * s ^ 2 := by with_reducible exact hcountPrinted
  replace hleaf : q ≤ count := by with_reducible exact hleaf
  replace hxi : 0 < xi := by with_reducible exact hxi
  have hc₁_lt : c₁ < etaLD := by
    have hclog1 : 1 ≤ Nat.clog 2 L := by
      have : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
      omega
    have hclogR : (1 : ℝ) ≤ (Nat.clog 2 L : ℝ) := by exact_mod_cast hclog1
    dsimp only [c₁]; nlinarith only [hw, hclogR]
  obtain ⟨⟨_, _, hτ1, _, hxiR0, hBout1⟩, hstep3⟩ :=
    hrefine K' hK2' etaLD hLD L q (by omega) Φ h0 h1 c₀ c₁ hc₀ hc₀₁ hc₁_lt count hcount1 δ hδ hδ1
      rG hrG_le
  replace hτ1 : 1 ≤ τ := by with_reducible exact hτ1
  replace hxiR0 : 0 < xiR := by with_reducible exact hxiR0
  replace hBout1 : 1 ≤ Bout := by with_reducible exact hBout1
  refine ⟨⟨hell100, hD2, hDref, hcount1, hcountPrinted, hτ1, hxi, hxiR0, hBout1⟩, ?_⟩
  intro o ho prog
  obtain ⟨_, hS0dim, Good, hGoodMeas, hGoodCompl, hS0close⟩ :=
    valid_oracle_soft_ld_tree_good hLD hq hw hdepth hbeta hbeta1 Φ h0 h1 hDref hUref ho rG
      hrG_le
  let T := fun U : IntervalSamplingChoices L q ↦
    energyIntervalTree le_rfl (ldTreeSpace o hq Φ h0 w etaLD D Bop power s xi)
      (oracleTreeEnergy o hq Φ h0 w etaLD D Bop count (ldTreeNodeBond q 1 count xi)) U 0 L
  replace hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    with_reducible exact hGoodCompl
  replace hS0dim : ∀ U, Module.finrank ℂ (T U).1 ≤ count := by
    with_reducible exact hS0dim
  replace hS0close : ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ)
      (nativeFullIntervalSpace L q (T U).1) (G c₁) := by
    with_reducible exact hS0close
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact forallQueries_isBondBounded_ldAlgorithmProgram_of_valid ho hq Φ h0 h1 hw hLD.le
      le_rfl le_rfl le_rfl ((pow_one q).trans_le hleaf) le_rfl hxi A hτ1 hxiR0 rfl U
  · intro U
    exact countQueries_le_cost o ALVVQuery.queryCost (fun op ↦ op.one_le_queryCost)
      (prog U)
  · intro U
    exact cost_ldAlgorithmProgram_le o hq Φ h0 w etaLD 1 le_rfl D Bop power s count xi
      A τ Bout (Module.finrank ℂ (G c₀)) xiR U
  · refine ⟨Good, hGoodMeas, hGoodCompl, fun U hU ↦ ?_⟩
    set S₀ := (T U).1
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
    have heval_tree : FreeM.eval o (ldMergeTreeProgram hq Φ h0 w etaLD 1 le_rfl D Bop power s
        count xi U 0 L (Nat.zero_le L) le_rfl) = T U :=
      eval_ldMergeTreeProgram_of_valid ho hq Φ h0 w etaLD 1 le_rfl D Bop power s count xi U 0 L
        (Nat.zero_le L) le_rfl
    have heval_loop : FreeM.eval o (ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count
        (max (ldTreeNodeBond q 1 count xi) Bout) xiR S₀ τ) =
        fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ :=
      eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) count _ xiR S₀ τ
    have heval_alg : FreeM.eval o (prog U) =
        o (ALVVQuery.ritzExtract count Bout (Module.finrank ℂ (G c₀)) Φ.hamiltonian hRaw
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      dsimp only [prog, ldAlgorithmProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, heval_tree,
        FreeM.eval_pure, heval_loop]
    obtain ⟨horth, hmem⟩ := ho.ritzExtract count Bout (Module.finrank ℂ (G c₀)) Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim_le
    rw [heval_alg]
    exact ⟨horth, hritz _ horth hmem⟩

end ValidOracleTreeAndSpec

end TNLean.MPS.AreaLaw.ALVV
