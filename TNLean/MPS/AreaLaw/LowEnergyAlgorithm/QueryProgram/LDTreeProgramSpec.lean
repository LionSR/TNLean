/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDFilterTrimRefinement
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
  obtain ⟨hell100, hDc2, hD2, _, _, _, _, _⟩ :=
    softLDTree_parameter_summary (L := L) hq hw hLD.le
  change 2 ≤ D at hD2
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  obtain ⟨hDref, hUrefM⟩ := hUref
  replace hDref : 1 ≤ Dref := by with_reducible exact hDref
  replace hUrefM : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.clog 2 L →
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo (1 / 10000 : ℝ) (G (etaLD - 3 * w * (m : ℝ))) U ∧
        Submodule.IsCloseTo (1 / 10000 : ℝ) U (G (etaLD - 3 * w * (m : ℝ))) ∧
        ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z) := by
    with_reducible exact hUrefM
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hs, _, htail, hfailure⟩ := Real.viable_node_uniform_sampling_size hD2 hrG hbeta hbeta1.le
  have hs2 : 2 ≤ s := by
    have h1r : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG)
    have h2r : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have h3r : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div hbeta).2 hbeta1.le)
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG
    have hA : 1 ≤ 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta) := by
        linarith only [h1r, h2r, h3r]
    have hceil : 4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)) ≤ (s : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrGR, hA, hceil])
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq⟩ := merge_single_base_printed_node_bounds hD2 hs2
  have hcount1 : 1 ≤ count := Nat.mul_pos (pow_pos (by omega) power) (by omega)
  have hleaf : q ^ width ≤ count := by
    have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hq4 : q ^ width ≤ (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
      (Nat.pow_le_pow_right (by omega) (show width ≤ 8 * ell by dsimp only [width]; omega)).trans
        (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega) hk1)
    have hqD : q ^ width ≤ D :=
      hq4.trans (by dsimp only [D, softLDGenerateCount]; nlinarith only [hDc2])
    exact (hqD.trans (Nat.le_self_pow (by omega) D)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hxi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := treeTrimRadius_le_one hDref
  refine ⟨hwidth, ?_⟩
  intro N F target Good
  have hN : ∀ J : LongIntervalIndex L width, N J ≤ D := fun J ↦
    (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD D Bop
      hw hLD.le J.property.2.2 h1 le_rfl le_rfl).1
  have hpre : ∀ J : LongIntervalIndex L width,
      IsSoftLDLongIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0
        (oracleFamilyW width o hq Φ h0 w etaLD D Bop J) := fun J ↦
    (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD D Bop
      hw hLD.le J.property.2.2 h1 le_rfl le_rfl).2.2
  have hGmono {u v : ℝ} (huv : u ≤ v) : G u ≤ G v :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by
        linarith only [config, hRaw, huv])
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    with_reducible_and_instances
      apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth
        (by omega) N F hN hxi.le hxi1 hleaf le_rfl target (by norm_num)
    intro J
    obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J
    dsimp only
    intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨hleft, hright⟩ := clog_two_half_add_one_le (n := r - p) (by omega)
    obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
      ⟨Nat.clog 2 (r - p) - 1, by omega⟩
    have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
      have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
    let etaJ := etaLD - 3 * w * Klev
    have hbuffer : 3 * w ≤ etaJ := by
      have hmul : 3 * w * ((Klev : ℝ) + 1) ≤ 3 * w * (Nat.clog 2 L : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hKL') (by positivity)
      dsimp only [etaJ]; linarith only [hdepth, hmul]
    have hetaLD : etaJ ≤ etaLD := by
      have h0K : 0 ≤ 3 * w * (Klev : ℝ) := by positivity
      dsimp only [etaJ]; linarith only [h0K]
    have hchild (u v : ℕ) (huv : Nat.clog 2 (v - u) + 1 ≤ Nat.clog 2 (r - p)) :
        G etaJ ≤ target u v := hGmono (by
      have hmul : 3 * w * (Nat.clog 2 (v - u) : ℝ) ≤ 3 * w * (Klev : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ Klev)) (by positivity)
      dsimp only [etaJ]; linarith only [hmul])
    have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
      (by simpa only [Nat.add_sub_cancel_left] using hleft)))
    have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
      (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
        using hright)))
    let Jidx : LongIntervalIndex L width := ⟨(p, r), hpr, hrL, hlongJ⟩
    obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, hpc⟩ := hpre Jidx
    obtain ⟨_, _, _, _, _, heta⟩ := hpc e (fun _ _ ↦ by
        linarith only [hbeta, hbeta1]) (fun _ _ ↦ le_rfl)
    obtain ⟨Thi, Tlo, Delta, hDelta, _, hupper, hlower, htrade, himprove⟩ :=
      heta etaJ (by linarith only [hbuffer, hw]) hetaLD
    let RC := Entropy.regionTensorCoordinates q (interval L p r)
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
      hpk hkr hD2 hs hc1 hsc (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
      (spectralSpanLE_ne_bot_nonneg hRaw (by linarith only [hbuffer, hw]))
      le_rfl hupper hlower hDelta htrade.le (F Jidx)
      (fun pow Ssub delta hS hdelta ↦ by
        rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
        exact (himprove pow Ssub delta hS hdelta).2) S1 S2 hS1' hS2' hd1 hd2
    have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
      rw [LinearEquiv.finrank_map_eq]
      have hThi := hupper.finrank_le (by norm_num)
      replace hThi : Module.finrank ℂ Thi ≤ Module.finrank ℂ (G etaJ) := by
        with_reducible exact hThi
      exact hThi.trans (Submodule.finrank_mono (hGmono hetaLD))
    have hQ : Module.finrank ℂ (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) ≤
        D ^ 12 * s ^ 6 :=
      ((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
        (Nat.mul_le_mul hd1 hd2)).trans hcountsq
    refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
      (((samplingFailureBound_mono_dim hdimThi).trans (hfailure _ hQ)).trans htail)))
    intro u hfail himage
    apply hfail
    with_reducible_and_instances obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUrefM (Klev + 1) (by omega) hKL'
    rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
      dsimp only [etaJ]; push_cast; ring] at hGU hUG
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r s
          (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) u).map
            (wordFamily (F Jidx) power i).toLinearMap)
        ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]
      exact Submodule.IsCloseTo.of_le himage (by norm_num)
    have hT : G (etaJ - 3 * w) = target p r :=
      congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep
    dsimp only
    rw [← hT]
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
      hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
  refine ⟨⟨hell100, hD2, hcount1, hcountPrinted, hleaf, hxi, hxi1⟩, hGoodMeas, hGoodCompl,
    fun U ↦ finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth (by omega)
      N F hN hxi.le hxi1 hleaf le_rfl U 0 L (Nat.zero_le L) le_rfl,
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
