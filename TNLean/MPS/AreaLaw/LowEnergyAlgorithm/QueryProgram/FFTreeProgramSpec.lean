/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGConstantNodeParent

/-!
# Valid-oracle and honest-oracle specifications of `ffAlgorithmProgram`

This module combines the unconditional bond and declared-cost guarantees of `FFTreeProgram` with
the half-scale frustration-free improving family (`ALVVQuery.generateFFMPOFamily`), the canonical
word-trim tree failure bound (`CanonicalWordTrimTree`, `DGConstantNodeParent`), and Step 3 affine
filter-and-trim Ritz refinement (`DGAffineFilterRefinement`) to establish:

- `ffHalfScale_parameter_bounds`: verifies `1 ≤ ℓ`, `2 ≤ D`, `q ^ (4 ℓ) ≤ D`, and `1 ≤ Bop` for
  the `(L)`-independent half-scale frustration-free parameters.
- `valid_oracle_ff_tree_good`: Borel measurability, failure probability at most `(L - 1) β`,
  unconditional root dimension `≤ count = D^{⌈log_D s⌉} s`, and root `3 / 200`-closeness to
  `ℂ ∙ Γ` for **every** valid oracle `o`.
- `exists_ffAlgorithmProgram_valid_oracle_spec`: for **every** valid oracle `o`, simultaneous
  unconditional MPS/MPO bond certification, unconditional declared-cost bound
  `countQueries ≤ cost ≤ ldAlgorithmCostBound`, and high-probability (`≥ 1 - (L - 1) β`) unit
  open-MPS output `z` of bond `≤ Bout`, mutually `δ / 2`-close to `ℂ ∙ Γ`, with energy `≤ δ`.
- `exists_ffAlgorithmProgram_honest_oracle_spec`: specialization to `ALVVQuery.honestOracle`.

**Scope restriction (cost model):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`; single-round canonical word-trim tree conventions follow
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisff` (lines 1580–1609) and Theorem `t:unique`
(lines 1829–1855).
-/

open ManyBody (interval)
open Cslib Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section FFValidOracleSpec

/-- Basic positivity and leaf-width inequalities for the `(L)`-independent half-scale
frustration-free improving-family parameters at `q ≥ 2` and `γ > 0`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisff` and Theorem `t:unique`. -/
theorem ffHalfScale_parameter_bounds {q : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) :
    let ell := ffHalfScaleEll q γ
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    1 ≤ ell ∧ 2 ≤ D ∧ q ^ (4 * ell) ≤ D ∧ 1 ≤ Bop := by
  intro ell D Bop
  have hA1 : 1 ≤ ffHalfScaleConst :=
    (Classical.choose_spec exists_ff_half_scale_improving_family_regionTensorCoordinates).1
  have hg : 0 < min γ 1 := lt_min hγ zero_lt_one
  have hg1 : min γ 1 ≤ 1 := min_le_right γ 1
  have hd : max q 2 = q := max_eq_left hq
  have hlogd : 0 ≤ Real.log ((max q 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ max q 2 by omega))
  have hlogg : 0 ≤ Real.log (1 / min γ 1) := Real.log_nonneg ((one_le_div hg).2 hg1)
  set u : ℝ := 1 + Real.log ((max q 2 : ℕ) : ℝ) + Real.log (1 / min γ 1)
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogd, hlogg]
  have harg1 : 1 ≤ ffHalfScaleConst * u ^ 2 / min γ 1 := by
    rw [one_le_div hg]
    have husq : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have hAu : 1 ≤ ffHalfScaleConst * u ^ 2 := by nlinarith only [hA1, husq]
    linarith only [hAu, hg1]
  have hell1 : 1 ≤ ell := Nat.one_le_ceil_iff.mpr (by linarith only [harg1])
  have hD_eq : D = (q * ell ^ 2) ^ (22 * ell) := by dsimp only [D, ffHalfScaleCount]; rw [hd]
  have hq_le : q ≤ q * ell ^ 2 := Nat.le_mul_of_pos_right q (pow_pos (by omega) 2)
  have hleaf : q ^ (4 * ell) ≤ D := by
    rw [hD_eq]
    calc q ^ (4 * ell) ≤ (q * ell ^ 2) ^ (4 * ell) := Nat.pow_le_pow_left hq_le _
      _ ≤ (q * ell ^ 2) ^ (22 * ell) := Nat.pow_le_pow_right (by omega) (by omega)
  have hD2 : 2 ≤ D := (hq.trans (Nat.le_self_pow (by omega) q)).trans hleaf
  have hBop1 : 1 ≤ Bop := by
    dsimp only [Bop, ffHalfScaleMPOBond]
    exact Nat.one_le_pow _ _ (by omega)
  exact ⟨hell1, hD2, hleaf, hBop1⟩

private lemma minEigenvalue_eq_zero_of_ff {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {γ : ℝ} (hγ : 0 < γ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΓ0 : Γ ≠ 0) (hΓ : Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q),
      Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    minEigenvalue hRaw = 0 ∧
      Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw) =
        ℂ ∙ Γ ∧
      Module.finrank ℂ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw)) = 1 := by
  intro config hRaw
  let : Nonempty (Fin L → Fin q) := config
  have hG0 : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues 0 = ℂ ∙ Γ :=
    hRaw.spectralSpanLE_zero_eq_span_singleton hγ Γ hΓ huniq hgap
  have hge0 : 0 ≤ minEigenvalue hRaw := by
    obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
    rcases hgap _ (hi0 ▸ hRaw.eigenvalues_mem_spectrum_real i0) with h | h
    · exact h.symm.le
    · linarith only [h, hγ]
  have hle0 : minEigenvalue hRaw ≤ 0 := by
    have hex : ∃ j, hRaw.eigenvalues j ≤ 0 := by
      by_contra hall
      push Not at hall
      have hbot : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hle : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues 0 ≤ ⊥ := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          exact absurd hj (not_le.mpr (hall j))
        exact hle hv
      rw [hG0] at hbot
      exact hΓ0 ((Submodule.eq_bot_iff _).mp hbot Γ (Submodule.mem_span_singleton_self Γ))
    obtain ⟨j, hj⟩ := hex
    exact (minEigenvalue_le hRaw j).trans hj
  have hmin0 : minEigenvalue hRaw = 0 := le_antisymm hle0 hge0
  rw [hmin0, hG0]
  exact ⟨rfl, rfl, finrank_span_singleton hΓ0⟩

/-- **Valid-oracle canonical word-trim tree failure bound (`≤ (L - 1) β`) for unique
frustration-free ground states.** Uses `ALVVQuery.generateFFMPOFamily` with `(L)`-independent
family size `D = ffHalfScaleCount q γ` and open-MPO bond `Bop = ffHalfScaleMPOBond q γ`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem valid_oracle_ff_tree_good {L q : ℕ} {γ beta : ℝ}
    (hq : 2 ≤ q) (hγ : 0 < γ) (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (Γ : EuclideanSpace ℂ (Fin L → Fin q)) (hΓ0 : Γ ≠ 0)
    (hΓ : Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q),
      Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z)
    {Dref : ℕ} (hDref : 1 ≤ Dref)
    (hUref : ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Submodule.IsCloseTo (1 / 10000 : ℝ) (ℂ ∙ Γ) U ∧
      Submodule.IsCloseTo (1 / 10000 : ℝ) U (ℂ ∙ Γ) ∧
      ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z))
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) :
    let ell := ffHalfScaleEll q γ
    let width := 4 * ell
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
    let power := Nat.clog D s
    let count := D ^ power * s
    ∃ (hwidth : 1 ≤ width),
      let N := oracleFFFamilyN width o hq Φ h0 γ D Bop
      let F := oracleFFFamilyCLM width o hq Φ h0 γ D Bop
      let Good := canonicalWordTrimTreeGood hwidth N F power s xi (ℂ ∙ Γ) (3 / 200)
      (1 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧ q ^ width ≤ count ∧
        0 < xi ∧ xi ≤ 1) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      (∀ U, Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
        width hwidth 0 L) ≤ count) ∧
      ∀ U ∈ Good,
        Submodule.IsCloseTo (3 / 200 : ℝ)
          (nativeFullIntervalSpace L q (balancedIntervalSpace
            (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L))
          (ℂ ∙ Γ) := by
  classical
  intro ell width D Bop xi s power count
  obtain ⟨hell1, hD2, hqD, _⟩ := ffHalfScale_parameter_bounds hq hγ
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  have hs_raw := Real.viable_node_uniform_sampling_size hD2 (le_refl 1) hbeta hbeta1.le
  dsimp only [] at hs_raw
  have hs_eq : Nat.ceil (4096 * ((1 : ℕ) : ℝ) *
      (1 + Real.log ((1 : ℕ) : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta))) = s := by
    dsimp only [s]; simp only [Nat.cast_one, mul_one, Real.log_one, add_zero]
  rw [hs_eq] at hs_raw
  obtain ⟨hs1, _, htail, hfailure⟩ := hs_raw
  have hs2 : 2 ≤ s := by
    simpa only [Nat.cast_one, mul_one, Real.log_one, add_zero] using
      two_le_uniform_sample_size (by omega : 1 ≤ D) le_rfl hbeta hbeta1.le
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq⟩ := merge_single_base_printed_node_bounds hD2 hs2
  have hD0 : 0 < D := lt_of_lt_of_le (by decide : 0 < 2) hD2
  have hs0 : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) hs2
  have hcount1 : 1 ≤ count := Nat.mul_pos (pow_pos hD0 power) hs0
  have hleaf : q ^ width ≤ count :=
    (hqD.trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hc1) D)).trans
      (Nat.le_mul_of_pos_right _ hs0)
  have hxi : 0 < xi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := by
    have hDR : (1 : ℝ) ≤ Dref := by exact_mod_cast hDref
    have hsq : (1 : ℝ) ≤ Real.sqrt ((L : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((L : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) L])
    have hden : (1 : ℝ) ≤ 1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
      nlinarith only [hDR, hsq]
    exact (div_le_one (by linarith only [hden])).mpr hden
  have hff : ∃ Γ' : EuclideanSpace ℂ (Fin L → Fin q), Γ' ≠ 0 ∧
      Matrix.mulVec Φ.hamiltonian Γ'.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ') ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) := ⟨Γ, hΓ0, hΓ, huniq, hgap⟩
  obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref
  refine ⟨hwidth, ?_⟩
  intro N F Good
  have hN : ∀ J : LongIntervalIndex L width, N J ≤ D := fun J ↦
    (ho.generateFFMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 γ D Bop
      hγ J.property.2.2 h1 hff le_rfl le_rfl).1
  have hfam : ∀ J : LongIntervalIndex L width,
      IsFFHalfScaleLongIntervalWordFamily γ J.val.1 J.val.2 Φ h0
        (oracleFFFamilyW width o hq Φ h0 γ D Bop J) := fun J ↦
    (ho.generateFFMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 γ D Bop
      hγ J.property.2.2 h1 hff le_rfl le_rfl).2.2
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hG0 : Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues 0 = ℂ ∙ Γ :=
    hH.spectralSpanLE_zero_eq_span_singleton hγ Γ hΓ huniq hgap
  have hGne : (ℂ ∙ Γ) ≠ ⊥ := fun h ↦
    hΓ0 ((Submodule.eq_bot_iff _).mp h Γ (Submodule.mem_span_singleton_self Γ))
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGood hwidth N F power s xi (ℂ ∙ Γ) (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    apply intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound hwidth (by omega)
      N F hN hxi.le hxi1 hleaf le_rfl (ℂ ∙ Γ) (by norm_num)
    intro J j hpj hjr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨Delta, hDelta, htrade, himprove⟩ := hfam J
    rw [hG0] at himprove
    let RC := Entropy.regionTensorCoordinates q (interval L J.val.1 J.val.2)
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_base hpj hjr hD2 hs1
      hc1 hsc (ℂ ∙ Γ) (ℂ ∙ Γ) hGne (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      (Submodule.isCloseTo_of_le (le_refl (0 : ℝ)) le_rfl)
      (Submodule.isCloseTo_of_le (le_refl (0 : ℝ)) le_rfl)
      hDelta.le htrade (F J) himprove S1 S2 hS1 hS2 hd1 hd2
    have hdimG : Module.finrank ℂ ((ℂ ∙ Γ).map RC.toLinearEquiv.toLinearMap) = 1 := by
      rw [LinearEquiv.finrank_map_eq, finrank_span_singleton hΓ0]
    have hQ : Module.finrank ℂ (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) ≤
        D ^ 12 * s ^ 6 :=
      ((finrank_adjacentIntervalMerge_le hpj hjr S1 S2).trans (Nat.mul_le_mul hd1 hd2)).trans
        hcountsq
    dsimp only [] at hbad
    rw [hdimG] at hbad
    refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
      ((hfailure _ hQ).trans htail)))
    intro u hfail himage
    apply hfail
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q J.val.1 J.val.2 s
          (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) u).map
            (wordFamily (F J) power i).toLinearMap)
        ((ℂ ∙ Γ).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]
      exact Submodule.IsCloseTo.of_le himage (by norm_num)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep
    dsimp only
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG hUMPS
      _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show J.val.2 - J.val.1 - 1 ≤ L by have := J.property.2.1; omega) hDref).2])
  refine ⟨⟨hell1, hD2, hcount1, hcountPrinted, hleaf, hxi, hxi1⟩, hGoodMeas, hGoodCompl,
    fun U ↦ finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth (by omega)
      N F hN hxi.le hxi1 hleaf le_rfl U 0 L (Nat.zero_le L) le_rfl,
    fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp hU.1⟩

/-- **Valid-oracle high-probability specification of `ffAlgorithmProgram` (ALVV Theorem
`t:unique`).** Supplies one universal `K > 0` such that for every `K' ≥ K`, `L, q ≥ 2`,
frustration-free nearest-neighbour interaction `0 ≤ hᵢ ≤ 1` with unique ground state `Γ ≠ 0` and
spectral gap `γ > 0`, `0 < β < 1`, `0 < δ < 1`, and **every valid oracle `o`**:
- unconditional MPS/MPO bond certification `ForallQueries o IsBondBounded`;
- unconditional declared-cost bound `countQueries ≤ cost ≤ ldAlgorithmCostBound`; and
- a Borel event `Good` of failure at most `(L - 1) β` on which `z := FreeM.eval o (prog U) 0` is
  a unit open-MPS of bond `≤ Bout`, mutually `δ / 2`-close to `ℂ ∙ Γ`, with energy `≤ δ`.

ALVV, arXiv:1602.08828v2, Theorem `t:aisff` and Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ffAlgorithmProgram_valid_oracle_spec :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (_hL : 2 ≤ L) (hq : 2 ≤ q)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (γ : ℝ), 0 < γ →
        ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), Γ ≠ 0 →
        Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
          Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
        ∀ (beta δ : ℝ), 0 < beta → beta < 1 → 0 < δ → δ < 1 →
        let ell := ffHalfScaleEll q γ
        let width := 4 * ell
        let D := ffHalfScaleCount q γ
        let Bop := ffHalfScaleMPOBond q γ
        let Dref := dgReferenceBond K' L q 1 γ (1 / 10000)
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
        let power := Nat.clog D s
        let count := D ^ power * s
        let delta' := dgStep3TargetCloseness δ γ L
        let A := affineFilterScale L γ
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let xiR := dgAffineRefinementTrimRadius K' L q 1 γ δ
        let Bout := dgAffineRefinementOutputBond K' L q count 1 γ δ
        ∃ (hwidth : 1 ≤ width),
          (1 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ Dref ∧ 1 ≤ count ∧ count ≤ D * s ^ 2 ∧
            1 ≤ τ ∧ 0 < xi ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            let progTree := fun U : IntervalSamplingChoices L q ↦
              ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi
                U 0 L (Nat.zero_le L) le_rfl
            let prog := fun U : IntervalSamplingChoices L q ↦
              ffAlgorithmProgram hq Φ h0 γ width hwidth D Bop power s count xi A τ Bout xiR U
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
            (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
              ldAlgorithmCostBound L q width D Bop power s count τ xi Bout) ∧
            ∃ Good : Set (IntervalSamplingChoices L q),
              MeasurableSet Good ∧
              intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
              ∀ U ∈ Good,
                Submodule.IsCloseTo (3 / 200 : ℝ)
                  (nativeFullIntervalSpace L q (FreeM.eval o (progTree U))) (ℂ ∙ Γ) ∧
                let z := FreeM.eval o (prog U) 0
                ‖z‖ = 1 ∧
                IsOpenMPS L q Bout (fun x ↦ z x) ∧
                Submodule.IsCloseTo (δ / 2) (ℂ ∙ Γ) (ℂ ∙ z) ∧
                Submodule.IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ) ∧
                (inner ℂ z (Matrix.toEuclideanLin Φ.hamiltonian z)).re ≤ δ := by
  classical
  obtain ⟨K1, hK1, href⟩ := exists_dg_isOpenMPS_reference_subspace_of_gap
  obtain ⟨K2, hK2, hrefine⟩ := exists_dg_affine_filter_trim_ritz_output
  refine ⟨max K1 K2, lt_of_lt_of_le hK1 (le_max_left _ _), ?_⟩
  intro K' hKK' L q hL hq Φ h0 h1 γ hγ Γ hΓ0 hΓ huniq hgap beta δ hbeta hbeta1 hδ hδ1
    ell width D Bop Dref xi s power count delta' A τ xiR Bout
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  obtain ⟨hmin0, hGeq, hdim1⟩ := minEigenvalue_eq_zero_of_ff hq Φ h0 hγ Γ hΓ0 hΓ huniq hgap
  have hgap' : ∀ z ∈ spectrum ℝ Φ.hamiltonian,
      z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z := by
    simpa only [hmin0, zero_add] using hgap
  have hK1' : K1 ≤ K' := (le_max_left _ _).trans hKK'
  have hK2' : K2 ≤ K' := (le_max_right _ _).trans hKK'
  obtain ⟨hDref_raw, Uref, _, hUG_raw, hGU_raw, hUMPS_raw⟩ :=
    href K' hK1' L q (by omega) Φ h0 h1 γ hγ hgap' (1 / 10000) (by norm_num) (by norm_num)
  have hDref : 1 ≤ Dref := by simpa only [Dref, hdim1] using hDref_raw
  have hUG : Submodule.IsCloseTo (1 / 10000 : ℝ) Uref (ℂ ∙ Γ) := by rwa [hGeq] at hUG_raw
  have hGU : Submodule.IsCloseTo (1 / 10000 : ℝ) (ℂ ∙ Γ) Uref := by rwa [hGeq] at hGU_raw
  have hUMPS : ∀ v ∈ Uref, IsOpenMPS L q Dref (fun x ↦ v x) := by
    simpa only [Dref, hdim1] using hUMPS_raw
  obtain ⟨hwidth, ⟨hell1, hD2, hcount1, hcountPrinted, hleaf, hxi, _⟩, _, _, _, _⟩ :=
    valid_oracle_ff_tree_good hq hγ hbeta hbeta1 Φ h0 h1 Γ hΓ0 hΓ huniq hgap hDref
      ⟨Uref, hGU, hUG, hUMPS⟩ (ALVVQuery.isValidOracle_honestOracle L q)
  obtain ⟨⟨_, _, hτ1, _, _, hxiR0_raw, hBout1_raw⟩, hstep3⟩ :=
    hrefine K' hK2' L q (by omega) Φ h0 h1 γ hγ hgap' count hcount1 δ hδ hδ1
  have hxiR0 : 0 < xiR := by simpa only [xiR, hdim1] using hxiR0_raw
  have hBout1 : 1 ≤ Bout := by simpa only [Bout, hdim1] using hBout1_raw
  have hff : ∃ Γ' : EuclideanSpace ℂ (Fin L → Fin q), Γ' ≠ 0 ∧
      Matrix.mulVec Φ.hamiltonian Γ'.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ') ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) := ⟨Γ, hΓ0, hΓ, huniq, hgap⟩
  refine ⟨hwidth, ⟨hell1, hD2, hDref, hcount1, hcountPrinted, hτ1, hxi, hxiR0, hBout1⟩, ?_⟩
  intro o ho progTree prog
  obtain ⟨_, _, hGoodMeas, hGoodCompl, hS0dim, hS0close⟩ :=
    valid_oracle_ff_tree_good hq hγ hbeta hbeta1 Φ h0 h1 Γ hΓ0 hΓ huniq hgap hDref
      ⟨Uref, hGU, hUG, hUMPS⟩ ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact forallQueries_isBondBounded_ffAlgorithmProgram_of_valid ho hq Φ h0 h1 hγ hff rfl hwidth
      le_rfl le_rfl hleaf le_rfl hxi A hτ1 hxiR0 rfl U
  · intro U
    exact ALVVQuery.countQueries_le_cost o ALVVQuery.queryCost (fun op ↦ op.one_le_queryCost)
      (prog U)
  · intro U
    exact cost_ffAlgorithmProgram_le o hq Φ h0 γ width hwidth D Bop power s count xi A τ Bout xiR U
  · refine ⟨_, hGoodMeas, hGoodCompl, fun U hU ↦ ?_⟩
    set N := oracleFFFamilyN width o hq Φ h0 γ D Bop
    set F := oracleFFFamilyCLM width o hq Φ h0 γ D Bop
    set S₀ := balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L
    have hS0close' : Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S₀)
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw)) := by
      rw [hGeq]; exact hS0close U hU
    obtain ⟨_, _, _, hdim_le_raw, hritz⟩ := hstep3 S₀ hS0close' (hS0dim U)
    have hxiR_eq : dgAffineRefinementTrimRadius K' L q
        (Module.finrank ℂ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw))) γ δ = xiR := by rw [hdim1]
    have hBout_eq : dgAffineRefinementOutputBond K' L q count
        (Module.finrank ℂ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw))) γ δ = Bout := by rw [hdim1]
    have hdim_le : 1 ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      have h1 : Module.finrank ℂ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)) ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
            (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A)
              (dgAffineRefinementTrimRadius K' L q
                (Module.finrank ℂ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
                  (minEigenvalue hRaw))) γ δ) S₀ τ)) := (by with_reducible exact hdim_le_raw)
      rwa [hdim1] at h1
    have heval_tree : FreeM.eval o (ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi
        U 0 L (Nat.zero_le L) le_rfl) = S₀ :=
      eval_ffMergeTreeProgram_of_valid ho hq Φ h0 γ width hwidth D Bop power s count xi U 0 L
        (Nat.zero_le L) le_rfl
    have heval_loop : FreeM.eval o (ldFilterTrimLoopProgram (affineFilterMatrix Φ A) count
        (max (ldTreeNodeBond q width count xi) Bout) xiR S₀ τ) =
        fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ :=
      eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) count _ xiR S₀ τ
    have heval_alg : FreeM.eval o (prog U) =
        o (ALVVQuery.ritzExtract count Bout 1 Φ.hamiltonian hRaw
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      dsimp only [prog, ffAlgorithmProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, heval_tree, heval_loop]
    obtain ⟨horth, hmem⟩ := ho.ritzExtract count Bout 1 Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim_le
    set ψ := o (ALVVQuery.ritzExtract count Bout 1 Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ))
    let G0 := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw)
    let ψ' : Fin (Module.finrank ℂ G0) → EuclideanSpace ℂ (Fin L → Fin q) :=
      fun i ↦ ψ (Fin.cast hdim1 (by with_reducible exact i))
    have horth' : Orthonormal ℂ ψ' := by
      refine ⟨fun i ↦ horth.1 _, fun i j hij ↦ horth.2 fun heq ↦ hij (Fin.ext ?_)⟩
      simpa only [Fin.val_cast] using congrArg Fin.val heq
    have hmem' : ∀ i, ψ' i ∈ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A)
          (dgAffineRefinementTrimRadius K' L q (Module.finrank ℂ G0) γ δ) S₀ τ)).ritzSubspace
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) (Module.finrank ℂ G0) := by
      intro i
      have hmi := hmem (Fin.cast hdim1 (by with_reducible exact i))
      have hxi_eq' : dgAffineRefinementTrimRadius K' L q (Module.finrank ℂ G0) γ δ = xiR := hxiR_eq
      with_reducible change ψ (Fin.cast hdim1 i) ∈ _
      rw [hxi_eq']
      have hsub_eq : (nativeFullIntervalSpace L q
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) (Module.finrank ℂ G0) =
          (nativeFullIntervalSpace L q
            (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) 1 := by
        with_reducible exact congrArg _ hdim1
      rw [hsub_eq]
      exact hmi
    obtain ⟨hMPS', hcl1', hcl2', henergy'⟩ := hritz (by with_reducible exact ψ')
      (by with_reducible exact horth') (by with_reducible exact hmem')
    have hrange : Set.range ψ' = {ψ 0} := by
      ext y; constructor
      · rintro ⟨i, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg ψ (Subsingleton.elim _ _))
      · rintro rfl
        exact ⟨(by with_reducible exact Fin.cast hdim1.symm 0),
          congrArg ψ (Subsingleton.elim _ _)⟩
    have hspan_eq : Submodule.span ℂ (Set.range ψ') = ℂ ∙ (ψ 0) := by rw [hrange]
    have h0_eq : ψ' (by with_reducible exact Fin.cast hdim1.symm 0) = ψ 0 :=
      congrArg ψ (Subsingleton.elim _ _)
    have hGeq' : G0 = ℂ ∙ Γ := hGeq
    have hcl1'' : Submodule.IsCloseTo (δ / 2) G0 (Submodule.span ℂ (Set.range ψ')) := by
      with_reducible exact hcl1'
    have hcl2'' : Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ')) G0 := by
      with_reducible exact hcl2'
    rw [heval_alg]
    refine ⟨?_, horth.1 0, ?_, ?_, ?_, ?_⟩
    · simpa only [progTree, heval_tree] using hS0close U hU
    · have h1 := hMPS' (Fin.cast hdim1.symm 0)
      simpa only [h0_eq, hBout_eq] using h1
    · rw [hspan_eq, hGeq'] at hcl1''; exact hcl1''
    · rw [hspan_eq, hGeq'] at hcl2''; exact hcl2''
    · have h1 := henergy' (Fin.cast hdim1.symm 0)
      simpa only [h0_eq, hmin0, zero_add] using h1

/-- Honest-oracle specialization of `exists_ffAlgorithmProgram_valid_oracle_spec`. -/
theorem exists_ffAlgorithmProgram_honest_oracle_spec :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (_hL : 2 ≤ L) (hq : 2 ≤ q)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (γ : ℝ), 0 < γ →
        ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), Γ ≠ 0 →
        Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
          Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
        ∀ (beta δ : ℝ), 0 < beta → beta < 1 → 0 < δ → δ < 1 →
        let ell := ffHalfScaleEll q γ
        let width := 4 * ell
        let D := ffHalfScaleCount q γ
        let Bop := ffHalfScaleMPOBond q γ
        let Dref := dgReferenceBond K' L q 1 γ (1 / 10000)
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
        let power := Nat.clog D s
        let count := D ^ power * s
        let delta' := dgStep3TargetCloseness δ γ L
        let A := affineFilterScale L γ
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let xiR := dgAffineRefinementTrimRadius K' L q 1 γ δ
        let Bout := dgAffineRefinementOutputBond K' L q count 1 γ δ
        ∃ (hwidth : 1 ≤ width),
          let o : {ι : Type} → ALVVQuery L q ι → ι := ALVVQuery.honestOracle (L := L) (q := q)
          let progTree := fun U : IntervalSamplingChoices L q ↦
            ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi
              U 0 L (Nat.zero_le L) le_rfl
          let prog := fun U : IntervalSamplingChoices L q ↦
            ffAlgorithmProgram hq Φ h0 γ width hwidth D Bop power s count xi A τ Bout xiR U
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
            ldAlgorithmCostBound L q width D Bop power s count τ xi Bout) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
            ∀ U ∈ Good,
              Submodule.IsCloseTo (3 / 200 : ℝ)
                (nativeFullIntervalSpace L q (FreeM.eval o (progTree U))) (ℂ ∙ Γ) ∧
              let z := FreeM.eval o (prog U) 0
              ‖z‖ = 1 ∧
              IsOpenMPS L q Bout (fun x ↦ z x) ∧
              Submodule.IsCloseTo (δ / 2) (ℂ ∙ Γ) (ℂ ∙ z) ∧
              Submodule.IsCloseTo (δ / 2) (ℂ ∙ z) (ℂ ∙ Γ) ∧
              (inner ℂ z (Matrix.toEuclideanLin Φ.hamiltonian z)).re ≤ δ := by
  obtain ⟨K, hK, hspec⟩ := exists_ffAlgorithmProgram_valid_oracle_spec
  refine ⟨K, hK, fun K' hKK' L q hL hq Φ h0 h1 γ hγ Γ hΓ0 hΓ huniq hgap beta δ hbeta hbeta1 hδ
    hδ1 ↦ ?_⟩
  obtain ⟨hwidth, _, hall⟩ :=
    hspec K' hKK' L q hL hq Φ h0 h1 γ hγ Γ hΓ0 hΓ huniq hgap beta δ hbeta hbeta1 hδ hδ1
  exact ⟨hwidth, hall _ (ALVVQuery.isValidOracle_honestOracle L q)⟩

end FFValidOracleSpec

end TNLean.MPS.AreaLaw.ALVV
