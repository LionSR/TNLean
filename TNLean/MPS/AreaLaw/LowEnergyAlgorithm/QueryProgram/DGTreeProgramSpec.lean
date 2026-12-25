/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyTreeSpec
import QICLean.Analysis.Parameter.ViableRefinementParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Specification of `dgAlgorithmProgram`

This module combines the unconditional bond and declared-cost guarantees of `DGTreeProgram` with
the iterated factor-`D` sample-improve-trim macro-round failure bound (`FactorDMacroStep`), the
union bound for merge trees with energy estimates (`EnergyTreeSpec`), and the gapped Step 3
affine filter-and-trim Ritz refinement (`DGAffineFilterRefinement`) to establish:

- `valid_oracle_dg_tree_good`: for every valid oracle `o`, the space computed for the whole chain
  is `3 / 200`-close to `G` outside a Borel event of probability at most `(L - 1) β`, and its
  dimension is always at most `D s`.
- `exists_dgAlgorithmProgram_valid_oracle_spec`: for **every** valid oracle `o`, simultaneous
  unconditional MPS/MPO bond certification, unconditional declared-cost bound
  `countQueries ≤ cost ≤ dgAlgorithmCostBound`, and high-probability (`≥ 1 - (L - 1) β`)
  orthonormal open-MPS Ritz output mutually `δ / 2`-close to `G` with energy `≤ E₀ + δ`.

**Local fix (iterated factor-`D` macro-round tree):** uses `R = c + 1` sequential `power = 1`
sample-improve-trim macro-rounds per internal merge node (see
`docs/paper-gaps/alvv16_approximation_parameters.tex`) rather than sample-once interleaved
trimming, keeping soft-`Generate` MPO bonds at first power. The tree and the program start at
single sites, as in Figure `fig:algo1`.

**Scope restriction (cost model):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

open ManyBody (interval)
open Cslib Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ValidOracleDGTreeAndSpec

private lemma spectralSpanLE_eq_ground_of_gap {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {γ eta : ℝ} (h0eta : 0 ≤ eta) (hetaγ : eta < γ)
    [Nonempty (Fin L → Fin q)]
    (hgap :
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) :
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta) =
      Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw) := by
  intro hRaw
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rcases hgap _ (hRaw.eigenvalues_mem_spectrum_real j) with heq | hge
    · exact Submodule.subset_span ⟨j, heq.le, rfl⟩
    · exact absurd (show hRaw.eigenvalues j ≤ minEigenvalue hRaw + eta from hj)
        (not_le.mpr (by linarith only [hge, hetaγ]))
  · exact Submodule.spectralSpanLE_mono_cutoff _ _ (by linarith only [h0eta])

/-- Two merged children of dimension at most `D s` fit the input dimension of the first
factor-`D` macro-round once `s ≤ D ^ c`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`,
lines 1777–1818. -/
private lemma mul_self_le_dgMacroInputDim {D c s : ℕ} (hs : s ≤ D ^ c) :
    (D * s) * (D * s) ≤ dgMacroInputDim D c s 0 := by
  have htarget : (D * s) * (D * s) ≤ D ^ 2 * (D ^ c * s) := by
    calc (D * s) * (D * s) = D ^ 2 * (s * s) := by ring
      _ ≤ D ^ 2 * (D ^ c * s) := Nat.mul_le_mul_left (D ^ 2) (Nat.mul_le_mul_right s hs)
  simpa only [dgMacroInputDim, dgMacroSampleSize, Nat.sub_zero] using htarget

/-- **Valid-oracle iterated factor-`D` tree failure bound (`≤ (L - 1) β`).**
For any gapped nearest-neighbour chain `0 ≤ hᵢ ≤ 1` with spectral gap `γ > 0`, valid oracle `o`,
`1/10000`-close DG reference subspace of bond `Dref`, and `β ∈ (0, 1)` with
`log(1/β) ≤ 2(L + 2)`, setting `w = min 1 (γ / 4)`, `etaLD = 3 w < γ`, `β' = β / (L + r + 10)`
for any `r ≥ dim G`, and `R = c + 1` sequential `power = 1` macro-rounds, the tree begun at single sites gives Borel
measurability, joint failure probability at most `(L - 1) β`, unconditional root dimension
`≤ D s`, and root `3 / 200`-closeness to `G` on `Good`. The program finds the energy estimates
that `Generate` needs by itself. Supporting ALVV, arXiv:1602.08828v2,
Theorem `t:alg1`, lines 1777–1818. -/
theorem valid_oracle_dg_tree_good {L q : ℕ} {γ beta : ℝ}
    (hq : 2 ≤ q) (hγ : 0 < γ) (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hlogb : Real.log (1 / beta) ≤ 2 * ((L : ℝ) + 2))
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hgap :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z)
    {Dref : ℕ} (hDref : 1 ≤ Dref)
    (hUref :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw)
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo (1 / 10000 : ℝ) G U ∧
        Submodule.IsCloseTo (1 / 10000 : ℝ) U G ∧
        ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z))
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw)
    ∀ rG : ℕ, Module.finrank ℂ G ≤ rG →
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let ell := softLDTreeEll q w etaLD
    let D := softLDGenerateCount q w etaLD
    let Bop := softLDGenerateMPOBond L q w etaLD
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let beta' := beta / ((L : ℝ) + (rG : ℝ) + 10)
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
    let c := Nat.clog D s
    let T := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
      energyIntervalTree le_rfl (dgTreeSpace o hq Φ h0 w etaLD D Bop c s xi)
        (oracleTreeEnergy o hq Φ h0 w etaLD D Bop (D * s) (dgTreeNodeBond q 1 D s xi)) U 0 L
    (100 ≤ ell ∧ 20 ^ 20 ≤ D ∧ 2 ≤ s ∧ 1 ≤ D * s ∧ q ≤ D ∧
      c + 1 ≤ L + rG + 10 ∧ 0 < xi ∧ xi ≤ 1) ∧
    (∀ U, Module.finrank ℂ (T U).1 ≤ D * s) ∧
    ∃ Good : Set (MultiRoundIntervalSamplingChoices L q (c + 1)), MeasurableSet Good ∧
      multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
        ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (T U).1) G := by
  classical
  intro config hRaw G rG hrG_le w etaLD ell D Bop xi beta' s c T
  let : Nonempty (Fin L → Fin q) := config
  have : NeZero q := ⟨by omega⟩
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  have hetaγ : etaLD < γ := by
    have hwγ : w ≤ γ / 4 := min_le_right 1 (γ / 4)
    dsimp only [etaLD]; linarith only [hwγ, hγ]
  have hG_eta : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + etaLD) = G :=
    spectralSpanLE_eq_ground_of_gap Φ h0 heta0 hetaγ hgap
  have hG_zero : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + (etaLD - 3 * w)) = G := by
    rw [show etaLD - 3 * w = 0 by dsimp only [etaLD]; ring, add_zero]
  obtain ⟨hell100, hDc2, hD2, _, _, _, _, _⟩ :=
    softLDTree_parameter_summary (L := L) hq hw heta0
  change 2 ≤ D at hD2
  have hD20 : 20 ^ 20 ≤ D := softLDTree_count_ge_pow_twenty hq hw heta0
  have hrG : 1 ≤ rG := by
    obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
    exact (Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
      (hi0 ▸ hRaw.eigenvalues_mem_spectrum_real i0) le_rfl)).trans hrG_le
  obtain ⟨hbeta'0, hbeta'1, hc_le, _, hmul_beta⟩ :=
    clog_add_one_mul_sub_beta_le hD20 hrG hbeta hbeta1 hlogb
  have hs2 : 2 ≤ s := two_le_uniform_sample_size (by omega) hrG hbeta'0 hbeta'1.le
  have hDs1 : 1 ≤ D * s := Nat.mul_pos (by omega) (by omega)
  have hleaf : q ≤ D := by
    have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hq1 : q ≤ (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
      (Nat.le_self_pow (by omega : 8 * ell ≠ 0) q).trans
        (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega) hk1)
    exact hq1.trans (by dsimp only [D, softLDGenerateCount]; nlinarith only [hDc2])
  have hleaf1 : q ^ 1 ≤ D := (pow_one q).trans_le hleaf
  have hxi : 0 < xi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := treeTrimRadius_le_one hDref
  have hs_le_Dc : s ≤ D ^ c := Nat.le_pow_clog (by omega : 1 < D) s
  have hdim (U : MultiRoundIntervalSamplingChoices L q (c + 1)) (p r : ℕ) (hpr : p ≤ r)
      (hrL : r ≤ L) : Module.finrank ℂ
        (energyIntervalTree le_rfl (dgTreeSpace o hq Φ h0 w etaLD D Bop c s xi)
          (oracleTreeEnergy o hq Φ h0 w etaLD D Bop (D * s) (dgTreeNodeBond q 1 D s xi))
          U p r).1 ≤ D * s := by
    rw [← eval_dgMergeTreeProgram_of_valid ho hq Φ h0 w etaLD 1 le_rfl D Bop c s xi U p r hpr hrL]
    exact (forallQueries_isBondBounded_dgMergeTreeProgram_of_valid ho hq Φ h0 h1 hw heta0 le_rfl
      le_rfl le_rfl (hleaf1.trans (Nat.le_mul_of_pos_right D (by omega))) hs_le_Dc hxi
      U p r hpr hrL).2.1
  refine ⟨⟨hell100, hD20, hs2, hDs1, hleaf, hc_le, hxi, hxi1⟩,
    fun U ↦ hdim U 0 L (Nat.zero_le L) le_rfl, ?_⟩
  obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref
  refine Exists.imp (fun Good h ↦ ⟨h.1, h.2.1, fun U hU ↦
    (isViable_fullInterval_iff_isCloseTo _ _).mp (h.2.2 U hU)⟩)
    (energyTree_joint_failure_le ho hq h1 hw le_rfl le_rfl (fun I ↦ Measure.pi fun _ : Fin (c + 1) ↦
      Matrix.rankUnitaryHaar (Fintype.card (interval L I.1.val I.2.val → Fin q)))
    (dgTreeSpace o hq Φ h0 w etaLD D Bop c s xi)
    (fun J e W hW ↦ measurable_projectionMatrix_dgFactorDMacroLoop _ (dgMacroSampleSize D c s) xi W
      hW (c + 1) le_rfl)
    (fun _ _ ↦ G) (fun J ↦ ⟨etaLD, le_rfl, le_rfl, fun _ _ _ ↦ hG_eta.le⟩) hdim
    (ENNReal.ofReal beta) ?_)
  intro J e hF S₁ S₂ hS1 hS2 hleft_dim hright_dim
  let a := J.val.1
  let b := J.val.2
  have hab : a ≤ b := J.property.1
  have hbL : b ≤ L := J.property.2.1
  let k := a + (b - a) / 2
  have hak : a ≤ k := by omega
  have hkb : k ≤ b := by omega
  let W₀ := adjacentIntervalMerge L q a k b hak hkb S₁ S₂
  have hW₀_viab : Submodule.IsViable (3 / 100 : ℝ) W₀
      (G.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap) := by
    with_reducible_and_instances
      have hmerge := isViable_adjacentIntervalMerge hak hkb G S₁ S₂ hS1 hS2
    rwa [show (3 / 200 : ℝ) + 3 / 200 = 3 / 100 by norm_num] at hmerge
  have hW₀_dim : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0 :=
    ((finrank_adjacentIntervalMerge_le hak hkb S₁ S₂).trans
      (Nat.mul_le_mul hleft_dim hright_dim)).trans (mul_self_le_dgMacroInputDim hs_le_Dc)
  have hN : (oracleGenerate o hq Φ h0 w etaLD D Bop J e).1.1 ≤ D :=
    (ho.generateMPOFamily a b (by omega) hbL hq Φ h0 w etaLD e D Bop _ hw heta0 h1 le_rfl le_rfl
      le_rfl).1
  obtain ⟨Thi, Tlo, Delta, hDelta, _, hupper, hlower, htrade, himprove⟩ :=
    hF etaLD heta0 le_rfl
  have hupper' : Submodule.IsCloseTo (1 / 10000 : ℝ) G Thi := by
    rw [← hG_eta]; exact hupper
  have hlower' : Submodule.IsCloseTo (1 / 10000 : ℝ) Tlo G := by
    rw [← hG_zero]; exact hlower
  have hThiDim : Module.finrank ℂ Thi ≤ rG := (hupper'.finrank_le (by norm_num)).trans hrG_le
  have hF_imp : ∀ (Ssub : Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q))) (delta : ℝ),
      Submodule.IsViable delta Ssub
        (Thi.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap) →
      delta < 1 →
      Submodule.IsViable (Delta / (1 - delta) ^ 2)
        (⨆ i, Ssub.map
          (wordFamily (oracleFamilyCLM o hq Φ h0 w etaLD D Bop J e) 1 i).toLinearMap)
        (Tlo.map (Entropy.regionTensorCoordinates q
          (interval L a b)).toLinearEquiv.toLinearMap) := by
    intro Ssub delta hS hdelta
    rw [iSup_map_wordFamily]
    have h1imp := himprove 1 Ssub delta hS hdelta
    rw [pow_one] at h1imp
    exact h1imp
  have hloop := pi_rankUnitaryHaar_dgFactorDMacroLoop_failure_le
    (oracleFamilyCLM o hq Φ h0 w etaLD D Bop J e)
    (dgMacroSampleSize D c s) xi G W₀ hW₀_viab (ENNReal.ofReal beta')
    (fun j hj W ⟨v, hv⟩ hWG ↦ by
      have hWdim : Module.finrank ℂ W ≤ D ^ 2 * dgMacroSampleSize D c s j := by
        rw [hv]
        exact (finrank_dgFactorDMacroLoop_le _ hN xi W₀ hW₀_dim v).1 j (by omega)
      have hsj : s ≤ dgMacroSampleSize D c s j := by
        dsimp only [dgMacroSampleSize]
        exact Nat.le_mul_of_pos_left s (pow_pos (by omega) _)
      exact rankUnitaryHaar_factorD_macroStep_failure_le (show b - a - 1 ≤ L by omega)
        hD2 hrG hDref hbeta'0 hbeta'1.le hsj G Thi Tlo Uref hThiDim hupper' hlower' hGU hUG hUMPS
        hDelta htrade.le _ hF_imp W hWG hWdim)
    (c + 1) le_rfl
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hloop
  exact hloop.trans hmul_beta

/-- **Valid-oracle high-probability specification of `dgAlgorithmProgram` (ALVV Theorem `t:alg1`).**
The merge tree starts at single sites. One universal constant `K > 0` supplies, for every
`K' ≥ K`, `L, q ≥ 2`, spectral gap `γ > 0`,
`0 < β < 1` with `log(1/β) ≤ 2(L + 2)`, `0 < δ < 1`, every upper bound `rG` of `k = dim G`, and
**every valid oracle `o`**:
- unconditional MPS/MPO bond certification `ForallQueries o IsBondBounded` and declared cost bound
  on `cost`, which is at least `countQueries`, for every multi-round Haar sample `U`; and
- a Borel event `Good` of failure at most `(L - 1) β` on which `FreeM.eval o (prog U)` returns
  `k` orthonormal open-MPS Ritz vectors of bond `≤ Bout`, mutually `δ / 2`-close to `G`, with
  energy at most `E₀ + δ`.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem exists_dgAlgorithmProgram_valid_oracle_spec :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (hL : 2 ≤ L) (hq : 2 ≤ q)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (γ : ℝ), 0 < γ →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        ∀ (beta δ : ℝ), 0 < beta → beta < 1 → Real.log (1 / beta) ≤ 2 * ((L : ℝ) + 2) →
        0 < δ → δ < 1 →
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        ∀ rG k : ℕ, Module.finrank ℂ G ≤ rG → Module.finrank ℂ G = k →
        let w := min (1 : ℝ) (γ / 4)
        let etaLD := 3 * w
        let ell := softLDTreeEll q w etaLD
        let D := softLDGenerateCount q w etaLD
        let Bop := softLDGenerateMPOBond L q w etaLD
        let Dref := dgReferenceBond K' L q rG γ (1 / 10000)
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let beta' := beta / ((L : ℝ) + (rG : ℝ) + 10)
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
        let c := Nat.clog D s
        let delta' := dgStep3TargetCloseness δ γ L
        let A := affineFilterScale L γ
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let xiR := dgAffineRefinementTrimRadius K' L q rG γ δ
        let Bout := dgAffineRefinementOutputBond K' L q (D * s) rG γ δ
        (100 ≤ ell ∧ 20 ^ 20 ≤ D ∧ 1 ≤ Dref ∧ 2 ≤ s ∧ 1 ≤ D * s ∧ c + 1 ≤ L + rG + 10 ∧
          1 ≤ τ ∧ 0 < xi ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          let prog := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
            dgAlgorithmProgram hq Φ h0 w etaLD 1 le_rfl D Bop c s xi A τ Bout k xiR U
          (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
            max 1 L * energyEstimateCost L q D Bop (D * s) (dgTreeNodeBond q 1 D s xi) +
              dgAlgorithmCostBound L q 1 D Bop c s τ xi Bout) ∧
          ∃ Good : Set (MultiRoundIntervalSamplingChoices L q (c + 1)),
            MeasurableSet Good ∧
            multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
              ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
              Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + δ := by
  classical
  obtain ⟨K1, hK1, href⟩ := exists_dg_isOpenMPS_reference_subspace_of_gap
  obtain ⟨K2, hK2, hrefine⟩ := exists_dg_affine_filter_trim_ritz_output
  refine ⟨max K1 K2, lt_of_lt_of_le hK1 (le_max_left _ _), ?_⟩
  rintro K' hKK' L q hL hq Φ h0 h1 γ hγ config hRaw hgap beta δ hbeta hbeta1 hlogb hδ hδ1
    G rG _ hrG_le rfl w etaLD ell D Bop Dref xi beta' s c delta' A τ xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hK1' : K1 ≤ K' := (le_max_left _ _).trans hKK'
  have hK2' : K2 ≤ K' := (le_max_right _ _).trans hKK'
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  with_reducible_and_instances
    obtain ⟨hDref, Uref, _, hUG, hGU, hUMPS⟩ :=
      href K' hK1' L q (by omega) Φ h0 h1 γ hγ hgap (1 / 10000) (by norm_num) (by norm_num)
  let k := Module.finrank ℂ G
  replace hDref : 1 ≤ dgReferenceBond K' L q k γ (1 / 10000) := by convert hDref using 0
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ absurd hDref (by simp [dgReferenceBond, h])
  have hDle : dgReferenceBond K' L q k γ (1 / 10000) ≤ Dref :=
    dgReferenceBond_mono_dim (hK1.trans_le hK1') (by omega) hk hrG_le hγ (by norm_num) (by norm_num)
  replace hUMPS : ∀ y ∈ Uref, IsOpenMPS L q Dref (fun z ↦ y z) := fun y hy ↦
    IsOpenMPS.mono (by convert hUMPS y hy using 0) hDle
  replace hDref : 1 ≤ Dref := hDref.trans hDle
  with_reducible_and_instances
    obtain ⟨⟨hell100, hD20, hs2, hDs1, hleaf, hc_le, hxi, _⟩, _⟩ :=
      valid_oracle_dg_tree_good hq hγ hbeta hbeta1 hlogb Φ h0 h1 hgap hDref ⟨Uref, hGU, hUG, hUMPS⟩
        (ALVVQuery.isValidOracle_honestOracle L q) rG hrG_le
  replace hs2 : 2 ≤ s := by convert hs2 using 0
  replace hDs1 : 1 ≤ D * s := by convert hDs1 using 0
  replace hc_le : c + 1 ≤ L + rG + 10 := by convert hc_le using 0
  obtain ⟨⟨_, _, hτ1, _, _, hxiR0, hBout1⟩, hstep3⟩ :=
    hrefine K' hK2' L q (by omega) Φ h0 h1 γ hγ hgap (D * s) hDs1 δ hδ hδ1 rG hrG_le
  replace hxiR0 : 0 < xiR := by convert hxiR0 using 0
  replace hBout1 : 1 ≤ Bout := by convert hBout1 using 0
  have hD2 : 2 ≤ D := (by decide : 2 ≤ 20 ^ 20).trans hD20
  have hD1 : 1 ≤ D := le_trans (by decide) hD2
  have hs_le_Dc : s ≤ D ^ c := Nat.le_pow_clog (by omega : 1 < D) s
  have hleafDs : q ^ 1 ≤ D * s :=
    ((pow_one q).trans_le hleaf).trans
      (Nat.le_mul_of_pos_right D (lt_of_lt_of_le (by decide : 0 < 2) hs2))
  refine ⟨⟨hell100, hD20, hDref, hs2, hDs1, hc_le, hτ1, hxi, hxiR0, hBout1⟩, ?_⟩
  intro o ho prog
  obtain ⟨_, hS0dim, Good, hGoodMeas, hGoodCompl, hS0close⟩ :=
    valid_oracle_dg_tree_good hq hγ hbeta hbeta1 hlogb Φ h0 h1 hgap hDref ⟨Uref, hGU, hUG, hUMPS⟩
      ho rG hrG_le
  let T := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
    energyIntervalTree le_rfl (dgTreeSpace o hq Φ h0 w etaLD D Bop c s xi)
      (oracleTreeEnergy o hq Φ h0 w etaLD D Bop (D * s) (dgTreeNodeBond q 1 D s xi)) U 0 L
  replace hGoodCompl : multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    convert hGoodCompl using 0
  replace hS0dim : ∀ U, Module.finrank ℂ (T U).1 ≤ D * s := by
    convert hS0dim using 0
  replace hS0close : ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ)
      (nativeFullIntervalSpace L q (T U).1) G := by
    convert hS0close using 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact forallQueries_isBondBounded_dgAlgorithmProgram_of_valid ho hq Φ h0 h1 hw heta0 le_rfl
      le_rfl le_rfl hleafDs hs_le_Dc hxi A hτ1 hxiR0 rfl U
  · intro U
    exact countQueries_le_cost o ALVVQuery.queryCost (fun op ↦ op.one_le_queryCost)
      (prog U)
  · intro U
    exact cost_dgAlgorithmProgram_le o hq Φ h0 w etaLD 1 le_rfl D Bop c s hD1 xi A τ Bout k
      xiR U
  · refine ⟨Good, hGoodMeas, hGoodCompl, fun U hU ↦ ?_⟩
    let S₀ := (T U).1
    obtain ⟨_, _, _, hdim_le, hritz⟩ := hstep3 S₀ (hS0close U hU) (hS0dim U)
    replace hdim_le : k ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      convert hdim_le using 0
    replace hritz : ∀ ψ : Fin k → EuclideanSpace ℂ (Fin L → Fin q), Orthonormal ℂ ψ →
        (∀ i, ψ i ∈ (nativeFullIntervalSpace L q
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) k) →
        (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
        Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
        Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
          minEigenvalue hRaw + δ := by
      convert hritz using 0
    have heval_tree : FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD 1 le_rfl D Bop c s xi U
        0 L (Nat.zero_le L) le_rfl) = T U :=
      eval_dgMergeTreeProgram_of_valid ho hq Φ h0 w etaLD 1 le_rfl D Bop c s xi U 0 L
        (Nat.zero_le L) le_rfl
    have heval_loop : FreeM.eval o (ldFilterTrimLoopProgram (affineFilterMatrix Φ A) (D * s)
        (max (dgTreeNodeBond q 1 D s xi) Bout) xiR S₀ τ) =
        fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ :=
      eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) (D * s) _ xiR S₀ τ
    have heval_alg : FreeM.eval o (prog U) =
        o (ALVVQuery.ritzExtract (D * s) Bout k Φ.hamiltonian hRaw
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      dsimp only [prog, dgAlgorithmProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, heval_tree,
        FreeM.eval_pure, heval_loop]
    obtain ⟨horth, hmem⟩ := ho.ritzExtract (D * s) Bout k Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim_le
    rw [heval_alg]
    exact ⟨horth, hritz _ horth hmem⟩

end ValidOracleDGTreeAndSpec

end TNLean.MPS.AreaLaw.ALVV
