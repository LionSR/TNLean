/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability

/-!
# Valid-oracle and honest-oracle specifications of `dgAlgorithmProgram`

This module combines the unconditional bond and declared-cost guarantees of `DGTreeProgram` with
the iterated factor-`D` sample-improve-trim macro-round failure bound (`FactorDMacroStep`), the
independent-interval tree union bound (`IndependentIntervalProbability`), and the gapped Step 3
affine filter-and-trim Ritz refinement (`DGAffineFilterRefinement`) to establish:

- `dgFactorDTreeGood`: the Borel good event on `MultiRoundIntervalSamplingChoices L q (c + 1)`
  where the root and every internal node of `dgFactorDTreeOperation` are `3 / 200`-viable for `G`.
- `valid_oracle_dg_tree_good`: Borel measurability, failure probability at most `(L - 1) β`,
  unconditional root dimension bound `≤ D s`, and root `3 / 200`-closeness on `Good` for every
  valid oracle `o`.
- `exists_dgAlgorithmProgram_valid_oracle_spec`: for **every** valid oracle `o`, simultaneous
  unconditional MPS/MPO bond certification, unconditional declared-cost bound
  `countQueries ≤ cost ≤ dgAlgorithmCostBound`, and high-probability (`≥ 1 - (L - 1) β`)
  orthonormal open-MPS Ritz output mutually `δ / 2`-close to `G` with energy `≤ E₀ + δ`.
- `exists_dgAlgorithmProgram_honest_oracle_spec`: specialization to `ALVVQuery.honestOracle`.

**Local fix (iterated factor-`D` macro-round tree):** uses `R = c + 1` sequential `power = 1`
sample-improve-trim macro-rounds per internal merge node (see
`docs/paper-gaps/alvv16_approximation_parameters.tex`) rather than sample-once interleaved
trimming, keeping soft-`Generate` MPO bonds at first power.

**Scope restriction (cost model):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

open ManyBody (interval)
open Cslib Matrix MeasureTheory
open scoped ENNReal MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ValidOracleDGTreeAndSpec

/-- Borel good event on `MultiRoundIntervalSamplingChoices L q (c + 1)`: the root `[0, L)` and
every internal node in `balancedIntervalMergeList` of `dgFactorDTreeOperation` are
`3 / 200`-viable for `G`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`. -/
noncomputable def dgFactorDTreeGood {L q : ℕ} (width : ℕ) (hwidth : 1 ≤ width)
    (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (D Bop c s : ℕ) (xi : ℝ)
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) :
    Set (MultiRoundIntervalSamplingChoices L q (c + 1)) :=
  let op := dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi
  let P := fun (a b : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q))) ↦
    Submodule.IsViable (3 / 200 : ℝ) S
      (G.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap)
  {U | P 0 L (balancedIntervalSpace (op U) width hwidth 0 L) ∧
    ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
      P J.1 J.2 (balancedIntervalSpace (op U) width hwidth J.1 J.2)}

private lemma finrank_balancedIntervalSpace_dgFactorDTreeOperation_le {L q width : ℕ}
    (hwidth : 1 ≤ width) (o : {ι : Type} → ALVVQuery L q ι → ι) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (w etaLD : ℝ) (D Bop c s : ℕ) (hs : 1 ≤ s) (hleaf : q ^ width ≤ D) (xi : ℝ)
    (hN : ∀ J : LongIntervalIndex L width,
      oracleFamilyN width o hq Φ h0 w etaLD D Bop J ≤ D)
    (U : MultiRoundIntervalSamplingChoices L q (c + 1)) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    Module.finrank ℂ (balancedIntervalSpace
      (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth p r) ≤
      D * s := by
  by_cases hshort : r - p ≤ width
  · have heq : balancedIntervalSpace
        (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth p r = ⊤ := by
      rw [balancedIntervalSpace, dite_eq_left_of_eq_true (eq_true hshort)]
    have hcard : Fintype.card (↥(interval L p r) → Fin q) = q ^ (r - p) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_congr (intervalShiftOrderIso hpr hrL).toEquiv.symm, Fintype.card_fin]
    rw [heq, finrank_top, finrank_euclideanSpace, hcard]
    exact ((Nat.pow_le_pow_right (by omega) hshort).trans hleaf).trans
      (Nat.le_mul_of_pos_right D hs)
  · have hlong : width < r - p := by omega
    let k := p + (r - p) / 2
    have hpk : p ≤ k := by omega
    have hkr : k ≤ r := by omega
    have heq : balancedIntervalSpace
        (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth p r =
        dgFactorDMacroLoop L q p r
          (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop ⟨(p, r), hpr, hrL, hlong⟩)
          (dgMacroSampleSize D c s) xi
          (adjacentIntervalMerge L q p k r hpk hkr
            (balancedIntervalSpace
              (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth p k)
            (balancedIntervalSpace
              (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth k r))
          (U (⟨p, by omega⟩, ⟨r, by omega⟩)) (c + 1) le_rfl := by
      rw [balancedIntervalSpace, dite_eq_right_of_eq_false (eq_false hshort)]
      dsimp only [dgFactorDTreeOperation, independentIntervalOperation]
      rw [dite_eq_left_of_eq_true (eq_true hrL), dite_eq_left_of_eq_true (eq_true hlong)]
      rfl
    rw [heq]
    dsimp only [dgFactorDMacroLoop, dgFactorDMacroStep]
    refine (finrank_canonicalSampledIntervalWordTrim_le _ 1 (dgMacroSampleSize D c s c) xi _
      _).trans ?_
    rw [pow_one, dgMacroSampleSize, Nat.sub_self, pow_zero, one_mul]
    exact Nat.mul_le_mul_right s (hN ⟨(p, r), hpr, hrL, hlong⟩)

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

/-- The trimming radius `1 / (1000 Dref √(L + 1))` of the factor-`D` tree is at most `1`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
private lemma dgTreeTrimRadius_le_one (L : ℕ) {Dref : ℕ} (hDref : 1 ≤ Dref) :
    1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤ 1 := by
  have hDR : (1 : ℝ) ≤ Dref := by exact_mod_cast hDref
  have hsq : (1 : ℝ) ≤ Real.sqrt ((L : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((L : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  have hden : (1 : ℝ) ≤ 1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
    nlinarith only [hDR, hsq]
  exact (div_le_one (by linarith only [hden])).mpr hden

/-- The event that the root `[0, L)` and every internal node of the balanced merge list of an
independent interval tree are `3 / 200`-viable for `G` is Borel. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
private lemma measurableSet_isViable_root_and_mergeList {L q width : ℕ}
    {Ω : Fin (L + 1) × Fin (L + 1) → Type*} [∀ J, MeasurableSpace (Ω J)]
    (parent : ∀ J : LongIntervalIndex L width,
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) →
      Ω (LongIntervalIndex.coordinate J) →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hparent : ∀ (J : LongIntervalIndex L width)
      (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))),
      Measurable (fun U ↦ (Matrix.toEuclideanCLM
        (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection) →
      Measurable (fun x : (∀ I, Ω I) × Ω (LongIntervalIndex.coordinate J) ↦
        (Matrix.toEuclideanCLM (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm
          (parent J (W x.1) x.2).starProjection))
    (hwidth : 1 ≤ width) (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) :
    MeasurableSet {U : ∀ I, Ω I |
      Submodule.IsViable (3 / 200 : ℝ)
        (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth 0 L)
        (G.map (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) ∧
      ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
        Submodule.IsViable (3 / 200 : ℝ)
          (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.1 J.2)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.1 J.2)).toLinearEquiv.toLinearMap)} := by
  have hroot := measurableSet_isViable_independentIntervalTree (Ω := Ω) parent hparent hwidth G
    (3 / 200) 0 L (Nat.zero_le L) le_rfl
  have hlist : MeasurableSet {U | ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
      Submodule.IsViable (3 / 200 : ℝ)
        (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.1 J.2)
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.1 J.2)).toLinearEquiv.toLinearMap)} := by
    have hset : {U : ∀ I, Ω I |
        ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
          Submodule.IsViable (3 / 200 : ℝ)
            (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.1 J.2)
            (G.map (Entropy.regionTensorCoordinates q
              (interval L J.1 J.2)).toLinearEquiv.toLinearMap)} =
        ⋂ J ∈ (balancedIntervalMergeList width hwidth 0 L).toFinset,
          {U | Submodule.IsViable (3 / 200 : ℝ)
            (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.1 J.2)
            (G.map (Entropy.regionTensorCoordinates q
              (interval L J.1 J.2)).toLinearEquiv.toLinearMap)} := by
      ext U; simp only [Prod.forall, Set.mem_ofPred_eq, List.mem_toFinset, Set.mem_iInter]
    rw [hset]
    refine Finset.measurableSet_biInter _ fun J hJ ↦ ?_
    have hb := bounds_of_mem_balancedIntervalMergeList width hwidth 0 L (Nat.zero_le L)
      (List.mem_toFinset.mp hJ)
    exact measurableSet_isViable_independentIntervalTree (Ω := Ω) parent hparent hwidth G
      (3 / 200) J.1 J.2 hb.2.1 hb.2.2.1
  exact hroot.inter hlist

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
`log(1/β) ≤ 2(L + 2)`, setting `w = min 1 (γ / 4)`, `etaLD = 3 w < γ`, `β' = β / (L + r + 10)`,
and `R = c + 1` sequential `power = 1` macro-rounds gives Borel measurability, joint failure
probability at most `(L - 1) β`, unconditional root dimension `≤ D s`, and root `3 / 200`-closeness
to `G` on `Good`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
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
    let rG := Module.finrank ℂ G
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let ell := softLDTreeEll q w etaLD
    let width := 4 * ell
    let D := softLDGenerateCount q w etaLD
    let Bop := softLDGenerateMPOBond L q w etaLD
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let beta' := beta / ((L : ℝ) + (rG : ℝ) + 10)
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
    let c := Nat.clog D s
    ∃ (hwidth : 1 ≤ width),
      let Good := dgFactorDTreeGood width hwidth o hq Φ h0 w etaLD D Bop c s xi G
      (100 ≤ ell ∧ 20 ^ 20 ≤ D ∧ 2 ≤ s ∧ 1 ≤ D * s ∧ q ^ width ≤ D ∧
        c + 1 ≤ L + rG + 10 ∧ 0 < xi ∧ xi ≤ 1) ∧
      MeasurableSet Good ∧
      multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
        ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      (∀ U, Module.finrank ℂ (balancedIntervalSpace
        (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth 0 L) ≤
        D * s) ∧
      ∀ U ∈ Good,
        Submodule.IsCloseTo (3 / 200 : ℝ)
          (nativeFullIntervalSpace L q (balancedIntervalSpace
            (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth 0 L))
          G := by
  classical
  intro config hRaw G rG w etaLD ell width D Bop xi beta' s c
  let : Nonempty (Fin L → Fin q) := config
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
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  have hrG : 1 ≤ rG := by
    obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
    exact Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
      (hi0 ▸ hRaw.eigenvalues_mem_spectrum_real i0) le_rfl)
  obtain ⟨hbeta'0, hbeta'1, hc_le, _, hmul_beta⟩ :=
    clog_add_one_mul_sub_beta_le hD20 hrG hbeta hbeta1 hlogb
  have hs2 : 2 ≤ s := two_le_uniform_sample_size (by omega) hrG hbeta'0 hbeta'1.le
  have hDs1 : 1 ≤ D * s := Nat.mul_pos (by omega) (by omega)
  have hleaf : q ^ width ≤ D := by
    have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hq4 : q ^ width ≤ (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
      (Nat.pow_le_pow_right (by omega) (show width ≤ 8 * ell by dsimp only [width]; omega)).trans
        (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega) hk1)
    exact hq4.trans (by dsimp only [D, softLDGenerateCount]; nlinarith only [hDc2])
  have hxi : 0 < xi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := dgTreeTrimRadius_le_one L hDref
  have hN : ∀ J : LongIntervalIndex L width,
      oracleFamilyN width o hq Φ h0 w etaLD D Bop J ≤ D := fun J ↦
    (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD D Bop
      hw heta0 J.property.2.2 h1 le_rfl le_rfl).1
  have hpre : ∀ J : LongIntervalIndex L width,
      IsSoftLDLongIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0
        (oracleFamilyW width o hq Φ h0 w etaLD D Bop J) := fun J ↦
    (ho.generateMPOFamily J.val.1 J.val.2 J.property.1 J.property.2.1 hq Φ h0 w etaLD D Bop
      hw heta0 J.property.2.2 h1 le_rfl le_rfl).2.2
  let Ω : Fin (L + 1) × Fin (L + 1) → Type := fun I ↦
    Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L I.1.val I.2.val → Fin q))
  let parent : ∀ J : LongIntervalIndex L width,
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) →
      Ω (LongIntervalIndex.coordinate J) →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) := fun J W v ↦
    dgFactorDMacroLoop L q J.val.1 J.val.2
      (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop J)
      (dgMacroSampleSize D c s) xi W v (c + 1) le_rfl
  have hparent : ∀ (J : LongIntervalIndex L width)
      (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))),
      Measurable (fun U ↦ (Matrix.toEuclideanCLM
        (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection) →
      Measurable (fun x : (∀ I, Ω I) × Ω (LongIntervalIndex.coordinate J) ↦
        (Matrix.toEuclideanCLM (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm
          (parent J (W x.1) x.2).starProjection) := fun J W hW ↦
    measurable_projectionMatrix_dgFactorDMacroLoop
      (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop J)
      (dgMacroSampleSize D c s) xi W hW (c + 1) le_rfl
  obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref
  refine ⟨hwidth, ?_⟩
  intro Good
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_isViable_root_and_mergeList parent hparent hwidth G
  have hGoodCompl : multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    let μ : ∀ I, Measure (Ω I) :=
      fun I ↦ Measure.pi fun _ : Fin (c + 1) ↦
        Matrix.rankUnitaryHaar (Fintype.card (interval L I.1.val I.2.val → Fin q))
    have hcompl := pi_independentIntervalTree_joint_failure_le (Ω := Ω) parent hparent hwidth μ G
      (3 / 200) (by norm_num) (ENNReal.ofReal beta) 0 L (Nat.zero_le L) le_rfl
    rw [Nat.sub_zero] at hcompl
    apply hcompl
    intro a b hab hbL hlong U
    dsimp only
    intro hS1 hS2
    let k := a + (b - a) / 2
    have hak : a ≤ k := by omega
    have hkb : k ≤ b := by omega
    let J : LongIntervalIndex L width := ⟨(a, b), hab, hbL, hlong⟩
    let left := balancedIntervalSpace (independentIntervalOperation parent U) width hwidth a k
    let right := balancedIntervalSpace (independentIntervalOperation parent U) width hwidth k b
    let W₀ := adjacentIntervalMerge L q a k b hak hkb left right
    have hW₀_viab : Submodule.IsViable (3 / 100 : ℝ) W₀
        (G.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap) := by
      with_reducible_and_instances
        have hmerge := isViable_adjacentIntervalMerge hak hkb G left right hS1 hS2
      rwa [show (3 / 200 : ℝ) + 3 / 200 = 3 / 100 by norm_num] at hmerge
    have hleft_dim : Module.finrank ℂ left ≤ D * s :=
      finrank_balancedIntervalSpace_dgFactorDTreeOperation_le hwidth o hq Φ h0 w etaLD D Bop c s
        (by omega) hleaf xi hN U a k hak (hkb.trans hbL)
    have hright_dim : Module.finrank ℂ right ≤ D * s :=
      finrank_balancedIntervalSpace_dgFactorDTreeOperation_le hwidth o hq Φ h0 w etaLD D Bop c s
        (by omega) hleaf xi hN U k b hkb hbL
    have hs_le_Dc : s ≤ D ^ c := Nat.le_pow_clog (by omega : 1 < D) s
    have hW₀_dim : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0 :=
      ((finrank_adjacentIntervalMerge_le hak hkb left right).trans
        (Nat.mul_le_mul hleft_dim hright_dim)).trans (mul_self_le_dgMacroInputDim hs_le_Dc)
    obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, hpc⟩ := hpre J
    obtain ⟨_, _, _, _, _, heta⟩ := hpc e (fun _ _ ↦ by
        linarith only [hbeta, hbeta1]) (fun _ _ ↦ le_rfl)
    obtain ⟨Thi, Tlo, Delta, hDelta, _, hupper, hlower, htrade, himprove⟩ :=
      heta etaLD heta0 le_rfl
    have hupper' : Submodule.IsCloseTo (1 / 10000 : ℝ) G Thi := by
      rw [← hG_eta]; exact hupper
    have hlower' : Submodule.IsCloseTo (1 / 10000 : ℝ) Tlo G := by
      rw [← hG_zero]; exact hlower
    have hThiDim : Module.finrank ℂ Thi ≤ rG := hupper'.finrank_le (by norm_num)
    have hF_imp : ∀ (Ssub : Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q))) (delta : ℝ),
        Submodule.IsViable delta Ssub
          (Thi.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap) →
        delta < 1 →
        Submodule.IsViable (Delta / (1 - delta) ^ 2)
          (⨆ i, Ssub.map
            (wordFamily (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop J) 1 i).toLinearMap)
          (Tlo.map (Entropy.regionTensorCoordinates q
            (interval L a b)).toLinearEquiv.toLinearMap) := by
      intro Ssub delta hS hdelta
      rw [iSup_map_wordFamily]
      rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
      have h1imp := (himprove 1 Ssub delta hS hdelta).2
      rw [pow_one] at h1imp
      exact h1imp
    have hloop := pi_rankUnitaryHaar_dgFactorDMacroLoop_failure_le
      (oracleFamilyCLM width o hq Φ h0 w etaLD D Bop J)
      (dgMacroSampleSize D c s) xi G W₀ hW₀_viab (ENNReal.ofReal beta')
      (fun j hj W ⟨v, hv⟩ hWG ↦ by
        have hWdim : Module.finrank ℂ W ≤ D ^ 2 * dgMacroSampleSize D c s j := by
          rw [hv]
          exact (finrank_dgFactorDMacroLoop_le _ (hN J) xi W₀ hW₀_dim v).1 j (by omega)
        have hsj : s ≤ dgMacroSampleSize D c s j := by
          dsimp only [dgMacroSampleSize]
          exact Nat.le_mul_of_pos_left s (pow_pos (by omega) _)
        exact rankUnitaryHaar_factorD_macroStep_failure_le (show b - a - 1 ≤ L by omega)
          hD2 hrG hDref hbeta'0 hbeta'1.le hsj G Thi Tlo Uref hThiDim hupper' hlower' hGU hUG hUMPS
          hDelta htrade.le _ hF_imp W hWG hWdim)
      (c + 1) le_rfl
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hloop
    exact hloop.trans hmul_beta
  refine ⟨⟨hell100, hD20, hs2, hDs1, hleaf, hc_le, hxi, hxi1⟩, hGoodMeas, hGoodCompl,
    fun U ↦ finrank_balancedIntervalSpace_dgFactorDTreeOperation_le hwidth o hq Φ h0 w etaLD D Bop
      c s (by omega) hleaf xi hN U 0 L (Nat.zero_le L) le_rfl,
    fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp hU.1⟩

/-- **Valid-oracle high-probability specification of `dgAlgorithmProgram` (ALVV Theorem `t:alg1`).**
One universal constant `K > 0` supplies, for every `K' ≥ K`, `L, q ≥ 2`, spectral gap `γ > 0`,
`0 < β < 1` with `log(1/β) ≤ 2(L + 2)`, `0 < δ < 1`, and **every valid oracle `o`**:
- unconditional MPS/MPO bond certification `ForallQueries o IsBondBounded` and declared cost bound
  `countQueries ≤ cost ≤ dgAlgorithmCostBound` for every multi-round Haar sample `U`; and
- a Borel event `Good` of failure at most `(L - 1) β` on which `FreeM.eval o (prog U)` returns
  `dim G` orthonormal open-MPS Ritz vectors of bond `≤ Bout`, mutually `δ / 2`-close to `G`, with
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
        let rG := Module.finrank ℂ G
        let w := min (1 : ℝ) (γ / 4)
        let etaLD := 3 * w
        let ell := softLDTreeEll q w etaLD
        let width := 4 * ell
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
        ∃ (hwidth : 1 ≤ width),
          (100 ≤ ell ∧ 20 ^ 20 ≤ D ∧ 1 ≤ Dref ∧ 2 ≤ s ∧ 1 ≤ D * s ∧ c + 1 ≤ L + rG + 10 ∧
            1 ≤ τ ∧ 0 < xi ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            let prog := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
              dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi A τ Bout rG xiR U
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
            (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
              dgAlgorithmCostBound L q width D Bop c s τ xi Bout) ∧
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
  intro K' hKK' L q hL hq Φ h0 h1 γ hγ config hRaw hgap beta δ hbeta hbeta1 hlogb hδ hδ1
    G rG w etaLD ell width D Bop Dref xi beta' s c delta' A τ xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hK1' : K1 ≤ K' := (le_max_left _ _).trans hKK'
  have hK2' : K2 ≤ K' := (le_max_right _ _).trans hKK'
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  with_reducible_and_instances
    obtain ⟨hDref, Uref, _, hUG, hGU, hUMPS⟩ :=
      href K' hK1' L q (by omega) Φ h0 h1 γ hγ hgap (1 / 10000) (by norm_num) (by norm_num)
  replace hDref : 1 ≤ dgReferenceBond K' L q rG γ (1 / 10000) := by convert hDref using 0
  change 1 ≤ Dref at hDref
  replace hUMPS : ∀ y ∈ Uref, IsOpenMPS L q Dref (fun z ↦ y z) := by
    convert hUMPS using 0
  with_reducible_and_instances
    obtain ⟨hwidth, ⟨hell100, hD20, hs2, hDs1, hleaf, hc_le, hxi, _⟩, _, _, _, _⟩ :=
      valid_oracle_dg_tree_good hq hγ hbeta hbeta1 hlogb Φ h0 h1 hgap hDref ⟨Uref, hGU, hUG, hUMPS⟩
        (ALVVQuery.isValidOracle_honestOracle L q)
  replace hs2 : 2 ≤ s := by convert hs2 using 0
  replace hDs1 : 1 ≤ D * s := by convert hDs1 using 0
  replace hc_le : c + 1 ≤ L + rG + 10 := by convert hc_le using 0
  obtain ⟨⟨_, _, hτ1, _, _, hxiR0, hBout1⟩, hstep3⟩ :=
    hrefine K' hK2' L q (by omega) Φ h0 h1 γ hγ hgap (D * s) hDs1 δ hδ hδ1
  replace hxiR0 : 0 < xiR := by convert hxiR0 using 0
  replace hBout1 : 1 ≤ Bout := by convert hBout1 using 0
  have hD2 : 2 ≤ D := (by decide : 2 ≤ 20 ^ 20).trans hD20
  have hD1 : 1 ≤ D := le_trans (by decide) hD2
  have hs_le_Dc : s ≤ D ^ c := Nat.le_pow_clog (by omega : 1 < D) s
  have hleafDs : q ^ width ≤ D * s :=
    hleaf.trans (Nat.le_mul_of_pos_right D (lt_of_lt_of_le (by decide : 0 < 2) hs2))
  refine ⟨hwidth, ⟨hell100, hD20, hDref, hs2, hDs1, hc_le, hτ1, hxi, hxiR0, hBout1⟩, ?_⟩
  intro o ho prog
  obtain ⟨_, _, hGoodMeas, hGoodCompl, hS0dim, hS0close⟩ :=
    valid_oracle_dg_tree_good hq hγ hbeta hbeta1 hlogb Φ h0 h1 hgap hDref ⟨Uref, hGU, hUG, hUMPS⟩
      ho
  let Good := dgFactorDTreeGood width hwidth o hq Φ h0 w etaLD D Bop c s xi G
  replace hGoodMeas : MeasurableSet Good := by convert hGoodMeas using 0
  replace hGoodCompl : multiRoundIntervalSamplingMeasure L q (c + 1) Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    convert hGoodCompl using 0
  replace hS0dim : ∀ U, Module.finrank ℂ (balancedIntervalSpace
      (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth 0 L) ≤
      D * s := by
    convert hS0dim using 0
  replace hS0close : ∀ U ∈ Good, Submodule.IsCloseTo (3 / 200 : ℝ)
      (nativeFullIntervalSpace L q (balancedIntervalSpace
        (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth 0 L)) G := by
    convert hS0close using 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact forallQueries_isBondBounded_dgAlgorithmProgram_of_valid ho hq Φ h0 h1 hw heta0 rfl hwidth
      le_rfl hD1 le_rfl hleafDs hs_le_Dc hxi A hτ1 hxiR0 rfl U
  · intro U
    exact ALVVQuery.countQueries_le_cost o ALVVQuery.queryCost (fun op ↦ op.one_le_queryCost)
      (prog U)
  · intro U
    exact cost_dgAlgorithmProgram_le o hq Φ h0 w etaLD width hwidth D Bop c s hD1 xi A τ Bout rG
      xiR U
  · refine ⟨_, hGoodMeas, hGoodCompl, fun U hU ↦ ?_⟩
    let S₀ := balancedIntervalSpace
      (dgFactorDTreeOperation width o hq Φ h0 w etaLD D Bop c s xi U) width hwidth 0 L
    obtain ⟨_, _, _, hdim_le, hritz⟩ := hstep3 S₀ (hS0close U hU) (hS0dim U)
    replace hdim_le : rG ≤ Module.finrank ℂ (nativeFullIntervalSpace L q
        (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      convert hdim_le using 0
    replace hritz : ∀ ψ : Fin rG → EuclideanSpace ℂ (Fin L → Fin q), Orthonormal ℂ ψ →
        (∀ i, ψ i ∈ (nativeFullIntervalSpace L q
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)).ritzSubspace
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) rG) →
        (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
        Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
        Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
          minEigenvalue hRaw + δ := by
      convert hritz using 0
    have heval_tree : FreeM.eval o (dgMergeTreeProgram hq Φ h0 w etaLD width hwidth D Bop c s xi U
        0 L (Nat.zero_le L) le_rfl) = S₀ :=
      eval_dgMergeTreeProgram_of_valid ho hq Φ h0 w etaLD width hwidth D Bop c s xi U 0 L
        (Nat.zero_le L) le_rfl
    have heval_loop : FreeM.eval o (ldFilterTrimLoopProgram (affineFilterMatrix Φ A) (D * s)
        (max (dgTreeNodeBond q width D s xi) Bout) xiR S₀ τ) =
        fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ :=
      eval_ldFilterTrimLoopProgram_of_valid ho (affineFilterMatrix Φ A) (D * s) _ xiR S₀ τ
    have heval_alg : FreeM.eval o (prog U) =
        o (ALVVQuery.ritzExtract (D * s) Bout rG Φ.hamiltonian hRaw
          (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ)) := by
      dsimp only [prog, dgAlgorithmProgram]
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_lift, heval_tree, heval_loop]
    obtain ⟨horth, hmem⟩ := ho.ritzExtract (D * s) Bout rG Φ.hamiltonian hRaw
      (fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ) hdim_le
    rw [heval_alg]
    exact ⟨horth, hritz _ horth hmem⟩

/-- Honest-oracle specialization of `exists_dgAlgorithmProgram_valid_oracle_spec`. -/
theorem exists_dgAlgorithmProgram_honest_oracle_spec :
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
        let rG := Module.finrank ℂ G
        let w := min (1 : ℝ) (γ / 4)
        let etaLD := 3 * w
        let ell := softLDTreeEll q w etaLD
        let width := 4 * ell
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
        ∃ (hwidth : 1 ≤ width),
          let o : {ι : Type} → ALVVQuery L q ι → ι := ALVVQuery.honestOracle (L := L) (q := q)
          let prog := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
            dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi A τ Bout rG xiR U
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, FreeM.cost o ALVVQuery.queryCost (prog U) ≤
            dgAlgorithmCostBound L q width D Bop c s τ xi Bout) ∧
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
  obtain ⟨K, hK, hspec⟩ := exists_dgAlgorithmProgram_valid_oracle_spec
  refine ⟨K, hK, fun K' hKK' L q hL hq Φ h0 h1 γ hγ hgap beta δ hbeta hbeta1 hlogb hδ hδ1 ↦ ?_⟩
  obtain ⟨hwidth, _, hall⟩ :=
    hspec K' hKK' L q hL hq Φ h0 h1 γ hγ hgap beta δ hbeta hbeta1 hlogb hδ hδ1
  exact ⟨hwidth, hall _ (ALVVQuery.isValidOracle_honestOracle L q)⟩

end ValidOracleDGTreeAndSpec

end TNLean.MPS.AreaLaw.ALVV
