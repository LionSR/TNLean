/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGSampleOnceTree
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.BalancedRegionalEnergy
import QICLean.Analysis.Parameter.ViableRefinementParameters
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGSampleOnceParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGFilterTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalGroundReference
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Sample-once interleaved `D s²` output: polynomial bond, energy, and printed refinement steps

Closes three quantitative output items on top of the physical sample-once interleaved
`M = D ^ k * s ≤ D * s ^ 2` merge tree of `PhysicalDGSampleOnceTree`:

1. **Same-family recursive regional energy estimation**
   (`sampleOnce_soft_regional_filter_precision_bounds`,
   `exists_sampleOnce_root_energy_of_calibrated_words`): every successful seed in
   `canonicalSampleOnceTreeGood` carries one simultaneous `estimate : ℕ → ℕ → ℝ` giving a
   one-sided lower energy estimate of width `49 / 16` at `[0, L)`, exact attained minima on short
   leaves, and literal raw soft-compression updates from the same families on every listed long
   node.
2. **Uniform polynomial `C * Z ^ k` output bond with universal `C_deg * U₀ ^ 10 / g ^ 2` scaling**
   (`exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy`,
   `exists_physical_dg_sampleOnce_ritz_polynomial_bound_with_constants`,
   `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy_high_prob`): at fixed `q`
   and `gamma > 0`, one pair `(C, k_poly)` with `log (max C 1)` and `k_poly` bounded by
   `C_deg * (1 + log (max q 50) + log (1 / g)) ^ 10 / g ^ 2` controls `D`, `s`, `M`, and `Bout`
   polynomially in `Z_beta = (L + 1) * (r + 1) * (1 + 1 / eta) * (2 + sqrt (1 / beta))` for all
   `beta ∈ (0, 1)`, and in `Z = (L + 1) * (r + 1) * (1 + 1 / eta)` whenever `(L + 1)⁻¹ ^ 2 ≤ beta`
   (including `beta = 1 / L ^ 2`, `L ≥ 2`, with strict `> 1 - 1 / L` success probability).
3. **Literal printed final-refinement iteration count**
   (`exists_physical_dg_sampleOnce_printed_step_closeness`): for every `0 < delta ≤ 1 / 2`,
   `⌊10 * ‖H‖ / gamma * log (1 / delta)⌋₊` steps of `I - ‖H‖⁻¹ • H` and collective trimming on the
   root of every successful sample-once tree, begun at single sites or at blocks of at most
   `4 * ell` sites, reach `delta`-closeness (and `delta`-viability) to `G`
   with `finrank ≤ M ≤ D * s ^ 2` and uniform polynomial open-MPS bond.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1628–1640, Figure `fig:merge-prime`,
lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817.

**Local fix (sample-once energy, polynomial scaling, and final refinement):** The sample-once
interleaved tree uses the single-base count `D = D_inner ^ 2` with `k = Nat.clog D s`, corrected
one-sided energy updates biased downward by three with attained collar minima, and normalized
raw-filter gain for final refinement; Ritz extraction at error `eta / 2` uses
`rho = eta * gamma / (2 * A + eta * gamma)` while the printed count
`⌊10 * ‖H‖ / gamma * log (1 / delta)⌋₊` achieves `delta`-closeness for `0 < delta ≤ 1 / 2`. See
`docs/paper-gaps/alvv16_approximation_parameters.tex`,
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`, and
`docs/paper-gaps/alvv16_final_filter_gain.tex`.

**Scope restriction (block leaves for the energies, hard-clipped families, capped gap, and running
time):** Items 1 and 2 keep the full space on leaves of at most `4 * ell` sites, while item 3
allows every leaf width from `1` to `4 * ell`; families act through the hard-clipped Hamiltonian
rather than soft-truncated Generate, quantitative bounds use `g = min gamma 1` and depend on `beta`
through `w = 1 + log r + log (1 / beta)`, and no algorithmic running time or measurable Ritz-basis
selection is asserted. See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (interval)
open scoped ENNReal
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

section SampleOnceEnergy

/-- Target closeness `tau` and one-word viability loss `Delta / (1 - 1 / 4) ^ 2` for the
single-base sample-once parameters (`D = Dinner ^ 2`, `a = 3 / (32 * D ^ 2 * s ^ 3)`,
`tau = a ^ 2 / 1048576`, `Delta = (1 / 200000) / D ^ 6`) satisfy the regional-energy precision
requirements at inner count `Dinner`. Supporting ALVV, arXiv:1602.08828v2, Lemma `l:er`,
lines 597–622, Figure `fig:algo1`, line 1631, and line 1807. -/
theorem sampleOnce_soft_regional_filter_precision_bounds (Dinner s : ℕ)
    (hDinner : 2 ≤ Dinner) (hs : 1 ≤ s) :
    let D := Dinner ^ 2
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)
    let tau := a ^ 2 / 1048576
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 6
    0 < tau ∧ tau ≤ 1 / (1024 * ((Dinner : ℝ) + 1)) ∧
      0 < Delta / (1 - (1 / 4 : ℝ)) ^ 2 ∧
      Delta / (1 - (1 / 4 : ℝ)) ^ 2 ≤ 1 / (100 * ((Dinner : ℝ) + 1)) := by
  intro D a tau Delta
  have hDR : (2 : ℝ) ≤ Dinner := by exact_mod_cast hDinner
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hDpos : (0 : ℝ) < Dinner := by linarith only [hDR]
  have hspos : (0 : ℝ) < s := by linarith only [hsR]
  have hDcast : (D : ℝ) = (Dinner : ℝ) ^ 2 := by simp only [D, Nat.cast_pow]
  have hDpow4 : (Dinner : ℝ) ≤ (Dinner : ℝ) ^ 4 :=
    le_self_pow₀ (by linarith only [hDR]) (by norm_num : 4 ≠ 0)
  have hDpow12 : (Dinner : ℝ) ≤ (Dinner : ℝ) ^ 12 :=
    le_self_pow₀ (by linarith only [hDR]) (by norm_num : 12 ≠ 0)
  have hprod : (Dinner : ℝ) ≤ (D : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
    rw [hDcast, ← pow_mul]
    exact hDpow4.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hsR))
  have ha0 : 0 < a := by dsimp only [a]; rw [hDcast]; positivity
  have ha : a ≤ 3 / (32 * (Dinner : ℝ)) := by
    dsimp only [a]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hprod])
  have htauSmall : (3 / (32 * (Dinner : ℝ))) ^ 2 / 1048576 ≤ 1 / (1024 * ((Dinner : ℝ) + 1)) := by
    field_simp
    nlinarith only [hDR, sq_nonneg ((Dinner : ℝ) - 1)]
  have hloss : Delta / (1 - (1 / 4 : ℝ)) ^ 2 ≤ 1 / (100 * ((Dinner : ℝ) + 1)) := by
    dsimp only [Delta]
    rw [hDcast, ← pow_mul, show (2 : ℕ) * 6 = 12 by norm_num]
    field_simp
    nlinarith only [hDR, hDpow12]
  refine ⟨by dsimp only [tau]; positivity,
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0.le ha 2) (by norm_num)).trans htauSmall,
    by dsimp only [Delta]; rw [hDcast]; norm_num; positivity, hloss⟩

/-- On every successful seed in `canonicalSampleOnceTreeGood`, the same calibrated physical
families and clipped targets construct one simultaneous recursive energy function
`estimate : ℕ → ℕ → ℝ` with one-sided error at most `49 / 16` at `[0, L)`, exact attained minima
on short leaves, and literal same-family raw soft-compression updates on every listed long node.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631 and 1807. -/
theorem exists_sampleOnce_root_energy_of_calibrated_words {L q ell Dinner s k : ℕ}
    (hq : 0 < q) (hell : 21 ≤ ell) (hDinner : 2 ≤ Dinner) (hs : 1 ≤ s)
    (hDinnerDef : Dinner = (max q 50 * ell ^ 2) ^ (22 * ell))
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu gamma : ℝ) (hgamma : 0 < gamma) (hwidth : 1 ≤ 4 * ell)
    (T : LongIntervalIndex L (4 * ell) → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (N : LongIntervalIndex L (4 * ell) → ℕ)
    (F : ∀ J : LongIntervalIndex L (4 * ell),
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) :
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let D := Dinner ^ 2
    let tau := (3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3)) ^ 2 / 1048576
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 6
    (∀ J, Module.finrank ℂ (T J) = Module.finrank ℂ G ∧
      Submodule.IsCloseTo tau G (T J) ∧
      ∀ (power : ℕ)
        (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) (delta : ℝ),
        Submodule.IsViable delta S ((T J).map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ word : Fin power → Fin (N J),
          S.map ((List.ofFn (fun j ↦ F J (word j))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
          Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
            ((T J).map (Entropy.regionTensorCoordinates q
              (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)) →
    ∀ (xi : ℝ) (seed : IntervalSamplingChoices L q),
      seed ∈ canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200 : ℝ) →
    ∃ estimate : ℕ → ℕ → ℝ,
      ALVV.IsRegionalLowerEnergyEstimate Φ 0 L (49 / 16) (estimate 0 L) ∧
      (L - 0 ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ 0 L 0 (estimate 0 L)) ∧
      ∀ J : LongIntervalIndex L (4 * ell),
        J.val ∈ balancedIntervalMergeList (4 * ell) hwidth 0 L →
        let l := J.val.1; let r := J.val.2; let mid := l + (r - l) / 2
        let hpk : l ≤ mid := Nat.le_add_right l ((r - l) / 2)
        let hkr : mid ≤ r :=
          (Nat.add_le_add_left (Nat.div_le_self (r - l) 2) l).trans_eq
            (Nat.add_sub_of_le J.property.1)
        ALVV.IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r) ∧
        (mid - l ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ l mid 0 (estimate l mid)) ∧
        (r - mid ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ mid r 0 (estimate mid r)) ∧
        ALVV.IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
          (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
            (4 * ell) hwidth l mid)
          (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
            (4 * ell) hwidth mid r)
          (estimate l mid) (estimate mid r) (estimate l r) := by
  classical
  intro H hH hmu hgap G D tau Delta htargets xi seed hgood
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  have hmin : minEigenvalue hH = mu := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hmu
      simpa only [hj] using minEigenvalue_le hH j
    · apply Finset.le_min'
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rcases hgap _ (hH.eigenvalues_mem_spectrum_real i) with heq | hle
      · exact heq.ge
      · exact (le_add_of_nonneg_right hgamma.le).trans hle
  have hcount : 50 * ell ^ 2 ≤ Dinner := by
    have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
    have hbase : 1 ≤ max q 50 * ell ^ 2 :=
      Nat.mul_pos (lt_of_lt_of_le (by decide) (Nat.le_max_right q 50)) (pow_pos hell1 2)
    exact (Nat.mul_le_mul_right _ (Nat.le_max_right q 50)).trans
      ((le_self_pow hbase (Nat.mul_ne_zero (by decide) (by omega))).trans hDinnerDef.symm.le)
  obtain ⟨htau0, htau, hloss0, hloss⟩ :=
    sampleOnce_soft_regional_filter_precision_bounds Dinner s hDinner hs
  let Gmin := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
  have htargetEq : Gmin = G :=
    congrArg (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues) hmin
  let operation := canonicalSampleOnceOperation N F k s xi seed
  let rootList := balancedIntervalMergeList (4 * ell) hwidth 0 L
  apply ALVV.exists_balanced_root_regional_energy_assignment hq hwidth Φ h0 h1 N F operation
    0 L (Nat.zero_le L) le_rfl
  intro J hJ l r mid hpk hkr
  have hlong : 4 * ell < r - l := J.property.2.2
  have hdescendant {K} (hK : K ∈ balancedIntervalMergeList (4 * ell) hwidth l mid ∨
      K ∈ balancedIntervalMergeList (4 * ell) hwidth mid r) : K ∈ rootList := by
    apply mem_balancedIntervalMergeList_trans (4 * ell) hwidth hJ
    rw [balancedIntervalMergeList, dite_eq_right (by omega : ¬r - l ≤ 4 * ell)]
    rw [List.mem_append, List.mem_append]
    exact hK.elim (fun h ↦ .inl (.inl h)) (fun h ↦ .inl (.inr h))
  have hviable (a b : ℕ) (hcontained : 4 * ell < b - a → (a, b) ∈ rootList) :
      Submodule.IsViable (3 / 200 : ℝ) (balancedIntervalSpace operation (4 * ell) hwidth a b)
        (Gmin.map (Entropy.regionTensorCoordinates q
          (interval L a b)).toLinearEquiv.toLinearMap) := by
    rw [htargetEq]
    by_cases hshort : b - a ≤ 4 * ell
    · rw [balancedIntervalSpace_of_short operation hwidth hshort]
      exact Submodule.isViable_top _ (by norm_num) _
    · exact hgood.2 (a, b) (hcontained (by omega))
  have hS1 := hviable l mid (fun hc ↦
    hdescendant (Or.inl (self_mem_balancedIntervalMergeList _ hwidth l mid hc)))
  have hS2 := hviable mid r (fun hc ↦
    hdescendant (Or.inr (self_mem_balancedIntervalMergeList _ hwidth mid r hc)))
  obtain ⟨hdimT, hGT, hwords⟩ := htargets J
  have hdimMin : Module.finrank ℂ (T J) = Module.finrank ℂ Gmin := by rw [htargetEq]; exact hdimT
  have hGTMin : Submodule.IsCloseTo tau Gmin (T J) := by rw [htargetEq]; exact hGT
  have hone (S : Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q)))
      (hS : Submodule.IsViable (1 / 4 : ℝ) S ((T J).map (Entropy.regionTensorCoordinates q
        (interval L l r)).toLinearEquiv.toLinearMap)) :
      let grow := ⨆ word : Fin 1 → Fin (N J),
        S.map ((List.ofFn (fun j ↦ F J (word j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ Dinner ^ 2 * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta / (1 - (1 / 4 : ℝ)) ^ 2) grow
          ((T J).map (Entropy.regionTensorCoordinates q
            (interval L l r)).toLinearEquiv.toLinearMap) := by
    simpa only [D, pow_one] using hwords 1 S (1 / 4) hS (by norm_num)
  exact ALVV.exists_soft_word_node_energy_update_of_precision hq (by omega : l ≤ l + ell)
    (by omega : l + ell ≤ r - ell) (Nat.sub_le _ _) J.property.2.1
    (by omega : l + ell - l ≤ 2 * ell) (by omega : r - (r - ell) ≤ 2 * ell)
    hell hDinner hcount htau0 htau hloss0 hloss Φ h0 h1 (T J) (F J)
    (by with_reducible exact hdimMin) (by with_reducible exact hGTMin)
    (by with_reducible exact hone) mid hpk hkr
    (balancedIntervalSpace operation (4 * ell) hwidth l mid)
    (balancedIntervalSpace operation (4 * ell) hwidth mid r)
    (by with_reducible exact hS1) (by with_reducible exact hS2)

end SampleOnceEnergy

section SampleOnceUnifiedOutput

private theorem bondInteraction_norm_sub_mu_le {L q : ℕ} (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {mu : ℝ} (hmu : mu ∈ spectrum ℝ Φ.hamiltonian) :
    0 ≤ mu ∧ ‖Φ.hamiltonian‖ - mu ≤ (L : ℝ) + 1 := by
  have hmu0 : 0 ≤ mu := spectrum_nonneg_of_nonneg
    (show 0 ≤ Φ.hamiltonian from Finset.sum_nonneg fun i _ ↦ h0 i) hmu
  have hnorm : ‖Φ.hamiltonian‖ ≤ ((L - 1 : ℕ) : ℝ) := by
    simpa only [ManyBody.LocalInteraction.hamiltonian, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      norm_sum_le_of_le (Finset.univ : Finset (Fin (L - 1)))
        (fun i _ ↦ (CStarAlgebra.norm_le_one_iff_of_nonneg (Φ.term i) (h0 i)).mpr (h1 i))
  have hlen : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show L - 1 ≤ L + 1 by omega)
  exact ⟨hmu0, by linarith only [hnorm, hmu0, hlen]⟩

/-- **Unified sample-once interleaved `D s²` theorem with energy estimation, Ritz extraction, and
uniform polynomial MPS bond.** For any nearest-neighbour chain satisfying Assumption (DG) and any
per-merge failure `beta ∈ (0, 1)`, constructs the single-base sample-once families (`N J ≤ D`)
before every accuracy `eta > 0` and all seeds. At fixed local dimension `q` and gap `gamma > 0`,
one pair `(C, k_poly)` with both `log (max C 1)` and `k_poly` bounded by
`C_deg * (1 + log (max q 50) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2` controls `D`, `s`,
`M = D ^ k * s ≤ D * s ^ 2`, and the all-span open-MPS bond `Bout` polynomially in
`Z_beta = (L + 1) * (r + 1) * (1 + 1 / eta) * (2 + sqrt (1 / beta))`, and in the exact
`Z = (L + 1) * (r + 1) * (1 + 1 / eta)` whenever `(L + 1)⁻¹ ^ 2 ≤ beta`. On the Borel event `Good`
(failure `≤ (L - 1) * beta`), every seed simultaneously carries a recursive same-family regional
energy function, a `3 / 200`-close native root with bond `Bout`, and an `r`-dimensional Ritz space
from literal final refinement that is mutually `eta / 2`-close to `G` with bond `Bout`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1628–1640, Figure `fig:merge-prime`,
lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy :
    ∃ Ctail Cscale Ktree Kfinal Cdeg : ℝ,
    21 ≤ Ctail ∧ 21 ≤ Cscale ∧ 0 < Ktree ∧ 0 < Kfinal ∧ 0 < Cdeg ∧
    ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      Real.log (max C 1) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∀ (L : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
      (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu : ℝ),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (Cscale * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    let Z0 := ((L : ℝ) + 1) * ((rG : ℝ) + 1)
    let Z0beta := Z0 * (2 + Real.sqrt (1 / beta))
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ k ∧ M ≤ D * s ^ 2 ∧
      (D : ℝ) ≤ C * Z0beta ^ kPoly ∧ (s : ℝ) ≤ C * Z0beta ^ kPoly ∧
      (M : ℝ) ≤ C * Z0beta ^ kPoly ∧
      (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta →
        (D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly)) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Btree : ℕ, 1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    let Dref := rG ^ 2 * Btree; let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∃ hwidth : 1 ≤ 4 * ell, ∃ hq : 0 < q,
      ∃ (N : LongIntervalIndex L (4 * ell) → ℕ)
        (F : ∀ J : LongIntervalIndex L (4 * ell),
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Dtree := Dref * Nat.ceil (1 / a); let A := ‖H‖ - mu; let c := gamma / A
      let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
      ∀ eta : ℝ, 0 < eta → let rho := eta * gamma / (2 * A + eta * gamma)
      let n := Nat.ceil (4 / c * Real.log (1 / rho)) + 1; let epsilonFinal := c ^ 2 * rho / 32768
      let bfinal := 16 + Real.log (1 / g) +
        Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
      ∃ Bfinal : ℕ, 1 ≤ Bfinal ∧ Real.log (Bfinal : ℝ) ≤
        Kfinal * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bfinal) ∧
      let b := rG ^ 2 * Bfinal; let Dcommon := max Dtree b
      let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rho))
      let xi := 1 / (1000 * ((Dcommon * Nfinal : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
      0 < xi ∧ xi ≤ xiMax ∧
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          (4 * ell) hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      let Bout : ℕ := 1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2
      let Z := Z0 * (1 + 1 / eta)
      let Zbeta := Z * (2 + Real.sqrt (1 / beta))
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good ∧
        (Bout : ℝ) ≤ C * Zbeta ^ kPoly ∧
        (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta → (Bout : ℝ) ≤ C * Z ^ kPoly) ∧
      ∀ seed ∈ Good,
        (∃ estimate : ℕ → ℕ → ℝ,
          ALVV.IsRegionalLowerEnergyEstimate Φ 0 L (49 / 16) (estimate 0 L) ∧
          (L - 0 ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ 0 L 0 (estimate 0 L)) ∧
          ∀ J : LongIntervalIndex L (4 * ell),
            J.val ∈ balancedIntervalMergeList (4 * ell) hwidth 0 L →
            let l := J.val.1; let r := J.val.2; let mid := l + (r - l) / 2
            let hpk : l ≤ mid := Nat.le_add_right l ((r - l) / 2)
            let hkr : mid ≤ r :=
              (Nat.add_le_add_left (Nat.div_le_self (r - l) 2) l).trans_eq
                (Nat.add_sub_of_le J.property.1)
            ALVV.IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r) ∧
            (mid - l ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ l mid 0 (estimate l mid)) ∧
            (r - mid ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ mid r 0 (estimate mid r)) ∧
            ALVV.IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
              (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
                (4 * ell) hwidth l mid)
              (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
                (4 * ell) hwidth mid r)
              (estimate l mid) (estimate mid r) (estimate l r)) ∧
        let S0 := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          (4 * ell) hwidth 0 L
        let W0 := nativeFullIntervalSpace L q S0
        Submodule.IsCloseTo (3 / 200 : ℝ) W0 G ∧
          (∀ z ∈ W0, IsOpenMPS L q Bout (fun x ↦ z x)) ∧
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) rG
          0 < n ∧ Submodule.IsCloseTo rho W G ∧ Module.finrank ℂ S ≤ M ∧
          R ≤ W ∧ Module.finrank ℂ R = rG ∧
          Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
          ∀ z ∈ R, IsOpenMPS L q Bout (fun x ↦ z x) := by
  classical
  obtain ⟨Ctail, Cscale, Ktree, hCtail, hCscale, hKtree, htree⟩ :=
    exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le_with_words
  obtain ⟨Kfinal, hKfinal, hauto⟩ := exists_physical_dg_automatic_same_candidate_refinement
  obtain ⟨Cdeg, hCdeg, hpolyAll⟩ :=
    Real.exists_interleaved_single_base_output_polynomial_bound_with_constants
      Cscale Ktree Kfinal hCscale hKtree hKfinal
  refine ⟨Ctail, Cscale, Ktree, Kfinal, Cdeg, hCtail, hCscale, hKtree, hKfinal, hCdeg, ?_⟩
  intro q gamma hgamma
  obtain ⟨C, hC, hlogC, kPoly, hkPoly, hpoly⟩ := hpolyAll q gamma hgamma
  refine ⟨C, hC, hlogC, kPoly, hkPoly, ?_⟩
  intro L Φ h0 h1 mu nu H hH hmu hnu hmunu hgap beta hbeta hbeta1
    G rG g m w v ell D s k M a tau Z0 Z0beta
  obtain ⟨hSc, Btree, hBtree, hlogBtree, _, _, _, hxiMax, hwidths⟩ :=
    htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap beta hbeta hbeta1
  rcases hSc with ⟨hell, hD4, hs2, hsUpper, hk1, hMle, ha, _, hlogD⟩
  replace hell : 21 ≤ ell := by with_reducible exact hell
  replace hD4 : 4 ≤ D := by with_reducible exact hD4
  replace hs2 : 2 ≤ s := by with_reducible exact hs2
  replace hk1 : 1 ≤ k := by with_reducible exact hk1
  replace hMle : M ≤ D * s ^ 2 := by with_reducible exact hMle
  replace ha : 0 < a := by with_reducible exact ha
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2)
    (hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu))
  obtain ⟨_, hA, hc, hc1, _⟩ :=
    physical_dg_normalized_ground_filter_spec Φ h0 mu nu gamma hgamma hmu hnu hmunu hgap
  have hgammaA : gamma ≤ ‖H‖ - mu := (div_le_one hA).mp hc1
  obtain ⟨_, hAL⟩ := bondInteraction_norm_sub_mu_le Φ h0 h1 hmu
  obtain ⟨⟨hDpoly, hSpoly, hMpoly⟩, hRegA0, hBoutPoly⟩ :=
    hpoly L rG D s M (‖H‖ - mu) beta hrG hD4 hs2 hMle hgammaA hAL hbeta hbeta1
      (by with_reducible exact hlogD) (by with_reducible exact hsUpper)
  with_reducible refine ⟨⟨hell, hD4, hs2, hk1, hMle, hDpoly, hSpoly, hMpoly, hRegA0⟩, ?_⟩
  intro u bref
  with_reducible refine ⟨Btree, hBtree, hlogBtree, ?_⟩
  intro Dref xiMax
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  have hwidth : 1 ≤ 4 * ell := Nat.mul_pos (by decide) hell1
  obtain ⟨T, N, F, hN, htargets, hxiAll⟩ := by with_reducible exact hwidths _ hwidth le_rfl
  with_reducible refine ⟨hxiMax, hwidth, hq, N, F, hN, ?_⟩
  have hDinner2 : 2 ≤ (m * ell ^ 2) ^ (22 * ell) := by
    have hbase : 1 < m * ell ^ 2 := ((by decide : 1 < 50).trans_le (Nat.le_max_right q 50)).trans_le
      (Nat.le_mul_of_pos_right m (pow_pos hell1 2))
    exact Nat.one_lt_pow (Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hell1)) hbase
  have henergy := exists_sampleOnce_root_energy_of_calibrated_words
    (L := L) (q := q) (ell := ell) (Dinner := (m * ell ^ 2) ^ (22 * ell)) (s := s) (k := k)
    hq hell hDinner2 ((by decide : 1 ≤ 2).trans hs2) (by with_reducible rfl) Φ h0 h1 mu gamma
    hgamma (by with_reducible exact hwidth) (by with_reducible exact T)
    (by with_reducible exact N) (by with_reducible exact F) (by with_reducible exact hmu)
    (by with_reducible exact hgap) (fun J ↦ by
      with_reducible exact ⟨(htargets J).1, (htargets J).2.2.1, (htargets J).2.2.2.2.2⟩)
  intro Dtree A c Kraw eta heta rho n epsilonFinal bfinal
  have hDref : 1 ≤ Dref := Nat.mul_pos (pow_pos hrG 2) hBtree
  have hDtree : 1 ≤ Dtree := Nat.mul_pos hDref (Nat.one_le_ceil_iff.mpr (one_div_pos.mpr ha))
  have hD1 : 1 ≤ D := (by decide : 1 ≤ 4).trans hD4
  refine (hauto L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap Dtree D hDtree hD1 eta
    heta).elim fun Bfinal hB ↦ ?_
  have hlogBfinal := hB.2.1
  with_reducible refine ⟨Bfinal, hB.1, hlogBfinal, ?_⟩
  intro b Dcommon Nfinal xi
  refine Exists.elim hB.2.2 fun U hU ↦ ?_
  have hxi : 0 < xi := by with_reducible exact hU.2.2.2.2.1
  have hxiCoarse : xi ≤ 1 / (1000 * (Dtree : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
    with_reducible exact hU.2.2.2.2.2.1
  have hterminal := hU.2.2.2.2.2.2.2
  have hxiTree : xi ≤ xiMax :=
    hxiCoarse.trans (Real.interleaved_single_base_tree_radius_le hDref ha)
  have hx := hxiAll xi hxi (by with_reducible exact hxiTree)
  have hprofile := hx.1
  with_reducible refine ⟨hxi, hxiTree, hprofile, ?_⟩
  intro Good Bout Z Zbeta
  have hrhoParam := Real.viable_refinement_error_parameters hgamma hgammaA heta
  have hBP := hBoutPoly Btree hBtree (by with_reducible exact hlogBtree) eta rho heta
    (by with_reducible exact le_rfl) hrhoParam.2.2.2.1.le Bfinal hB.1
    (by with_reducible exact hlogBfinal)
  with_reducible refine ⟨hx.2.1, hx.2.2.1, hx.2.2.2, hBP.1, hBP.2, ?_⟩
  intro seed hseed
  have hrootProfile := hprofile seed 0 L (Nat.zero_le L) le_rfl
  have hseed1 := hseed.1
  have hcloseRoot := (isViable_fullInterval_iff_isCloseTo _ G).mp hseed1
  have hDN : 1 ≤ Dcommon * Nfinal := by
    have hrho0 : 0 < rho := hrhoParam.2.2.1
    have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.zero_lt_one.trans_le hD1
    have hNf : 1 ≤ Nfinal := Nat.one_le_ceil_iff.mpr
      (div_pos (mul_pos (by norm_num) (pow_pos hD0 12)) (mul_pos hrhoParam.1 hrho0))
    simpa only [one_mul] using Nat.mul_le_mul (hDtree.trans (Nat.le_max_left Dtree b)) hNf
  have hE := henergy xi seed (by with_reducible exact hseed)
  have hrootSpan : IsIntervalSpanWithRankBound L q 0 L M xi
      (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed) _ hwidth 0 L) :=
    by with_reducible exact hrootProfile.2
  have hMPS0 : ∀ z ∈ nativeFullIntervalSpace L q
      (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed) _ hwidth 0 L),
      IsOpenMPS L q Bout (fun x ↦ z x) := fun z hz ↦
    isOpenMPS_of_mem_nativeFullIntervalSpace_of_trimming_rank_bound hDN hrootSpan hz
  have hrootDim := hrootProfile.1
  have hterm := hterminal M _ (by with_reducible exact hrootDim)
    (by with_reducible exact hcloseRoot)
  with_reducible exact ⟨hE, hcloseRoot, hMPS0, hterm⟩

/-- **Compact uniform polynomial bound for the sample-once interleaved `D s²` Ritz output.**
Packages the uniform polynomial parameter bounds (`D, s, M`) and all-span open-MPS bond `Bout`
with universal `C_deg * (1 + log (max q 50) + log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2`
control on both `log (max C 1)` and `k_poly`, and existentially quantifies a Borel event `Good`
with failure probability at most `(L - 1) * beta` together with a per-sample `r`-dimensional
open-MPS subspace `R` mutually `eta / 2`-close to `G` (extracted from the canonical sample-once
tree and its per-sample Ritz subspace in
`exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy`).
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and Theorem
`t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_sampleOnce_ritz_polynomial_bound_with_constants :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧ ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      Real.log (max C 1) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∀ (L : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
      (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu : ℝ),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let Z0 := ((L : ℝ) + 1) * ((rG : ℝ) + 1)
    let Z0beta := Z0 * (2 + Real.sqrt (1 / beta))
    ∃ (D s M : ℕ), 4 ≤ D ∧ 2 ≤ s ∧ M ≤ D * s ^ 2 ∧
      (D : ℝ) ≤ C * Z0beta ^ kPoly ∧ (s : ℝ) ≤ C * Z0beta ^ kPoly ∧
      (M : ℝ) ≤ C * Z0beta ^ kPoly ∧
      (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta →
        (D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly) ∧
    ∀ eta : ℝ, 0 < eta →
      let Z := Z0 * (1 + 1 / eta)
      let Zbeta := Z * (2 + Real.sqrt (1 / beta))
      ∃ (Bout : ℕ) (Good : Set (IntervalSamplingChoices L q)),
        (Bout : ℝ) ≤ C * Zbeta ^ kPoly ∧
        (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta → (Bout : ℝ) ≤ C * Z ^ kPoly) ∧
        MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good ∧
        ∀ _seed ∈ Good, ∃ R : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
          Module.finrank ℂ R = rG ∧ Submodule.IsCloseTo (eta / 2) G R ∧
          Submodule.IsCloseTo (eta / 2) R G ∧ ∀ z ∈ R, IsOpenMPS L q Bout (fun x ↦ z x) := by
  obtain ⟨_, _, _, _, Cdeg, _, _, _, _, hCdeg, hmain⟩ :=
    exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro q gamma hgamma
  obtain ⟨C, hC, hlogC, kPoly, hkPoly, hmain⟩ := hmain q gamma hgamma
  refine ⟨C, hC, hlogC, kPoly, hkPoly, ?_⟩
  intro L Φ h0 h1 mu nu H hH hmu hnu hmunu hgap beta hbeta hbeta1 G rG Z0 Z0beta
  obtain ⟨⟨_, hD4, hs2, _, hMle, hDpoly, hSpoly, hMpoly, hRegA0⟩, hrest1⟩ :=
    hmain L Φ h0 h1 mu nu hmu hnu hmunu hgap beta hbeta hbeta1
  obtain ⟨_, _, _, hrest2⟩ := hrest1
  obtain ⟨_, _, _, _, _, _, hacc⟩ := hrest2
  with_reducible refine ⟨_, _, _, hD4, hs2, hMle, hDpoly, hSpoly, hMpoly, hRegA0, ?_⟩
  intro eta heta Z Zbeta
  obtain ⟨_, _, _, hacc2⟩ := hacc eta heta
  obtain ⟨_, _, _, hacc3⟩ := hacc2
  obtain ⟨hGood, hCompl, hSucc, hBoutBeta, hBoutRegA, hSeeds⟩ := hacc3
  with_reducible refine ⟨_, _, hBoutBeta, hBoutRegA, hGood, hCompl, hSucc, ?_⟩
  intro seed hseed
  obtain ⟨_, _, _, _, _, _, _, hdimR, hGR, hRG, hMPS⟩ := hSeeds seed hseed
  with_reducible exact ⟨_, hdimR, hGR, hRG, hMPS⟩

/-- **Flagship high-probability sample-once interleaved `D s²` theorem at `beta = 1 / L ^ 2`
(`L ≥ 2`).** Specializes `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy`
to `beta = 1 / L ^ 2`, giving strict overall success probability `> 1 - 1 / L`, unconditional
`M = D ^ k * s ≤ D * s ^ 2` node profiles, same-family recursive regional energy estimation on
every successful seed, literal final refinement and mutual `eta / 2`-close `r`-dimensional Ritz
extraction, and exact uniform polynomial MPS bond
`Bout ≤ C * ((L + 1) * (r + 1) * (1 + 1 / eta)) ^ k_poly` with universal `C_deg * U₀ ^ 10 / g ^ 2`
control on both `log (max C 1)` and `k_poly`. Supporting ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, lines 1628–1640, Figure `fig:merge-prime`, lines 1664–1673, and Theorem `t:alg1`,
lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy_high_prob :
    ∃ Ctail Cscale Ktree Kfinal Cdeg : ℝ,
    21 ≤ Ctail ∧ 21 ≤ Cscale ∧ 0 < Ktree ∧ 0 < Kfinal ∧ 0 < Cdeg ∧
    ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      Real.log (max C 1) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∀ (L : ℕ), 2 ≤ L →
    ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
      (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu : ℝ),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let beta : ℝ := 1 / (L : ℝ) ^ 2
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (Cscale * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    let Z0 := ((L : ℝ) + 1) * ((rG : ℝ) + 1)
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ k ∧ M ≤ D * s ^ 2 ∧
      (D : ℝ) ≤ C * Z0 ^ kPoly ∧ (s : ℝ) ≤ C * Z0 ^ kPoly ∧ (M : ℝ) ≤ C * Z0 ^ kPoly) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Btree : ℕ, 1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    let Dref := rG ^ 2 * Btree; let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∃ hwidth : 1 ≤ 4 * ell, ∃ hq : 0 < q,
      ∃ (N : LongIntervalIndex L (4 * ell) → ℕ)
        (F : ∀ J : LongIntervalIndex L (4 * ell),
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Dtree := Dref * Nat.ceil (1 / a); let A := ‖H‖ - mu; let c := gamma / A
      let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
      ∀ eta : ℝ, 0 < eta → let rho := eta * gamma / (2 * A + eta * gamma)
      let n := Nat.ceil (4 / c * Real.log (1 / rho)) + 1; let epsilonFinal := c ^ 2 * rho / 32768
      let bfinal := 16 + Real.log (1 / g) +
        Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
      ∃ Bfinal : ℕ, 1 ≤ Bfinal ∧ Real.log (Bfinal : ℝ) ≤
        Kfinal * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bfinal) ∧
      let b := rG ^ 2 * Bfinal; let Dcommon := max Dtree b
      let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rho))
      let xi := 1 / (1000 * ((Dcommon * Nfinal : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
      0 < xi ∧ xi ≤ xiMax ∧
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          (4 * ell) hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      let Bout : ℕ := 1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
        1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
        1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
        (Bout : ℝ) ≤ C * (Z0 * (1 + 1 / eta)) ^ kPoly ∧
      ∀ seed ∈ Good,
        (∃ estimate : ℕ → ℕ → ℝ,
          ALVV.IsRegionalLowerEnergyEstimate Φ 0 L (49 / 16) (estimate 0 L) ∧
          (L - 0 ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ 0 L 0 (estimate 0 L)) ∧
          ∀ J : LongIntervalIndex L (4 * ell),
            J.val ∈ balancedIntervalMergeList (4 * ell) hwidth 0 L →
            let l := J.val.1; let r := J.val.2; let mid := l + (r - l) / 2
            let hpk : l ≤ mid := Nat.le_add_right l ((r - l) / 2)
            let hkr : mid ≤ r :=
              (Nat.add_le_add_left (Nat.div_le_self (r - l) 2) l).trans_eq
                (Nat.add_sub_of_le J.property.1)
            ALVV.IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r) ∧
            (mid - l ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ l mid 0 (estimate l mid)) ∧
            (r - mid ≤ 4 * ell → ALVV.IsRegionalLowerEnergyEstimate Φ mid r 0 (estimate mid r)) ∧
            ALVV.IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
              (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
                (4 * ell) hwidth l mid)
              (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
                (4 * ell) hwidth mid r)
              (estimate l mid) (estimate mid r) (estimate l r)) ∧
        let S0 := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          (4 * ell) hwidth 0 L
        let W0 := nativeFullIntervalSpace L q S0
        Submodule.IsCloseTo (3 / 200 : ℝ) W0 G ∧
          (∀ z ∈ W0, IsOpenMPS L q Bout (fun x ↦ z x)) ∧
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) rG
          0 < n ∧ Submodule.IsCloseTo rho W G ∧ Module.finrank ℂ S ≤ M ∧
          R ≤ W ∧ Module.finrank ℂ R = rG ∧
          Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
          ∀ z ∈ R, IsOpenMPS L q Bout (fun x ↦ z x) := by
  obtain ⟨Ctail, Cscale, Ktree, Kfinal, Cdeg, hCtail, hCscale, hKtree, hKfinal, hCdeg, hmain⟩ :=
    exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy
  refine ⟨Ctail, Cscale, Ktree, Kfinal, Cdeg, hCtail, hCscale, hKtree, hKfinal, hCdeg, ?_⟩
  intro q gamma hgamma
  obtain ⟨C, hC, hlogC, kPoly, hkPoly, hmain⟩ := hmain q gamma hgamma
  refine ⟨C, hC, hlogC, kPoly, hkPoly, ?_⟩
  intro L hL Φ h0 h1 mu nu H hH hmu hnu hmunu hgap beta G rG g m w v ell D s k M a tau Z0
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hbeta0 : 0 < beta := by dsimp only [beta]; positivity
  have hbeta1 : beta < 1 := by
    dsimp only [beta]; exact (div_lt_one (by positivity)).mpr (by nlinarith only [hLR])
  have hreg : ((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta := by
    dsimp only [beta]; rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith only [hLR])
  obtain ⟨⟨hell, hD4, hs2, hk1, hMle, _, _, _, hRegA0⟩, hrest1⟩ :=
    hmain L Φ h0 h1 mu nu hmu hnu hmunu hgap beta hbeta0 hbeta1
  obtain ⟨hDpoly, hSpoly, hMpoly⟩ := hRegA0 hreg
  with_reducible refine ⟨⟨hell, hD4, hs2, hk1, hMle, hDpoly, hSpoly, hMpoly⟩, ?_⟩
  intro u bref
  obtain ⟨Btree, hBtree, hlogBtree, hrest2⟩ := hrest1
  with_reducible refine ⟨Btree, hBtree, hlogBtree, ?_⟩
  intro Dref xiMax
  obtain ⟨hxiMax, hwidth, hq, N, F, hN, hacc⟩ := hrest2
  with_reducible refine ⟨hxiMax, hwidth, hq, N, F, hN, ?_⟩
  intro Dtree A c Kraw eta heta rho n epsilonFinal bfinal
  refine (hacc eta heta).elim fun Bfinal hB ↦ ?_
  with_reducible refine ⟨Bfinal, hB.1, hB.2.1, ?_⟩
  intro b Dcommon Nfinal xi
  have hacc2 := hB.2.2
  with_reducible refine ⟨hacc2.1, hacc2.2.1, hacc2.2.2.1, ?_⟩
  intro Good Bout
  have hacc3 := hacc2.2.2.2
  have hGood := hacc3.1
  have hP := ALVV.one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL
    hGood hacc3.2.1
  with_reducible exact
    ⟨hGood, hP.1, hP.2.2.1, hP.2.2.2, hacc3.2.2.2.2.1 hreg, hacc3.2.2.2.2.2⟩

end SampleOnceUnifiedOutput

section SampleOncePrintedStepCloseness

/-- **Literal printed final-refinement iteration count on the sample-once `D s²` tree.**
For any `delta ∈ (0, 1 / 2]` and any per-merge failure `beta ∈ (0, 1)`, running the literal
printed step count `n_printed = ⌊10 * ‖H‖ / gamma * Real.log (1 / delta)⌋₊` of
`I - ‖H‖⁻¹ • H` and collective trimming on the root of every successful sample-once tree reaches
`delta`-closeness (and `delta`-viability) to `G` with terminal dimension `≤ M ≤ D * s ^ 2`
and uniform polynomial all-span open-MPS bond `Bout` (in `Z_beta(delta)` unconditionally, and in
`Z(delta) = (L + 1) * (r + 1) * (1 + 1 / delta)` whenever `(L + 1)⁻¹ ^ 2 ≤ beta`), with universal
`C_deg * U₀ ^ 10 / g ^ 2` scaling on `log (max C 1)` and `k_poly`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, and proof of `t:alg1`,
lines 1809–1817. -/
theorem exists_physical_dg_sampleOnce_printed_step_closeness :
    ∃ Ctail Cscale Ktree Kfinal Cdeg : ℝ,
    21 ≤ Ctail ∧ 21 ≤ Cscale ∧ 0 < Ktree ∧ 0 < Kfinal ∧ 0 < Cdeg ∧
    ∀ (q : ℕ) (gamma : ℝ), 0 < gamma →
    ∃ C : ℝ, 0 < C ∧
      Real.log (max C 1) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∃ kPoly : ℕ, (kPoly : ℝ) ≤ Cdeg *
        (1 + Real.log (max q 50 : ℕ) + Real.log (1 / min gamma 1)) ^ 10 / (min gamma 1) ^ 2 ∧
    ∀ (L : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
      (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu : ℝ),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (Cscale * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ k ∧ M ≤ D * s ^ 2) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Btree : ℕ, 1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    let Dref := rG ^ 2 * Btree; let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (width : ℕ) (hwidth : 1 ≤ width), width ≤ 4 * ell →
      ∃ (N : LongIntervalIndex L width → ℕ)
        (F : ∀ J : LongIntervalIndex L width,
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Dtree := Dref * Nat.ceil (1 / a); let A := ‖H‖ - mu; let c := gamma / A
      let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 / 2 →
      let nPrinted := ⌊10 * ‖H‖ / gamma * Real.log (1 / delta)⌋₊
      let epsilonFinal := c ^ 2 * delta / 32768
      let bfinal := 16 + Real.log (1 / g) +
        Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
      ∃ Bfinal : ℕ, 1 ≤ Bfinal ∧ Real.log (Bfinal : ℝ) ≤
        Kfinal * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bfinal) ∧
      let b := rG ^ 2 * Bfinal; let Dcommon := max Dtree b
      let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * delta))
      let xi := 1 / (1000 * ((Dcommon * Nfinal : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
      0 < xi ∧ xi ≤ xiMax ∧
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      let Bout : ℕ := 1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2
      let Z := ((L : ℝ) + 1) * ((rG : ℝ) + 1) * (1 + 1 / delta)
      let Zbeta := Z * (2 + Real.sqrt (1 / beta))
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good ∧
        (Bout : ℝ) ≤ C * Zbeta ^ kPoly ∧
        (((L : ℝ) + 1)⁻¹ ^ 2 ≤ beta → (Bout : ℝ) ≤ C * Z ^ kPoly) ∧
      ∀ seed ∈ Good,
        let S0 := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth 0 L
        let S := fullIntervalFilterTrimIterate L q Kraw xi S0 nPrinted
        let W := nativeFullIntervalSpace L q S
        0 < nPrinted ∧ Submodule.IsCloseTo delta W G ∧
          Submodule.IsViable delta S (G.map (Entropy.regionTensorCoordinates q
            (interval L 0 L)).toLinearEquiv.toLinearMap) ∧
          Module.finrank ℂ S ≤ M ∧
          ∀ z ∈ W, IsOpenMPS L q Bout (fun x ↦ z x) := by
  classical
  obtain ⟨Ctail, Cscale, Ktree, hCtail, hCscale, hKtree, htree⟩ :=
    exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le
  obtain ⟨Kfinal, hKfinal, href⟩ := exists_physical_dg_isOpenMPS_reference_subspace
  obtain ⟨Cdeg, hCdeg, hpolyAll⟩ :=
    Real.exists_interleaved_single_base_output_polynomial_bound_with_constants
      Cscale Ktree Kfinal hCscale hKtree hKfinal
  refine ⟨Ctail, Cscale, Ktree, Kfinal, Cdeg, hCtail, hCscale, hKtree, hKfinal, hCdeg, ?_⟩
  intro q gamma hgamma
  obtain ⟨C, hC, hlogC, kPoly, hkPoly, hpoly⟩ := hpolyAll q gamma hgamma
  refine ⟨C, hC, hlogC, kPoly, hkPoly, ?_⟩
  intro L Φ h0 h1 mu nu H hH hmu hnu hmunu hgap beta hbeta hbeta1
    G rG g m w v ell D s k M a tau
  obtain ⟨hSc, Btree, hBtree, hlogBtree, _, _, _, hxiMax, hwidths⟩ :=
    htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap beta hbeta hbeta1
  rcases hSc with ⟨hell, hD4, hs2, hsUpper, hk1, hMle, ha, _, hlogD⟩
  replace hell : 21 ≤ ell := by with_reducible exact hell
  replace hD4 : 4 ≤ D := by with_reducible exact hD4
  replace hs2 : 2 ≤ s := by with_reducible exact hs2
  replace hk1 : 1 ≤ k := by with_reducible exact hk1
  replace hMle : M ≤ D * s ^ 2 := by with_reducible exact hMle
  replace ha : 0 < a := by with_reducible exact ha
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  obtain ⟨_, hA, hc, hc1, _⟩ :=
    physical_dg_normalized_ground_filter_spec Φ h0 mu nu gamma hgamma hmu hnu hmunu hgap
  have hgammaA : gamma ≤ ‖H‖ - mu := (div_le_one hA).mp hc1
  obtain ⟨hmu0, hAL⟩ := bondInteraction_norm_sub_mu_le Φ h0 h1 hmu
  obtain ⟨_, _, hBoutPoly⟩ :=
    hpoly L rG D s M (‖H‖ - mu) beta hrG hD4 hs2 hMle hgammaA hAL hbeta hbeta1
      (by with_reducible exact hlogD) (by with_reducible exact hsUpper)
  with_reducible refine ⟨⟨hell, hD4, hs2, hk1, hMle⟩, ?_⟩
  intro u bref
  with_reducible refine ⟨Btree, hBtree, hlogBtree, ?_⟩
  intro Dref xiMax
  with_reducible refine ⟨hxiMax, fun width hwidth hwidth4 ↦ ?_⟩
  obtain ⟨N, F, hN, hxiAll⟩ := by with_reducible exact hwidths width hwidth hwidth4
  with_reducible refine ⟨N, F, hN, ?_⟩
  intro Dtree A c Kraw delta hdelta0 hdeltaHalf nPrinted epsilonFinal bfinal
  have hDref : 1 ≤ Dref := Nat.mul_pos (pow_pos hrG 2) hBtree
  have hDtree : 1 ≤ Dtree := Nat.mul_pos hDref (Nat.one_le_ceil_iff.mpr (one_div_pos.mpr ha))
  have hD1 : 1 ≤ D := (by decide : 1 ≤ 4).trans hD4
  have heps0 : 0 < epsilonFinal := by dsimp only [epsilonFinal]; positivity
  have hc2 : c ^ 2 ≤ 1 := by change (gamma / A) ^ 2 ≤ 1; nlinarith only [hc, hc1]
  have heps1 : epsilonFinal ≤ 1 := by
    dsimp only [epsilonFinal]; nlinarith only [hc2, hdelta0, hdeltaHalf]
  have hepsBudget : epsilonFinal ≤ c ^ 2 * delta / 1024 := by
    dsimp only [epsilonFinal]; linarith only [mul_nonneg (sq_nonneg c) hdelta0.le]
  refine (href L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap epsilonFinal heps0
    heps1).elim fun Bfinal hB ↦ ?_
  have hBfinal := hB.1
  have hlogBfinal := hB.2.1
  refine Exists.elim hB.2.2 fun Ufinal hU ↦ ?_
  have hUG := hU.2.1
  have hGU := hU.2.2.1
  have hUMPS := hU.2.2.2
  with_reducible refine ⟨Bfinal, hBfinal, hlogBfinal, ?_⟩
  intro b Dcommon Nfinal xi
  have hrb : rG ≤ b := by
    have hsq : rG ≤ rG ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left rG hrG
    exact hsq.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (rG ^ 2) hBfinal)
  have hb1 : 1 ≤ b := hrG.trans hrb
  have hcdelta : c * delta ≤ (2 * delta) / 2 := by
    change (gamma / A) * delta ≤ (2 * delta) / 2; nlinarith only [hc1, hdelta0]
  have hR := Real.viable_refinement_radius_parameters (L := L) hrG hrb hDtree hD1
    (mul_pos hc hdelta0) hcdelta
  have hDN : 1 ≤ Dcommon * Nfinal := by with_reducible exact hR.2.1
  have hxi : 0 < xi := by with_reducible exact hR.2.2.1
  have hxiCoarse : xi ≤ 1 / (1000 * (Dtree : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
    with_reducible exact hR.2.2.2.1
  have hxiBudget : xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (b : ℝ) ^ 2) ≤ c * delta / 48 := by
    with_reducible exact hR.2.2.2.2.1
  have hxiTree : xi ≤ xiMax :=
    hxiCoarse.trans (Real.interleaved_single_base_tree_radius_le hDref ha)
  have hx := hxiAll xi hxi (by with_reducible exact hxiTree)
  have hprofile := hx.1
  with_reducible refine ⟨hxi, hxiTree, hprofile, ?_⟩
  intro Good Bout Z Zbeta
  have hrhoLeDelta : delta * gamma / (2 * A + delta * gamma) ≤ delta := by
    have hden : gamma ≤ 2 * A + delta * gamma := by nlinarith only [hgammaA, hgamma, hdelta0]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hden, hdelta0])
  have hBP0 := hBoutPoly Btree hBtree (by with_reducible exact hlogBtree) delta delta hdelta0
    (by with_reducible exact hrhoLeDelta) (by linarith only [hdeltaHalf]) Bfinal hBfinal
  have hBP := hBP0 (by with_reducible exact hlogBfinal)
  have hnSteps := printed_final_refinement_steps_ge ‖H‖ mu gamma delta
    hdelta0 hdeltaHalf hgamma hmu0 hgammaA
  have hnPos : 0 < nPrinted := hnSteps.1
  with_reducible refine ⟨hx.2.1, hx.2.2.1, hx.2.2.2, hBP.1, hBP.2, ?_⟩
  intro seed hseed S0 S W
  have hrootProfile := hprofile seed 0 L (Nat.zero_le L) le_rfl
  have hcloseRoot : Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) G :=
    (isViable_fullInterval_iff_isCloseTo S0 G).mp hseed.1
  have hrootDim : Module.finrank ℂ S0 ≤ M := by with_reducible exact hrootProfile.1
  have hxiBudget' : xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (b ^ 2 : ℕ)) ≤ c * delta / 48 := by
    simpa only [Nat.cast_pow] using hxiBudget
  have hW := physical_dg_filterTrimIterate_of_log_bound_isCloseTo Φ h0 mu nu
    gamma hgamma hmu hnu hmunu hgap b hb1 Ufinal epsilonFinal delta xi (3 / 200)
    heps0.le hdelta0 (by linarith only [hdeltaHalf]) hxi (by norm_num) (by norm_num)
    (by with_reducible exact hGU) (by with_reducible exact hUG)
    (by with_reducible exact hUMPS) hepsBudget hxiBudget' S0 hcloseRoot nPrinted hnPos hnSteps.2
  have hcloseW : Submodule.IsCloseTo delta W G := by with_reducible exact hW.1
  have hdimS : Module.finrank ℂ S ≤ Module.finrank ℂ S0 := by with_reducible exact hW.2.1
  refine (Nat.exists_eq_succ_of_ne_zero hnPos.ne').elim fun mStep hmStep ↦ ?_
  have hspan : IsIntervalSpanWithRankBound L q 0 L M xi S := by
    dsimp only [S]; rw [hmStep]
    exact isIntervalSpanWithRankBound_fullIntervalFilterTrimIterate_succ
      hxi Kraw S0 hrootDim mStep
  with_reducible refine ⟨hnPos, hcloseW, (isViable_fullInterval_iff_isCloseTo S G).mpr hcloseW,
    hdimS.trans hrootDim, fun z hz ↦
      isOpenMPS_of_mem_nativeFullIntervalSpace_of_trimming_rank_bound hDN hspan hz⟩

end SampleOncePrintedStepCloseness

end TNLean.MPS.AreaLaw
