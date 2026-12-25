/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.ManyBody.Hamiltonian.Martingale.DifferenceProjections
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
import QICLean.ManyBody.Hamiltonian.Martingale.NachtergaeleFullRangeEstimate
import QICLean.Spectral.Gap.EuclideanFiberwiseGap
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesMartingale
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesZeroParameters
import QICLean.Analysis.Projection.CommutingProjectionProduct
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.IsometricConjugationGap

/-!
# General Multi-Species PVBS Open-Chain Uniform Spectral Gap and Phase-Diagram Dichotomy

This module completes the proof of Bachmann and Nachtergaele's open-chain uniform spectral gap
theorem and complete open-chain phase-diagram dichotomy for the general `n`-species PVBS model
(arXiv:1112.4097; arXiv:1212.3718 / Comm. Math. Phys. 329 (2014), Theorem 3.1):

1. **Nonzero noncritical parameters** (`exists_pos_isGapped_pvbsMultiOpen_of_ne_zero`): applying
   Nachtergaele's full-range martingale criterion directly to the nearest-neighbour open-chain
   filtration (`pvbsMultiOpenNestedProjections`), using the uniform active-volume C3 bound from
   `PVBSMultiSpeciesMartingale`, establishes a uniform positive multi-particle spectral gap for
   all chain lengths `N ≥ 2`, all `n : ℕ`, all admissible exchange phases `η`, and all
   `q : Fin n → ℂ` satisfying `∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1`.
2. **Arbitrary noncritical parameters including zeros** (`exists_pos_isGapped_pvbsMultiOpen`):
   zero-parameter species never hop (`MPSTensor.pvbsLocalStep_of_right_zero`,
   `pvbsLocalStep_of_left_zero`). An eigenvector restricts to eigenvectors of the nonzero-parameter
   chains on `N` and `N - 1` sites. If all restrictions vanish, it is supported on configurations
   with a zero-parameter species to the right of the first site, whose energy is at least `1`.
3. **Complete open-chain phase-diagram dichotomy** (`exists_pos_isGapped_pvbsMultiOpen_iff`,
   `exists_pos_eventual_isGapped_pvbsMultiOpen_iff`): combining (2) with the single-species
   critical gaplessness theorem (`not_exists_pos_uniform_gap_pvbsMultiOpen_of_exists_norm_eq_one`)
   proves that `pvbsMultiOpenInteraction q η N` has a uniform positive multi-particle spectral gap
   if and only if `∀ i : Fin n, ‖q i‖ ≠ 1`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Theorem 3.1.
- B. Nachtergaele, "The Spectral Gap for Some Spin Chains with Discrete Symmetry Breaking",
  Comm. Math. Phys. 175, 565-606 (1996), arXiv:cond-mat/9410110, Theorem 2.1(i).
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)

open scoped PVBS

variable {n : ℕ}

/-! ### Section 1: Fixed-ambient filtration and interval conjugacy -/

private theorem posSemidef_pvbsMultiOpenInteraction_restrict (q : Fin n → ℂ)
    (η : Fin n → Fin n → ℂ) (N : ℕ) (P : Fin (N + 1 - 2) → Prop) [DecidablePred P] :
    ((Hopen q η N).restrict P).hamiltonian.PosSemidef := by
  have h : (0 : Matrix (Cfg (n + 1) N) (Cfg (n + 1) N) ℂ) ≤
      ((Hopen q η N).restrict P).hamiltonian := by
    rw [Interaction.hamiltonian_restrict, Interaction.partialHamiltonian]
    exact Finset.sum_nonneg fun k _ =>
      (posSemidef_pvbsMultiOpenInteraction_term q η N k).nonneg
  exact Matrix.nonneg_iff_posSemidef.mp h

/-- Restricting to a condition that every bond satisfies keeps the whole Hamiltonian. -/
private theorem pvbsMultiOpen_restrict_eq_of_forall (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {N : ℕ} {P : Fin (N + 1 - 2) → Prop} [DecidablePred P] (h : ∀ i, P i) :
    ((Hopen q η N).restrict P).hamiltonian = (Hopen q η N).hamiltonian := by
  rw [Interaction.hamiltonian_restrict, Interaction.partialHamiltonian,
    LocalInteraction.hamiltonian, Finset.filter_true_of_mem fun i _ => h i]

/-- Restricting to a condition that no bond satisfies gives zero. -/
private theorem pvbsMultiOpen_restrict_eq_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {N : ℕ} {P : Fin (N + 1 - 2) → Prop} [DecidablePred P] (h : ∀ i, ¬P i) :
    ((Hopen q η N).restrict P).hamiltonian = 0 := by
  rw [Interaction.hamiltonian_restrict, Interaction.partialHamiltonian,
    Finset.filter_false_of_mem fun i _ => h i, Finset.sum_empty]

private theorem posSemidef_pvbsMultiOpenInteraction_hamiltonian (q : Fin n → ℂ)
    (η : Fin n → Fin n → ℂ) (N : ℕ) : (Hopen q η N).hamiltonian.PosSemidef :=
  Interaction.posSemidef_hamiltonian_chainTranslates (posSemidef_pvbsMultiLocalMatrix q η) N

private theorem commute_pvbsMultiOpenInteraction_term_of_add_le (q : Fin n → ℂ)
    (η : Fin n → Fin n → ℂ) {N : ℕ} {i j : Fin (N + 1 - 2)} (hij : i.val + 2 ≤ j.val) :
    Commute ((Hopen q η N).term i) ((Hopen q η N).term j) := by
  refine ManyBody.commute_placeAlong_of_disjoint (X := fun _ => Fin (n + 1)) _
    (Finset.disjoint_left.mpr fun k hki hkj => ?_) _ _
  rw [ManyBody.map_chainWindow, ManyBody.mem_interval] at hki hkj
  omega

/-- The all-vacuum configuration always belongs to the zero-energy ground space of the open-chain
`n`-species PVBS Hamiltonian, for every parameter vector `q`, every exchange phase `η`, and every
chain length `N`. -/
theorem groundSpace_pvbsMultiOpenInteraction_ne_bot (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (N : ℕ) :
    ManyBody.groundSpace (Hopen q η N).hamiltonian 0 ≠ ⊥ := by
  let vac : MSpace n N := EuclideanSpace.single (fun _ : Fin N => (0 : Fin (n + 1))) (1 : ℂ)
  have hvac_ne : vac ≠ 0 := by
    intro h; have := congrArg (fun u : MSpace n N => u (fun _ => 0)) h
    simp [vac] at this
  have hvac_mem : vac ∈ ManyBody.groundSpace (Hopen q η N).hamiltonian 0 := by
    simp only [ManyBody.groundSpace, Module.End.mem_eigenspace_iff, Complex.ofReal_zero, zero_smul]
    change vac ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian)
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff
      (posSemidef_pvbsMultiOpenInteraction_term q η N)]
    intro k
    have hN : 2 ≤ N := by have := k.isLt; omega
    ext σ
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN, PiLp.zero_apply]
    by_cases hσ : σ = fun _ => 0
    · subst hσ; simp [pvbsLocalStep]
    · have hsw : σ ∘ Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩ ≠ fun _ => 0 :=
        fun h => hσ (funext fun x => by
          have hx := congrFun h (Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩ x)
          have hinv : Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩
              (Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩ x) = x := by
            rw [← Equiv.symm_swap]; exact (Equiv.swap _ _).symm_apply_apply x
          rwa [Function.comp_apply, hinv] at hx)
      have hv1 : vac σ = 0 := by simp [vac, EuclideanSpace.single, Ne.symm hσ]
      have hv2 : vac (σ ∘ Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩) = 0 := by
        simp [vac, EuclideanSpace.single, Ne.symm hsw]
      rw [hv1, hv2]; simp [pvbsLocalStep]
  exact fun h => hvac_ne (by simpa [h] using hvac_mem)

/-- Prefix ground-space projection `G_m` onto `ker H_{[0, m)}` inside `MSpace n N`. -/
def pvbsMultiOpenPrefixProj (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N m : ℕ) :
    MSpace n N →ₗ[ℂ] MSpace n N :=
  (ker (toEuclideanLin
    ((Hopen q η N).restrict fun i => i.val + 2 ≤ m).hamiltonian)).starProjection.toLinearMap

/-- Local interval ground-space projection `Q_m` onto `ker H_{[m - l, m + 1)}` inside
`MSpace n N`. -/
def pvbsMultiOpenIntervalProj (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (l N m : ℕ) :
    MSpace n N →ₗ[ℂ] MSpace n N :=
  (ker (toEuclideanLin ((Hopen q η N).restrict
    fun i => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1).hamiltonian)).starProjection.toLinearMap

/-- Nested family of prefix ground-space projections for the open-chain `n`-species PVBS
Hamiltonian on `N` sites. -/
def pvbsMultiOpenNestedProjections (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ) :
    FrustrationFree.NestedGroundProjections (E := MSpace n N) where
  projection := pvbsMultiOpenPrefixProj q η N
  isSymmetricProjection _ := Submodule.isSymmetricProjection_starProjection _
  antitone_range := fun m₁ m₂ hle => by
    simp only [pvbsMultiOpenPrefixProj, Submodule.range_starProjection]
    intro v hv
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
      (posSemidef_pvbsMultiOpenInteraction_term q η N)] at hv ⊢
    exact fun i hi => hv i (by omega)

private def pvbsIntervalSplitEquiv (a W b : ℕ) :
    Cfg (n + 1) (a + W + b) ≃ Cfg (n + 1) W × (Cfg (n + 1) a × Cfg (n + 1) b) :=
  (Fin.appendEquiv (a + W) b).symm.trans <|
    (Equiv.prodCongr (Fin.appendEquiv a W).symm (Equiv.refl _)).trans
      { toFun := fun p => (p.1.2, (p.1.1, p.2))
        invFun := fun p => ((p.2.1, p.1), p.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }

private def pvbsIntervalSplitIsometry (a W b : ℕ) :
    MSpace n (a + W + b) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Cfg (n + 1) W × (Cfg (n + 1) a × Cfg (n + 1) b)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pvbsIntervalSplitEquiv (n := n) a W b)

private theorem toEuclideanLin_pvbsMultiOpen_restrict_conj_intervalSplit (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) (a W b : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ k, P k → a ≤ k ∧ k + 2 ≤ a + W) :
    (pvbsIntervalSplitIsometry (n := n) a W b).toLinearEquiv.conj
        (toEuclideanLin ((Hopen q η (a + W + b)).restrict fun i => P i.val).hamiltonian) =
      (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) a × Cfg (n + 1) b)
        (toEuclideanLin ((Hopen q η W).restrict
          fun j => P (a + j.val)).hamiltonian).toContinuousLinearMap).toLinearMap := by
  let U := pvbsIntervalSplitIsometry (n := n) a W b
  have hterm (j : Fin (W + 1 - 2)) :
      U.toLinearEquiv.conj (toEuclideanLin ((Hopen q η (a + W + b)).term ⟨a + j.val, by omega⟩)) =
        (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) a × Cfg (n + 1) b)
          (toEuclideanLin ((Hopen q η W).term j)).toContinuousLinearMap).toLinearMap := by
    have hW : 2 ≤ W := by have := j.isLt; omega
    have hN : 2 ≤ a + W + b := by omega
    apply LinearMap.ext; intro x; apply PiLp.ext; rintro ⟨w, u, s⟩
    change toEuclideanLin ((Hopen q η (a + W + b)).term ⟨a + j.val, by omega⟩) (U.symm x)
        (Fin.append (Fin.append u w) s) =
      toEuclideanLin ((Hopen q η W).term j) (ContinuousLinearMap.rightFiber x (u, s)) w
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN,
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hW]
    have hpos (t : Fin W) : Fin.append (Fin.append u w) s ⟨a + t.val, by omega⟩ = w t := by
      have h1 : (⟨a + t.val, by omega⟩ : Fin (a + W + b)) = Fin.castAdd b (Fin.natAdd a t) :=
        Fin.ext (by simp)
      rw [h1, Fin.append_left, Fin.append_right]
    have hsw : Fin.append (Fin.append u w) s ∘
          Equiv.swap (⟨a + j.val, by omega⟩ : Fin (a + W + b)) ⟨a + j.val + 1, by omega⟩ =
        Fin.append (Fin.append u
          (w ∘ Equiv.swap (⟨j.val, by omega⟩ : Fin W) ⟨j.val + 1, by omega⟩)) s := by
      have hi1 : (⟨a + j.val, by omega⟩ : Fin (a + W + b)) =
          Fin.castAdd b (Fin.natAdd a ⟨j.val, by omega⟩) := Fin.ext (by simp)
      have hi2 : (⟨a + j.val + 1, by omega⟩ : Fin (a + W + b)) =
          Fin.castAdd b (Fin.natAdd a ⟨j.val + 1, by omega⟩) := Fin.ext (by simp; omega)
      have hinj : Function.Injective (fun t : Fin W => Fin.castAdd b (Fin.natAdd a t)) :=
        (Fin.castAdd_injective (a + W) b).comp (Fin.natAdd_injective W a)
      funext y; refine Fin.addCases (fun y1 => ?_) (fun y2 => ?_) y
      · refine Fin.addCases (fun y1a => ?_) (fun y1w => ?_) y1
        · simp only [Function.comp_apply, Fin.append_left]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left, Fin.append_left]
        · simp only [Function.comp_apply, Fin.append_left, Fin.append_right, Equiv.swap_apply_def]
          rw [hi1, hi2]
          by_cases h1 : y1w = ⟨j.val, by omega⟩
          · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, Fin.append_left, Fin.append_right]
          · by_cases h2 : y1w = ⟨j.val + 1, by omega⟩
            · subst h2
              rw [ite_eq_right (hinj.ne h1), ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl,
                Fin.append_left, Fin.append_right]
            · rw [ite_eq_right (hinj.ne h1), ite_eq_right (hinj.ne h2), ite_eq_right h1,
                ite_eq_right h2, Fin.append_left, Fin.append_right]
      · simp only [Function.comp_apply, Fin.append_right]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)), Fin.append_right]
    have hUeval (w' : Cfg (n + 1) W) :
        U.symm x (Fin.append (Fin.append u w') s) = x (w', (u, s)) := by
      change U.symm x ((pvbsIntervalSplitEquiv (n := n) a W b).symm (w', (u, s))) = x (w', (u, s))
      simp only [U, pvbsIntervalSplitIsometry, LinearIsometryEquiv.piLpCongrLeft_symm,
        LinearIsometryEquiv.piLpCongrLeft_apply, ← Equiv.piCongrLeft'_symm,
        Equiv.piCongrLeft'_symm_apply_apply]
    have hp0 := hpos ⟨j.val, by omega⟩
    have hp1 : Fin.append (Fin.append u w) s ⟨a + j.val + 1, by omega⟩ = w ⟨j.val + 1, by omega⟩ :=
      by convert hpos ⟨j.val + 1, by omega⟩ using 2
    rw [hp0, hp1, hsw, hUeval, hUeval]; rfl
  rw [Interaction.hamiltonian_restrict, Interaction.hamiltonian_restrict,
    Interaction.partialHamiltonian, Interaction.partialHamiltonian,
    map_sum, map_sum, map_sum,
    show (∑ x ∈ univ.filter fun j : Fin (W + 1 - 2) => P (a + j.val),
        toEuclideanLin ((Hopen q η W).term x)).toContinuousLinearMap =
      ∑ x ∈ univ.filter fun j : Fin (W + 1 - 2) => P (a + j.val),
        (toEuclideanLin ((Hopen q η W).term x)).toContinuousLinearMap from
      map_sum LinearMap.toContinuousLinearMap _ _,
    ContinuousLinearMap.rightFiberwiseMap_sum, ContinuousLinearMap.toLinearMap_sum]
  symm
  refine Finset.sum_bij (fun j _ => (⟨a + j.val, by omega⟩ : Fin (a + W + b + 1 - 2)))
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun j₁ _ j₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    (fun i hi => by
      have hPi := hP i.val (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      simpa [show a + (i.val - a) = i.val by omega] using (Finset.mem_filter.mp hi).2)
    (fun j _ => (hterm j).symm)

private def pvbsIntervalSplitIsometryOfEq {N a W b : ℕ} (hN : a + W + b = N) :
    MSpace n N ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cfg (n + 1) W × (Cfg (n + 1) a × Cfg (n + 1) b)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finCongr hN.symm) (Equiv.refl _))).trans
    (pvbsIntervalSplitIsometry (n := n) a W b)

private theorem toEuclideanLin_pvbsMultiOpen_restrict_conj_intervalSplitOfEq (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N a W b : ℕ} (hN : a + W + b = N)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ k, P k → a ≤ k ∧ k + 2 ≤ a + W) :
    (pvbsIntervalSplitIsometryOfEq (n := n) hN).toLinearEquiv.conj
        (toEuclideanLin ((Hopen q η N).restrict fun i => P i.val).hamiltonian) =
      (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) a × Cfg (n + 1) b)
        (toEuclideanLin ((Hopen q η W).restrict
          fun j => P (a + j.val)).hamiltonian).toContinuousLinearMap).toLinearMap := by
  subst hN
  have hEq : pvbsIntervalSplitIsometryOfEq (n := n) rfl = pvbsIntervalSplitIsometry a W b := by
    ext v p; rfl
  rw [hEq]
  exact toEuclideanLin_pvbsMultiOpen_restrict_conj_intervalSplit q hη a W b P hP

private theorem kerProj_pvbsMultiOpen_restrict_conj_rightSpectator (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N W r : ℕ} (hN : 0 + W + r = N)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ k, P k → k + 2 ≤ W) (hPQ : ∀ k, k + 2 ≤ W → (P k ↔ Q k)) :
    (pvbsIntervalSplitIsometryOfEq (n := n) hN).toLinearEquiv.conj
        (ker (toEuclideanLin ((Hopen q η N).restrict
          fun i => P i.val).hamiltonian)).starProjection.toLinearMap =
      (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
        (ker (toEuclideanLin ((Hopen q η W).restrict
          fun j => Q j.val).hamiltonian)).starProjection).toLinearMap := by
  have hH := toEuclideanLin_pvbsMultiOpen_restrict_conj_intervalSplitOfEq q hη hN P
    (fun k hk => ⟨Nat.zero_le k, by simpa using hP k hk⟩)
  simp only [Nat.zero_add] at hH
  have hHQ : ((Hopen q η W).restrict fun j => P j.val).hamiltonian =
      ((Hopen q η W).restrict fun j => Q j.val).hamiltonian := by
    rw [Interaction.hamiltonian_restrict, Interaction.hamiltonian_restrict,
      Interaction.partialHamiltonian, Interaction.partialHamiltonian]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hPQ j.val (by have := j.isLt; omega)
  rw [hHQ] at hH
  have hconj : (pvbsIntervalSplitIsometryOfEq (n := n) hN).toLinearEquiv.toLinearMap.comp
      ((toEuclideanLin ((Hopen q η N).restrict fun i => P i.val).hamiltonian).comp
        (pvbsIntervalSplitIsometryOfEq (n := n) hN).symm.toLinearEquiv.toLinearMap) =
      (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
        (toEuclideanLin ((Hopen q η W).restrict
          fun j => Q j.val).hamiltonian).toContinuousLinearMap).toLinearMap :=
    LinearMap.ext fun x => congrArg (fun f => f x) hH
  have hProj :=
    (pvbsIntervalSplitIsometryOfEq (n := n) hN).conj_starProjection_ker_of_conj _ _ hconj
  rw [ContinuousLinearMap.ker_starProjection_rightFiberwiseMap] at hProj
  exact LinearMap.ext fun x => congrArg (fun f => f x) hProj

private theorem norm_toContinuousLinearMap_le_of_conj_rightFiberwiseMap
    {ι₁ ι₂ S : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype S]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι₂ × S))
    (f : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₁)
    (A : EuclideanSpace ℂ ι₂ →L[ℂ] EuclideanSpace ℂ ι₂)
    (h : U.toLinearEquiv.conj f =
      (ContinuousLinearMap.rightFiberwiseMap (S := S) A).toLinearMap) :
    ‖LinearMap.toContinuousLinearMap f‖ ≤ ‖A‖ := by
  have hclm : U.toLinearIsometry.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap f).comp U.symm.toLinearIsometry.toContinuousLinearMap) =
      ContinuousLinearMap.rightFiberwiseMap (S := S) A :=
    ContinuousLinearMap.ext fun x => congrArg (fun g => g x) h
  rw [← ContinuousLinearMap.norm_conj_linearIsometryEquiv U, hclm]
  exact ContinuousLinearMap.norm_rightFiberwiseMap_le A

/-! ### Section 2: Uniform open-chain spectral gap for nonzero noncritical parameters -/

/-- If `T` dominates `γ` times the orthogonal projection onto `(ker T)ᗮ`, its quadratic form
dominates `γ` times the squared distance to the kernel. -/
private theorem mul_norm_sq_sub_starProjection_ker_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} {γ : ℝ}
    (h : (γ : ℂ) • (ker T)ᗮ.starProjection.toLinearMap ≤ T) (x : E) :
    γ * ‖((LinearMap.id : E →ₗ[ℂ] E) - (ker T).starProjection.toLinearMap) x‖ ^ 2 ≤
      (⟪T x, x⟫_ℂ).re := by
  have hpos := h.re_inner_nonneg_left x
  have hx : (ker T)ᗮ.starProjection x =
      ((LinearMap.id : E →ₗ[ℂ] E) - (ker T).starProjection.toLinearMap) x := by
    simp [Submodule.starProjection_orthogonal]
  have hnorm : (⟪(ker T)ᗮ.starProjection x, x⟫_ℂ).re = ‖(ker T)ᗮ.starProjection x‖ ^ 2 :=
    (ker T)ᗮ.re_inner_starProjection_eq_normSq (𝕜 := ℂ) x
  rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, inner_smul_left,
    ContinuousLinearMap.coe_coe, Complex.conj_ofReal, RCLike.re_to_complex, Complex.sub_re,
    Complex.re_ofReal_mul, hnorm, hx] at hpos
  exact sub_nonneg.mp hpos

private theorem projection_succ_comp_martingaleDifference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (G : FrustrationFree.NestedGroundProjections (E := E)) (m : ℕ) :
    (G.projection (m + 1)).comp (G.martingaleDifference m) = 0 := by
  have hsym := G.isSymmetricProjection (m + 1)
  have h1 : (G.projection (m + 1)).comp (G.projection m) = G.projection (m + 1) := by
    refine LinearMap.ext fun y => ext_inner_left ℂ fun z => ?_
    obtain ⟨w, hw⟩ := G.antitone_range (Nat.le_succ m) ⟨z, rfl⟩
    have hidem : G.projection m (G.projection m w) = G.projection m w :=
      congrArg (fun f : E →ₗ[ℂ] E => f w) (G.isSymmetricProjection m).isIdempotentElem.eq
    rw [LinearMap.comp_apply, ← hsym.isSymmetric, ← (G.isSymmetricProjection m).isSymmetric,
      ← hw, hidem, hw, hsym.isSymmetric]
  rw [FrustrationFree.NestedGroundProjections.martingaleDifference, LinearMap.comp_sub, h1,
    show (G.projection (m + 1)).comp (G.projection (m + 1)) = G.projection (m + 1) from
      hsym.isIdempotentElem.eq, sub_self]

private theorem norm_toContinuousLinearMap_comp_le_of_comp_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {f g : E →ₗ[ℂ] E}
    (h : f.comp g = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖f.toContinuousLinearMap.comp g.toContinuousLinearMap‖ ≤ ε := by
  have h0 : f.toContinuousLinearMap.comp g.toContinuousLinearMap = 0 :=
    ContinuousLinearMap.ext fun y => congrArg (fun u => u y) h
  rw [h0, norm_zero]; exact hε

/-- The quadratic forms of the window Hamiltonians on the bonds `m - l ≤ i ≤ m - 1`, summed over
`m < N`, are nonnegative and at most `l` times the quadratic form of the open-chain Hamiltonian,
because every bond lies in at most `l` windows. -/
private theorem sum_re_inner_window_hamiltonian_le (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (l N : ℕ) (x : MSpace n N) :
    0 ≤ ∑ m ∈ Finset.range N, (⟪toEuclideanLin ((Hopen q η N).restrict fun i =>
        m - l ≤ i.val ∧ i.val + 2 ≤ m + 1).hamiltonian x, x⟫_ℂ).re ∧
    (∑ m ∈ Finset.range N, (⟪toEuclideanLin ((Hopen q η N).restrict fun i =>
        m - l ≤ i.val ∧ i.val + 2 ≤ m + 1).hamiltonian x, x⟫_ℂ).re) ≤
      (l : ℝ) * (⟪toEuclideanLin (Hopen q η N).hamiltonian x, x⟫_ℂ).re := by
  have hterm_nn (i : Fin (N + 1 - 2)) :
      0 ≤ (⟪toEuclideanLin ((Hopen q η N).term i) x, x⟫_ℂ).re :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_pvbsMultiOpenInteraction_term q η N i)).re_inner_nonneg_left x
  have hloc_eq (m : ℕ) : (⟪toEuclideanLin ((Hopen q η N).restrict fun i =>
      m - l ≤ i.val ∧ i.val + 2 ≤ m + 1).hamiltonian x, x⟫_ℂ).re =
      ∑ i ∈ univ.filter (fun i : Fin (N + 1 - 2) => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1),
        (⟪toEuclideanLin ((Hopen q η N).term i) x, x⟫_ℂ).re := by
    simp only [Interaction.hamiltonian_restrict, Interaction.partialHamiltonian, map_sum,
      LinearMap.sum_apply, sum_inner, Complex.re_sum]
  have hH_eq : (⟪toEuclideanLin (Hopen q η N).hamiltonian x, x⟫_ℂ).re =
      ∑ i : Fin (N + 1 - 2), (⟪toEuclideanLin ((Hopen q η N).term i) x, x⟫_ℂ).re := by
    simp only [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, sum_inner,
      Complex.re_sum]
  refine ⟨Finset.sum_nonneg fun m _ => by
      rw [hloc_eq]; exact Finset.sum_nonneg fun i _ => hterm_nn i, ?_⟩
  simp_rw [hloc_eq, Finset.sum_filter]
  rw [Finset.sum_comm, hH_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hterm_nn i)
  have hsub : (Finset.range N).filter (fun m => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1) ⊆
      Finset.Icc (i.val + 1) (i.val + l) := fun m hm => by
    have hm' := (Finset.mem_filter.mp hm).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : ((Finset.range N).filter (fun m => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1)).card ≤ l :=
    (Finset.card_le_card hsub).trans (by simp)
  exact_mod_cast hcard

/-- **Uniform open-chain multi-particle spectral gap for nonzero noncritical parameters.**
For every `n : ℕ`, every admissible exchange phase `η`, and every `q : Fin n → ℂ` with
`∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1`, there exists `γ > 0` such that `pvbsMultiOpenInteraction q η N` is
gapped above `0` with gap `γ` for every chain length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1212.3718 (CMP 2014), Theorem 3.1. -/
theorem exists_pos_isGapped_pvbsMultiOpen_of_ne_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N → ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ := by
  obtain ⟨l, ε, hl1, hε0, hεlt, hC3active⟩ := exists_pvbsMulti_martingale_overlap hq0 hq1 hη
  have hfinGap (W : ℕ) : ∃ κ : ℝ, 0 < κ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (Hopen q η W).hamiltonian) μ →
        μ = 0 ∨ (κ : ℂ) ≤ μ :=
    ManyBody.exists_pos_forall_hasEigenvalue (posSemidef_pvbsMultiOpenInteraction_hamiltonian q η W)
  choose κ hκpos hκgap using hfinGap
  let S_win : Finset ℕ := Finset.Icc 2 (l + 1)
  have hS_ne : S_win.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let γ_loc : ℝ := S_win.inf' hS_ne κ
  have hγ_loc_pos : 0 < γ_loc := (Finset.lt_inf'_iff hS_ne).mpr fun W _ => hκpos W
  have hγ_loc_le : ∀ W ∈ S_win, γ_loc ≤ κ W := fun W hW => Finset.inf'_le κ hW
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  let gap : ℝ := (γ_loc / (l : ℝ)) * (1 - ε * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2
  have hsqrt_pos : 0 < Real.sqrt ((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hgap_pos : 0 < gap := by
    have h1 : 0 < 1 - ε * Real.sqrt ((l + 1 : ℕ) : ℝ) :=
      sub_pos.mpr ((lt_div_iff₀ hsqrt_pos).mp hεlt)
    dsimp [gap]; positivity
  refine ⟨gap, hgap_pos, fun {N} hN => ?_⟩
  rw [ManyBody.isGapped_zero_iff]
  refine ⟨groundSpace_pvbsMultiOpenInteraction_ne_bot q hη N, ?_⟩
  let G := pvbsMultiOpenNestedProjections q η N
  let localH (m : ℕ) : MSpace n N →ₗ[ℂ] MSpace n N :=
    toEuclideanLin ((Hopen q η N).restrict fun i => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1).hamiltonian
  let Q (m : ℕ) : MSpace n N →ₗ[ℂ] MSpace n N := pvbsMultiOpenIntervalProj q η l N m
  have hzero : G.projection 0 = LinearMap.id := by
    have hker : ker (toEuclideanLin ((Hopen q η N).restrict fun i => i.val + 2 ≤ 0).hamiltonian) =
        ⊤ := by
      rw [pvbsMultiOpen_restrict_eq_zero q η fun i => by omega, map_zero, LinearMap.ker_zero]
    refine LinearMap.ext fun x => ?_
    simp only [G, pvbsMultiOpenNestedProjections, pvbsMultiOpenPrefixProj, LinearMap.id_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (by rw [hker]; trivial)
  have hground :
      LinearMap.range (G.projection N) = ker (toEuclideanLin (Hopen q η N).hamiltonian) := by
    simp only [G, pvbsMultiOpenNestedProjections, pvbsMultiOpenPrefixProj,
      Submodule.range_starProjection]
    rw [pvbsMultiOpen_restrict_eq_of_forall q η fun i => by omega]
  have hQ : ∀ m ∈ Finset.range N, (Q m).IsSymmetricProjection := fun _ _ =>
    Submodule.isSymmetricProjection_starProjection _
  have hcomm : ∀ k ∈ Finset.range N, ∀ m, m < k - l ∨ k < m →
      (G.martingaleDifference m).comp (Q k) = (Q k).comp (G.martingaleDifference m) := by
    have hpref_comm_le (p k : ℕ) (hpk : p ≤ k - l) :
        (G.projection p).comp (Q k) = (Q k).comp (G.projection p) := by
      apply LinearMap.IsSymmetric.kernelProjection_commute_of_commute
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (posSemidef_pvbsMultiOpenInteraction_restrict q η N _)).isSymmetric
      rw [← Matrix.toEuclideanLin_mul, ← Matrix.toEuclideanLin_mul]
      exact congrArg _ (Interaction.commute_hamiltonian_restrict _ _ fun i j hi hj =>
        commute_pvbsMultiOpenInteraction_term_of_add_le q η (by omega)).eq
    have hpref_comm_gt (p k : ℕ) (hkp : k < p) :
        (G.projection p).comp (Q k) = (Q k).comp (G.projection p) := by
      refine Submodule.starProjection_commute_of_le fun v hv => ?_
      rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
        (posSemidef_pvbsMultiOpenInteraction_term q η N)] at hv ⊢
      exact fun i hi => hv i (by omega)
    intro k _ m hout
    simp only [FrustrationFree.NestedGroundProjections.martingaleDifference,
      LinearMap.sub_comp, LinearMap.comp_sub]
    rcases hout with hlt | hgt
    · rw [hpref_comm_le m k (by omega), hpref_comm_le (m + 1) k (by omega)]
    · rw [hpref_comm_gt m k hgt, hpref_comm_gt (m + 1) k (by omega)]
  have hC1 : ∀ x : MSpace n N,
      0 ≤ ∑ m ∈ Finset.range N, (⟪localH m x, x⟫_ℂ).re ∧
      (∑ m ∈ Finset.range N, (⟪localH m x, x⟫_ℂ).re) ≤
        (l : ℝ) * (⟪toEuclideanLin (Hopen q η N).hamiltonian x, x⟫_ℂ).re :=
    sum_re_inner_window_hamiltonian_le q η l N
  have hC2 : ∀ m ∈ Finset.range N, ∀ x : MSpace n N,
      γ_loc * ‖((LinearMap.id : MSpace n N →ₗ[ℂ] MSpace n N) - Q m) x‖ ^ 2 ≤
        (⟪localH m x, x⟫_ℂ).re := by
    intro m hm x
    have hmN : m < N := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      have hloc0 : localH 0 = 0 := by
        simp only [localH]
        rw [pvbsMultiOpen_restrict_eq_zero q η fun i => by omega, map_zero]
      have hQ0 : Q 0 x = x :=
        Submodule.starProjection_eq_self_iff.mpr (by
          change x ∈ ker (localH 0); rw [hloc0]; trivial)
      simp [hloc0, hQ0]
    · let a := m - l; let W := m + 1 - a; let b := N - (a + W)
      have hW_mem : W ∈ S_win := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hN_eq : a + W + b = N := by omega
      let U := pvbsIntervalSplitIsometryOfEq (n := n) hN_eq
      have hH_loc_le :
          (γ_loc : ℂ) •
              (ker (toEuclideanLin (Hopen q η W).hamiltonian))ᗮ.starProjection.toLinearMap ≤
            toEuclideanLin (Hopen q η W).hamiltonian :=
        LinearMap.IsPositive.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue
          (Matrix.isPositive_toEuclideanLin_iff.mpr
            (posSemidef_pvbsMultiOpenInteraction_hamiltonian q η W))
          (ManyBody.forall_hasEigenvalue_mono (hγ_loc_le W hW_mem) (hκgap W))
      have hConj : U.toLinearEquiv.conj (localH m) =
          (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) a × Cfg (n + 1) b)
            (toEuclideanLin (Hopen q η W).hamiltonian).toContinuousLinearMap).toLinearMap := by
        have hPred : (fun i : Fin (N + 1 - 2) => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1) =
            fun i => a ≤ i.val ∧ i.val + 2 ≤ a + W := by
          funext i; exact propext (by dsimp [a, W]; omega)
        have hRestr :
            ((Hopen q η W).restrict fun j => a ≤ a + j.val ∧ a + j.val + 2 ≤ a + W).hamiltonian =
            (Hopen q η W).hamiltonian :=
          pvbsMultiOpen_restrict_eq_of_forall q η fun j => by omega
        simpa only [localH, hPred, hRestr] using
          toEuclideanLin_pvbsMultiOpen_restrict_conj_intervalSplitOfEq q hη hN_eq
            (fun k => a ≤ k ∧ k + 2 ≤ a + W) (fun _ h => h)
      have hOp : (γ_loc : ℂ) • (ker (localH m))ᗮ.starProjection.toLinearMap ≤ localH m :=
        ContinuousLinearMap.smul_orthogonal_ker_projection_le_of_conj_rightFiberwiseMap U
          (localH m) (toEuclideanLin (Hopen q η W).hamiltonian) hConj hH_loc_le
      exact mul_norm_sq_sub_starProjection_ker_le hOp x
  have hC3 : ∀ m ∈ Finset.range N,
      ‖(Q m).toContinuousLinearMap.comp (G.martingaleDifference m).toContinuousLinearMap‖ ≤ ε := by
    intro m hm
    have hmN : m < N := Finset.mem_range.mp hm
    by_cases hml : m ≤ l
    · have hzero_prod : (Q m).comp (G.martingaleDifference m) = 0 := by
        have hQm : Q m = G.projection (m + 1) := by
          have hp : (fun i : Fin (N + 1 - 2) => m - l ≤ i.val ∧ i.val + 2 ≤ m + 1) =
              fun i => i.val + 2 ≤ m + 1 := funext fun i => propext (by omega)
          simp only [Q, pvbsMultiOpenIntervalProj, G, pvbsMultiOpenNestedProjections,
            pvbsMultiOpenPrefixProj, hp]
        rw [hQm]; exact projection_succ_comp_martingaleDifference G m
      exact norm_toContinuousLinearMap_comp_le_of_comp_eq_zero hzero_prod hε0
    · let K := m - l; let W := K + (l + 1); let r := N - W
      have hK1 : 1 ≤ K := by omega
      have hN_eq : 0 + W + r = N := by omega
      let U := pvbsIntervalSplitIsometryOfEq (n := n) hN_eq
      have hG_m : U.toLinearEquiv.conj (G.projection m) =
          (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
            (pvbsMultiOpenLeftGroundSpace q η (K + l)).starProjection).toLinearMap :=
        kerProj_pvbsMultiOpen_restrict_conj_rightSpectator q hη hN_eq
          (fun k => k + 2 ≤ m) (fun k => k + 1 < K + l)
          (fun k hk => by omega) (fun k _ => by dsimp [K]; omega)
      have hG_m1 : U.toLinearEquiv.conj (G.projection (m + 1)) =
          (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
            (ker (toEuclideanLin
              (Hopen q η (K + l + 1)).hamiltonian)).starProjection).toLinearMap := by
        have h1 := kerProj_pvbsMultiOpen_restrict_conj_rightSpectator q hη hN_eq
          (fun k => k + 2 ≤ m + 1) (fun k => k + 2 ≤ m + 1)
          (fun k hk => by omega) fun _ _ => Iff.rfl
        have hfull : ((Hopen q η W).restrict fun j => j.val + 2 ≤ m + 1).hamiltonian =
            (Hopen q η W).hamiltonian :=
          pvbsMultiOpen_restrict_eq_of_forall q η fun j => by omega
        rw [hfull] at h1; exact h1
      have hQ_m : U.toLinearEquiv.conj (Q m) =
          (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
            (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection).toLinearMap :=
        kerProj_pvbsMultiOpen_restrict_conj_rightSpectator q hη hN_eq
          (fun k => m - l ≤ k ∧ k + 2 ≤ m + 1) (fun k => K ≤ k ∧ k + 1 < K + (l + 1))
          (fun k hk => by omega) (fun k _ => by dsimp [K]; omega)
      let A : MSpace n (K + l + 1) →L[ℂ] MSpace n (K + l + 1) :=
        (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection.comp
          ((pvbsMultiOpenLeftGroundSpace q η (K + l)).starProjection -
            (ker (toEuclideanLin (Hopen q η (K + l + 1)).hamiltonian)).starProjection)
      have hProd : U.toLinearEquiv.conj ((Q m).comp (G.martingaleDifference m)) =
          (ContinuousLinearMap.rightFiberwiseMap (S := Cfg (n + 1) 0 × Cfg (n + 1) r)
            A).toLinearMap := by
        simp only [FrustrationFree.NestedGroundProjections.martingaleDifference,
          LinearEquiv.conj_comp, map_sub, hQ_m, hG_m, hG_m1]
        rw [← ContinuousLinearMap.toLinearMap_sub, ← ContinuousLinearMap.toLinearMap_comp,
          ← ContinuousLinearMap.rightFiberwiseMap_sub, ContinuousLinearMap.rightFiberwiseMap_comp]
      exact (norm_toContinuousLinearMap_le_of_conj_rightFiberwiseMap U _ A hProd).trans
        (hC3active hK1)
  exact G.forall_hasEigenvalue_of_nachtergaele_c1_c3_full_range Q localH
    (toEuclideanLin (Hopen q η N).hamiltonian) N l hzero hγ_loc_pos hl_pos hε0 hεlt hQ hcomm
    hC1 hC2 hC3 (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_pvbsMultiOpenInteraction_hamiltonian q η N)) hground

/-! ### Section 3: Zero-parameter reduction and complete phase-diagram dichotomy -/

/-- The Hamiltonian of the open chain in coordinates. -/
private theorem toEuclideanLin_pvbsMultiOpen_hamiltonian_apply (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} (v : MSpace n N)
    (σ : Cfg (n + 1) N) :
    toEuclideanLin (Hopen q η N).hamiltonian v σ =
      ∑ k : Fin (N + 1 - 2), pvbsLocalStep q η (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩) (v σ)
        (v (σ ∘ Equiv.swap (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩)) := by
  simp only [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ =>
    toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by have := k.isLt; omega) k v σ

/-- A first site of zero parameter decouples: on configurations `a₀, lift ∘ ρ` the chain
on `K + 2` sites acts as the chain of the lifted labels on the last `K + 1` sites. -/
private theorem toEuclideanLin_pvbsMultiOpen_hamiltonian_cons {m : ℕ} {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) (e : Fin m ≃ {i : Fin n // q i ≠ 0})
    (hη' : IsPVBSExchangePhase fun j k => η (e j).val (e k).val)
    {a₀ : Fin (n + 1)} (ha₀ : extP q a₀ = 0) {K : ℕ}
    (w : MSpace n (K + 2)) (ρ : Cfg (m + 1) (K + 1)) :
    toEuclideanLin (Hopen q η (K + 2)).hamiltonian w
        (Fin.cons a₀ (pvbsNonzeroLift e ∘ ρ) : Cfg (n + 1) (K + 2)) =
      toEuclideanLin
        (Hopen (fun j => q (e j).val) (fun j k => η (e j).val (e k).val) (K + 1)).hamiltonian
        (WithLp.toLp 2 fun ρ => w (Fin.cons a₀ (pvbsNonzeroLift e ∘ ρ) : Cfg (n + 1) (K + 2)) :
          MSpace m (K + 1)) ρ := by
  rw [toEuclideanLin_pvbsMultiOpen_hamiltonian_apply q hη,
    toEuclideanLin_pvbsMultiOpen_hamiltonian_apply _ hη']
  have hne : extP q (pvbsNonzeroLift e (ρ 0)) ≠ 0 := by
    rw [extParam_pvbsNonzeroLift]
    exact Fin.cases one_ne_zero (fun j => (e j).property) (ρ 0)
  refine (Fin.sum_univ_succ (n := K) _).trans ?_
  refine (congrArg₂ (· + ·) (pvbsLocalStep_of_left_zero q η ha₀ hne _ _) rfl).trans
    ((zero_add _).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsw : (Fin.cons a₀ (pvbsNonzeroLift e ∘ ρ) : Cfg (n + 1) (K + 2)) ∘
        Equiv.swap j.castSucc.succ j.succ.succ =
      Fin.cons a₀ (pvbsNonzeroLift e ∘ (ρ ∘ Equiv.swap j.castSucc j.succ)) := by
    funext x
    refine Fin.cases ?_ (fun y => ?_) x
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
        (Fin.succ_ne_zero _).symm]
      rfl
    · rw [Function.comp_apply, (Fin.succ_injective _).swap_apply]
      rfl
  exact (pvbsLocalStep_pvbsNonzeroLift e η _ _ _ _).trans (congrArg (fun σ => pvbsLocalStep _ _
    (ρ j.castSucc) (ρ j.succ)
    (w (Fin.cons a₀ (pvbsNonzeroLift e ∘ ρ) : Cfg (n + 1) (K + 2))) (w σ)) hsw)

/-- **Full general `n`-species multi-particle open-chain uniform spectral gap theorem.**
For every `n : ℕ`, every admissible exchange phase `η`, and every complex parameter vector
`q : Fin n → ℂ` with `∀ i, ‖q i‖ ≠ 1` (covering arbitrary mixtures of `q i = 0`, `0 < ‖q i‖ < 1`,
and `1 < ‖q i‖`), there exists `γ > 0` such that `pvbsMultiOpenInteraction q η N` is gapped above
`0` with gap `γ` across all particle-number sectors for every chain length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097; arXiv:1212.3718 (CMP 2014), Theorem 3.1. -/
theorem exists_pos_isGapped_pvbsMultiOpen {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N → ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ := by
  let e := (Fintype.equivFin {i : Fin n // q i ≠ 0}).symm
  have hη' : IsPVBSExchangePhase fun j k => η (e j).val (e k).val :=
    ⟨fun _ _ => hη.norm_eq_one _ _, fun _ _ => hη.conj_symm _ _, fun _ => hη.diag_eq_one _⟩
  obtain ⟨γ', hγ'pos, hγ'gap⟩ := exists_pos_isGapped_pvbsMultiOpen_of_ne_zero
    (fun j => (e j).property) (fun j => hq1 (e j).val) hη'
  refine ⟨min 1 γ', lt_min zero_lt_one hγ'pos, fun {N} hN => ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [ManyBody.isGapped_zero_iff]
  refine ⟨groundSpace_pvbsMultiOpenInteraction_ne_bot q hη _, fun μ hμ =>
    or_iff_not_imp_left.mpr fun hμ0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  by_contra hlt
  have hclose {L : ℕ} {u : MSpace _ (L + 1)} (hu : toEuclideanLin (Hopen (fun j => q (e j).val)
      (fun j k => η (e j).val (e k).val) (L + 1)).hamiltonian u = μ • u) : u = 0 := by
    by_contra hu0
    rcases L.eq_zero_or_pos with rfl | hL
    · refine hu0 ((smul_eq_zero.mp (hu.symm.trans ?_)).resolve_left hμ0)
      ext ρ
      rw [toEuclideanLin_pvbsMultiOpen_hamiltonian_apply _ hη']
      exact Finset.sum_empty
    · exact hlt ((Complex.real_le_real.mpr (min_le_right 1 γ')).trans
        (((ManyBody.isGapped_zero_iff.mp (hγ'gap (by omega))).2 μ
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hu, hu0⟩)).resolve_left hμ0))
  refine hlt ((Complex.real_le_real.mpr (min_le_left 1 γ')).trans ?_)
  rw [Complex.ofReal_one]
  refine one_le_of_norm_sq_le_re_inner
    (posSemidef_pvbsMultiOpenInteraction_hamiltonian q η _) hv0 hv
    (norm_sq_le_re_inner_of_support (fun k => ?_)
      (fun (k : Fin (K + 1)) σ => extP q (σ k.succ) = 0) v (fun k σ hσ => ?_) fun σ hσ => ?_)
  · rw [Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2)]
    exact isStarProjection_pvbsMultiRingInteraction_term q η hN _
  · rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN]
    exact pvbsLocalStep_of_right_zero q η hσ _ _
  choose ρ hρ using fun j => exists_pvbsNonzeroLift_eq e (σ (Fin.succ j)) (hσ j)
  by_cases h0 : extP q (σ 0) = 0
  · have hu := hclose (u := WithLp.toLp 2 fun ρ => v (Fin.cons (σ 0) (pvbsNonzeroLift e ∘ ρ)))
      (by
        ext ρ
        exact (toEuclideanLin_pvbsMultiOpen_hamiltonian_cons hη e hη' h0 v ρ).symm.trans
          (congrArg (fun u : MSpace n (K + 2) => u _) hv))
    have hσ' : (Fin.cons (σ 0) (pvbsNonzeroLift e ∘ ρ) : Cfg (n + 1) (K + 2)) = σ :=
      funext fun x => Fin.cases rfl hρ x
    rw [← hσ']
    exact congrArg (fun u : MSpace _ (K + 1) => u ρ) hu
  · obtain ⟨a, ha⟩ := exists_pvbsNonzeroLift_eq e (σ 0) h0
    have hu := hclose (L := K + 1) (u := WithLp.toLp 2 fun ρ => v (pvbsNonzeroLift e ∘ ρ))
      (by
        ext ρ
        refine Eq.trans ?_ (congrArg (fun u : MSpace n (K + 2) => u (pvbsNonzeroLift e ∘ ρ)) hv)
        rw [toEuclideanLin_pvbsMultiOpen_hamiltonian_apply q hη,
          toEuclideanLin_pvbsMultiOpen_hamiltonian_apply _ hη']
        exact Finset.sum_congr rfl fun k _ => (pvbsLocalStep_pvbsNonzeroLift e η _ _ _ _).symm)
    have hσ' : pvbsNonzeroLift e ∘ (Fin.cons a ρ : Cfg _ (K + 2)) = σ :=
      funext fun x => Fin.cases ha hρ x
    rw [← hσ']
    exact congrArg (fun u : MSpace _ (K + 2) => u (Fin.cons a ρ)) hu

/-- **Complete open-chain phase-diagram dichotomy for the general `n`-species PVBS model.**
For every `n : ℕ`, every admissible exchange phase `η`, and every `q : Fin n → ℂ`, the full
`(n + 1)^N`-dimensional open-chain Hamiltonian `pvbsMultiOpenInteraction q η N` has a uniform
positive spectral gap across all chain lengths `N ≥ 2` if and only if `∀ i : Fin n, ‖q i‖ ≠ 1`. -/
theorem exists_pos_isGapped_pvbsMultiOpen_iff (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N → ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ) ↔
      ∀ i : Fin n, ‖q i‖ ≠ 1 := by
  constructor
  · rintro ⟨γ, hγ, hgap⟩ i hi
    exact not_exists_pos_uniform_gap_pvbsMultiOpen_of_exists_norm_eq_one q hη ⟨i, hi⟩
      ⟨γ, hγ, 2, fun hN _ => hgap hN⟩
  · exact fun hq1 => exists_pos_isGapped_pvbsMultiOpen hq1 hη

/-- **Eventual open-chain phase-diagram dichotomy for the general `n`-species PVBS model.**
An eventual uniform positive spectral gap for all sufficiently large `N` holds if and only if
`∀ i : Fin n, ‖q i‖ ≠ 1`. -/
theorem exists_pos_eventual_isGapped_pvbsMultiOpen_iff (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    (∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, 2 ≤ N → N₀ ≤ N →
      ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ) ↔
      ∀ i : Fin n, ‖q i‖ ≠ 1 := by
  constructor
  · intro h i hi
    exact not_exists_pos_uniform_gap_pvbsMultiOpen_of_exists_norm_eq_one q hη ⟨i, hi⟩ h
  · intro hq1
    obtain ⟨γ, hγ, hgap⟩ := exists_pos_isGapped_pvbsMultiOpen hq1 hη
    exact ⟨γ, hγ, 2, fun hN _ => hgap hN⟩

end MPSTensor
