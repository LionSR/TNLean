/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableCommutator
import TNLean.MPS.ParentHamiltonian.BulkObservable.PrimitiveLocalParentInteractionGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces

/-!
# Positivity of local commutator expectations

If a positive finite-volume Hamiltonian annihilates the local MPS space,
then the expectation of \(B^*[H,B]\) equals that of \(B^*HB\) and is
nonnegative. Thus the fixed commutator patch associated with a positive
parent interaction has real nonnegative expectation in each sector.

Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675.
The argument uses finite local support and positivity, not primitivity,
simultaneous injectivity, or a spectral gap.
-/

open MPTensor

open scoped Matrix ComplexOrder BigOperators

open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D N : ℕ}

/-- Positivity and local ground-space support make the commutator expectation
real and nonnegative. Source: Nachtergaele, arXiv:cond-mat/9410110,
lines 2649--2675, the finite-volume commutator energy. -/
theorem observableInsertionExpectation_adjoint_commutator_nonneg
    (A : MPTensor α (Fin D)) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (H B : Matrix (Fin N → α) (Fin N → α) ℂ) (hH : H.PosSemidef)
    (hker : ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin H)) :
    0 ≤ observableInsertionExpectation A ρ (Bᴴ * (H * B - B * H)) := by
  have hsecond : ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap) ≤ LinearMap.ker (Matrix.toEuclideanLin ((Bᴴ * B) * H)) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    exact hker.trans (LinearMap.ker_le_ker_comp _ _)
  have hzero := observableInsertionExpectation_eq_zero_of_map_groundSpace_le_ker
    A ρ ((Bᴴ * B) * H) hsecond
  change 0 ≤ observableInsertionExpectationₗ A ρ N (Bᴴ * (H * B - B * H))
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, map_sub]
  change 0 ≤ observableInsertionExpectation A ρ (Bᴴ * H * B) -
    observableInsertionExpectation A ρ (Bᴴ * B * H)
  simpa only [hzero, sub_zero] using
    observableInsertionExpectation_nonneg A hρ (hH.conjTranspose_mul_mul_same B)

/-- The local commutator patch of a positive parent interaction has real
nonnegative expectation in every block, at every positive interaction range.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem IsParentInteraction.localCommutatorObservable_nonneg
    {b : ℕ} {dim : Fin b → ℕ}
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (j : Fin b) {ρ : Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ρ.PosSemidef)
    {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : IsParentInteraction (toTensorFromBlocks (μ := μ) A) R
      (Matrix.toEuclideanLin h))
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R) (hk : 0 < k) :
    0 ≤ observableInsertionExpectation (A j) ρ (localCommutatorObservable h X) := by
  let w := (R - 1 + k) + (R - 1)
  have hw : R ≤ w := by dsimp [w]; omega
  have hH : ((chainTranslates R w h).hamiltonian).PosSemidef :=
    ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates
      (Matrix.isPositive_toEuclideanLin_iff.mp hh.isPositive) w
  have hker : ((groundSpace (A j) w).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin ((chainTranslates R w h).hamiltonian)) := by
    rw [hh.ker_hamiltonian_chainTranslates_eq_ker_parentChainInteraction]
    apply le_trans ?_ (map_groundSpace_le_ker_hamiltonian_parentChainInteraction
      (toTensorFromBlocks (μ := μ) A) R w)
    exact map_groundSpace_block_le_toTensorFromBlocks μ A hμ j w
  exact observableInsertionExpectation_adjoint_commutator_nonneg
    (A j) hρ ((chainTranslates R w h).hamiltonian) (bulkObservable X (R - 1) (R - 1)) hH hker

/-- The positive-parent commutator expectation has zero imaginary part in
every block. Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem IsParentInteraction.localCommutatorObservable_im_eq_zero
    {b : ℕ} {dim : Fin b → ℕ}
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (j : Fin b) {ρ : Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ρ.PosSemidef)
    {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : IsParentInteraction (toTensorFromBlocks (μ := μ) A) R
      (Matrix.toEuclideanLin h))
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R) (hk : 0 < k) :
    (observableInsertionExpectation (A j) ρ (localCommutatorObservable h X)).im = 0 := by
  exact (RCLike.nonneg_iff.mp
    (IsParentInteraction.localCommutatorObservable_nonneg μ A hμ j hρ h hh X hR hk)).2

/-- Every constructed block state has real nonnegative expectation for each
translate of the positive-parent commutator patch. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 3 and lines 2649--2675. -/
theorem IsParentInteraction.quasiLocalExpectation_localCommutatorObservable_nonneg
    {b : ℕ} {dim : Fin b → ℕ} [Nonempty α]
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (j : Fin b) (hTP : ∑ i, (A j i)ᴴ * A j i = 1)
    {ρ : Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.transferMap (A j) ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : IsParentInteraction (toTensorFromBlocks (μ := μ) A) R
      (Matrix.toEuclideanLin h))
    (a : ℤ) (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R) (hk : 0 < k) :
    0 ≤ quasiLocalExpectation (A j) hTP hρ hfix htr
      (SpinChain.quasiLocalIntervalObservable α a ((R - 1 + k) + (R - 1))
        (localCommutatorObservable h X)) := by
  rw [quasiLocalExpectation_quasiLocalIntervalObservable]
  exact IsParentInteraction.localCommutatorObservable_nonneg μ A hμ j hρ h hh X hR hk

end MPSTensor
