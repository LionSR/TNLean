/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Shift.SwapSymmetryTransport
public import QICLean.Algebra.Kronecker.PiKronecker
import TNLean.MPS.MPU.Equivalence.PhysicalMatrixBlocking
import QICLean.Algebra.Matrix.MatrixInvolutionConjugation
import TNLean.MPS.MPU.Equivalence.SymmetryPathTransport
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Swap symmetry transport after common blocking

The one-sided swap transformation commutes with blocking. Consequently it
identifies the three symmetry-preserving path comparisons after an arbitrary
common positive blocking length.

**Scope restriction (no identity ancillas):** the blocked comparisons in this
module introduce no identity ancillas. They are distinct from the source's
stabilized equivalence under a symmetry (arXiv:1703.09188, Definition
`def:equivalent-symmetry`, lines 1356--1366). See
`docs/paper-gaps/mpu_symmetry_ancilla_transport.tex`.

**Local fix (one-sided swap):** equation `threeMPU2` uses one-sided
multiplication \(\widetilde U_N=S_NU_N\), while the conjugation paragraph in
the printed proof of `lemma:sym-trafo-swap` displays two-sided multiplication.
The blocked comparisons here use the one-sided transformation of the defining
equation. See `docs/paper-gaps/mpu_swap_symmetry_one_sided.tex`.
Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {d D Da Db : ℕ}

private theorem block_dagger_action (k N : ℕ)
    (X : Matrix (Fin N → Fin k → Fin d) (Fin N → Fin k → Fin d) ℂ) :
    ((daggerSymmetry (Fin d)).block k).action X = Xᴴ := by
  simp only [FiniteChainOperatorSymmetry.block, daggerSymmetry,
    Matrix.conjTranspose_reindex]
  ext σ τ
  simp [Matrix.reindex_apply]

private theorem block_transpose_action (k N : ℕ)
    (X : Matrix (Fin N → Fin k → Fin d) (Fin N → Fin k → Fin d) ℂ) :
    ((transposeSymmetry (Fin d)).block k).action X = Xᵀ := by
  ext σ τ
  simp [FiniteChainOperatorSymmetry.block, transposeSymmetry,
    Matrix.reindex_apply, Matrix.transpose_apply]

private theorem block_conjugation_action (k N : ℕ)
    (X : Matrix (Fin N → Fin k → Fin d) (Fin N → Fin k → Fin d) ℂ) :
    ((conjugationSymmetry (Fin d)).block k).action X = X.map (starRingEnd ℂ) := by
  ext σ τ
  simp [FiniteChainOperatorSymmetry.block, conjugationSymmetry,
    Matrix.reindex_apply, Matrix.map_apply]

private theorem block_swap_dagger_action (d k N : ℕ)
    (X : Matrix (Fin N → Fin k → Fin (d * d)) (Fin N → Fin k → Fin (d * d)) ℂ) :
    ((shiftSwapDaggerSymmetry d).block k).action X =
      (Matrix.piKronecker fun _ : Fin N ↦
          (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) *
          Xᴴ *
        (Matrix.piKronecker fun _ : Fin N ↦
            (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) := by
  simp only [FiniteChainOperatorSymmetry.block, shiftSwapDaggerSymmetry,
    Matrix.reindex_mul, reindex_piKronecker_blockKron, Matrix.conjTranspose_reindex]
  congr 2
  ext σ τ
  simp [Matrix.reindex_apply]

private theorem block_swap_transpose_action (d k N : ℕ)
    (X : Matrix (Fin N → Fin k → Fin (d * d)) (Fin N → Fin k → Fin (d * d)) ℂ) :
    ((shiftSwapTransposeSymmetry d).block k).action X =
      (Matrix.piKronecker fun _ : Fin N ↦
          (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) *
          Xᵀ *
        (Matrix.piKronecker fun _ : Fin N ↦
            (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) := by
  simp only [FiniteChainOperatorSymmetry.block, shiftSwapTransposeSymmetry,
    Matrix.reindex_mul, reindex_piKronecker_blockKron]
  congr 2
  ext σ τ
  simp [Matrix.reindex_apply, Matrix.transpose_apply]

private theorem blocked_chainSwap_mul_self (d k N : ℕ) :
    (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) *
      (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) =
          1 := by
  simp only [Matrix.piKronecker_mul, shiftPhysicalSwap_mul_self, Matrix.piKronecker_one]

private theorem blocked_chainSwap_conjTranspose (d k N : ℕ) :
    (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d))ᴴ =
      (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) :=
          by
  simp only [Matrix.conjTranspose_piKronecker,
    shiftPhysicalSwap, Matrix.conjTranspose_permMatrix, Equiv.Perm.inv_def,
    bondPairSwapEquiv_symm]

private theorem blocked_chainSwap_transpose (d k N : ℕ) :
    (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d))ᵀ =
      (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) :=
          by
  have hQ : (shiftPhysicalSwap d)ᵀ = shiftPhysicalSwap d := by
    simp only [shiftPhysicalSwap, Matrix.transpose_permMatrix,
      Equiv.Perm.inv_def, bondPairSwapEquiv_symm]
  ext σ τ
  change (∏ n, ∏ i, shiftPhysicalSwap d (τ n i) (σ n i)) = _
  refine Finset.prod_congr rfl fun n _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrFun (congrFun hQ _) _

private theorem blocked_chainSwap_map_star (d k N : ℕ) :
    (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)).map
        (starRingEnd ℂ) =
      (Matrix.piKronecker fun _ : Fin N ↦
        (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) :=
          by
  ext σ τ
  simp [Matrix.piKronecker_apply, shiftPhysicalSwap,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem block_swap_dagger_invariance_iff (d k : ℕ) {E : ℕ}
    (W : MPTensor ((Fin k → Fin (d * d)) × (Fin k → Fin (d * d))) (Fin E)) :
    IsInvariantUnderSymmetry ((shiftSwapDaggerSymmetry d).block k) W ↔
      IsInvariantUnderSymmetry ((daggerSymmetry (Fin (d * d))).block k)
        (ketLeftMul W (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) := by
  apply isInvariantUnderSymmetry_iff_of_pointwise
    ((shiftSwapDaggerSymmetry d).block k) ((daggerSymmetry (Fin (d * d))).block k) _ _ rfl
  intro N
  rw [block_swap_dagger_action, block_dagger_action, mpo_ketLeftMul]
  apply Matrix.swapCombined_fixed_iff_leftMul _ _ (blocked_chainSwap_mul_self d k N)
  rw [Matrix.conjTranspose_mul, blocked_chainSwap_conjTranspose]

private theorem block_swap_transpose_invariance_iff (d k : ℕ) {E : ℕ}
    (W : MPTensor ((Fin k → Fin (d * d)) × (Fin k → Fin (d * d))) (Fin E)) :
    IsInvariantUnderSymmetry ((shiftSwapTransposeSymmetry d).block k) W ↔
      IsInvariantUnderSymmetry ((transposeSymmetry (Fin (d * d))).block k)
        (ketLeftMul W (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) := by
  apply isInvariantUnderSymmetry_iff_of_pointwise
    ((shiftSwapTransposeSymmetry d).block k) ((transposeSymmetry (Fin (d * d))).block k) _ _ rfl
  intro N
  rw [block_swap_transpose_action, block_transpose_action, mpo_ketLeftMul]
  apply Matrix.swapCombined_fixed_iff_leftMul _ _ (blocked_chainSwap_mul_self d k N)
  rw [Matrix.transpose_mul, blocked_chainSwap_transpose]

private theorem block_conjugation_invariance_iff (d k : ℕ) {E : ℕ}
    (W : MPTensor ((Fin k → Fin (d * d)) × (Fin k → Fin (d * d))) (Fin E)) :
    IsInvariantUnderSymmetry ((conjugationSymmetry (Fin (d * d))).block k) W ↔
      IsInvariantUnderSymmetry ((conjugationSymmetry (Fin (d * d))).block k)
        (ketLeftMul W (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) := by
  apply isInvariantUnderSymmetry_iff_of_pointwise _ _ _ _ rfl
  intro N
  rw [block_conjugation_action, block_conjugation_action, mpo_ketLeftMul,
    Matrix.map_mul, blocked_chainSwap_map_star]
  constructor
  · exact congrArg (fun X ↦
      (Matrix.piKronecker fun _ : Fin N ↦
          (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) *
          X)
  · intro h
    simpa only [← Matrix.mul_assoc, blocked_chainSwap_mul_self, Matrix.one_mul] using
      congrArg (fun X ↦
        (Matrix.piKronecker fun _ : Fin N ↦
            (Matrix.piKronecker fun _ : Fin k ↦ shiftPhysicalSwap d)) *
            X) h

/-- After some common positive blocking length, swap multiplication identifies
strict equivalence under swap-combined adjunction with that under adjunction.
The same blocking length works in both directions.
Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem exists_strictlyEquivalentUnderSymmetry_blockOp_shiftSwapDagger_iff
    (U : MPOTensor (d * d) Da) (V : MPOTensor (d * d) Db) :
    (∃ k > 0, StrictlyEquivalentUnderSymmetry ((shiftSwapDaggerSymmetry d).block k)
      (U.blockOp k) (V.blockOp k) (Equiv.refl _)) ↔
      (∃ k > 0, StrictlyEquivalentUnderSymmetry ((daggerSymmetry (Fin (d * d))).block k)
        ((ketLeftMul U (shiftPhysicalSwap d)).blockOp k)
        ((ketLeftMul V (shiftPhysicalSwap d)).blockOp k) (Equiv.refl _)) :=
  exists_strictlyEquivalentUnderSymmetry_blockOp_iff_ketLeftMul _ _ _
    (shiftPhysicalSwap_mem_unitaryGroup d) (shiftPhysicalSwap_mul_self d)
    (fun k _ ↦ block_swap_dagger_invariance_iff d k) U V

/-- After some common positive blocking length, swap multiplication identifies
strict equivalence under swap-combined transposition with that under transposition.
The same blocking length works in both directions.
Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem exists_strictlyEquivalentUnderSymmetry_blockOp_shiftSwapTranspose_iff
    (U : MPOTensor (d * d) Da) (V : MPOTensor (d * d) Db) :
    (∃ k > 0, StrictlyEquivalentUnderSymmetry ((shiftSwapTransposeSymmetry d).block k)
      (U.blockOp k) (V.blockOp k) (Equiv.refl _)) ↔
      (∃ k > 0, StrictlyEquivalentUnderSymmetry ((transposeSymmetry (Fin (d * d))).block k)
        ((ketLeftMul U (shiftPhysicalSwap d)).blockOp k)
        ((ketLeftMul V (shiftPhysicalSwap d)).blockOp k) (Equiv.refl _)) :=
  exists_strictlyEquivalentUnderSymmetry_blockOp_iff_ketLeftMul _ _ _
    (shiftPhysicalSwap_mem_unitaryGroup d) (shiftPhysicalSwap_mul_self d)
    (fun k _ ↦ block_swap_transpose_invariance_iff d k) U V

/-- After some common positive blocking length, swap multiplication preserves
strict equivalence under entrywise conjugation. The same blocking length works
in both directions.
Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem exists_strictlyEquivalentUnderSymmetry_blockOp_conjugation_swap_iff
    (U : MPOTensor (d * d) Da) (V : MPOTensor (d * d) Db) :
    (∃ k > 0, StrictlyEquivalentUnderSymmetry ((conjugationSymmetry (Fin (d * d))).block k)
      (U.blockOp k) (V.blockOp k) (Equiv.refl _)) ↔
      (∃ k > 0, StrictlyEquivalentUnderSymmetry ((conjugationSymmetry (Fin (d * d))).block k)
        ((ketLeftMul U (shiftPhysicalSwap d)).blockOp k)
        ((ketLeftMul V (shiftPhysicalSwap d)).blockOp k) (Equiv.refl _)) :=
  exists_strictlyEquivalentUnderSymmetry_blockOp_iff_ketLeftMul _ _ _
    (shiftPhysicalSwap_mem_unitaryGroup d) (shiftPhysicalSwap_mul_self d)
    (fun k _ ↦ block_conjugation_invariance_iff d k) U V

end MPOTensor
