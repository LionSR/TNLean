/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Equivalence.PhysicalMatrixSymmetry
public import TNLean.MPS.MPU.Equivalence.SymmetryPathTransport

/-!
# Canonical blocking of physical-matrix symmetries

The canonical finite-chain blocking action agrees with the sandwich action
of the blocked local physical matrix. Positive blocking lengths preserve
the set of positive applicable chain lengths. This identifies the explicit
blocked matrices with the blocking operation used in the source definition
of symmetry-preserving equivalence.

Source: arXiv:1703.09188, `def:equivalent-symmetry`, lines 1356--1366.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- Regrouping a sitewise physical matrix along the canonical blocking
equivalence gives the sitewise power of its local blocked matrix.
Source: arXiv:1703.09188, blocking at lines 297--305. -/
theorem reindex_piKronecker_blockKron
    (Q : Matrix α α ℂ) (N k : ℕ) :
    Matrix.reindex (Kraus.blockConfigEquiv α N k).symm
        (Kraus.blockConfigEquiv α N k).symm (Matrix.piKronecker fun _ : Fin (N * k) ↦ Q) =
      (Matrix.piKronecker fun _ : Fin N ↦ (Matrix.piKronecker fun _ : Fin k ↦ Q)) := by
  symm
  exact Matrix.ext fun σ τ => by
    simpa [Matrix.piKronecker_apply, Matrix.reindex_apply,
      Kraus.blockConfigEquiv_apply, Fintype.prod_prod_type] using
      (finProdFinEquiv.prod_comp (fun v : Fin (N * k) =>
        Q (Kraus.blockConfigEquiv α N k σ v)
          (Kraus.blockConfigEquiv α N k τ v)))

theorem symmetry_eq {β : Type*} (S T : FiniteChainOperatorSymmetry β)
    (happlicable : S.applicable = T.applicable)
    (haction : ∀ N (X : Matrix (Fin N → β) (Fin N → β) ℂ),
      S.action X = T.action X) : S = T := by
  rcases S with ⟨A, f⟩
  rcases T with ⟨B, g⟩
  change A = B at happlicable
  subst B
  have hfg : @f = @g := by
    funext N X
    exact haction N X
  cases hfg
  rfl

omit [Fintype α] in
private theorem block_applicable_pos (S : FiniteChainOperatorSymmetry α)
    (hS : S.applicable = {N | 0 < N}) {k : ℕ} (hk : 0 < k) :
    (S.block k).applicable = {N | 0 < N} := by
  ext N
  change (N * k ∈ S.applicable) ↔ 0 < N
  rw [hS]
  exact Nat.mul_pos_iff_of_pos_right hk

namespace FiniteChainOperatorSymmetry

/-- The canonically blocked adjunction action tested on every positive blocked
chain length. At blocking length zero, the positive-chain convention is retained
rather than taking the inverse image of the original applicable lengths.
Source: arXiv:1703.09188, `SSymmetries-dagger` and `def:equivalent-symmetry`. -/
noncomputable def blockedDaggerWithPhysicalMatrix
    (Q : Matrix α α ℂ) (k : ℕ) :
    FiniteChainOperatorSymmetry (Fin k → α) :=
  { (daggerWithPhysicalMatrix Q).block k with applicable := {N | 0 < N} }

/-- The canonically blocked transposition action, with the same positive-chain
convention at blocking length zero as the explicit blocked local matrix.
Source: arXiv:1703.09188, `SSymmetries-transpose` and `def:equivalent-symmetry`. -/
noncomputable def blockedTransposeWithPhysicalMatrix
    (Q : Matrix α α ℂ) (k : ℕ) :
    FiniteChainOperatorSymmetry (Fin k → α) :=
  { (transposeWithPhysicalMatrix Q).block k with applicable := {N | 0 < N} }

/-- The positive-chain blocked action is exactly the sandwich action of the
blocked local matrix, including blocking length zero.
Source: arXiv:1703.09188, blocking at lines 297--305. -/
theorem blockedDaggerWithPhysicalMatrix_eq
    (Q : Matrix α α ℂ) (k : ℕ) :
    blockedDaggerWithPhysicalMatrix Q k =
      daggerWithPhysicalMatrix (Matrix.piKronecker fun _ : Fin k ↦ Q) := by
  apply symmetry_eq
  · rfl
  · intro N X
    simp only [blockedDaggerWithPhysicalMatrix, block, daggerWithPhysicalMatrix,
      Matrix.reindex_mul, reindex_piKronecker_blockKron,
      Matrix.conjTranspose_reindex]
    congr 2
    ext σ τ
    simp [Matrix.reindex_apply]

/-- The transposition analogue of the full blocked-matrix action identity.
Source: arXiv:1703.09188, blocking at lines 297--305. -/
theorem blockedTransposeWithPhysicalMatrix_eq
    (Q : Matrix α α ℂ) (k : ℕ) :
    blockedTransposeWithPhysicalMatrix Q k =
      transposeWithPhysicalMatrix (Matrix.piKronecker fun _ : Fin k ↦ Q) := by
  apply symmetry_eq
  · rfl
  · intro N X
    simp only [blockedTransposeWithPhysicalMatrix, block, transposeWithPhysicalMatrix,
      Matrix.reindex_mul, reindex_piKronecker_blockKron]
    congr 2
    ext σ τ
    simp [Matrix.reindex_apply, Matrix.transpose_apply]

/-- Canonical positive blocking of the physical-matrix adjunction action
is the action of its blocked local matrix, on the entire operator algebra.
Source: arXiv:1703.09188, `def:equivalent-symmetry`, line 1366. -/
theorem daggerWithPhysicalMatrix_block (Q : Matrix α α ℂ)
    {k : ℕ} (hk : 0 < k) :
    (daggerWithPhysicalMatrix Q).block k =
      daggerWithPhysicalMatrix (Matrix.piKronecker fun _ : Fin k ↦ Q) := by
  calc
    _ = blockedDaggerWithPhysicalMatrix Q k := by
      apply symmetry_eq
      · exact block_applicable_pos _ rfl hk
      · intro N X
        rfl
    _ = _ := blockedDaggerWithPhysicalMatrix_eq Q k

/-- Canonical positive blocking of the physical-matrix transposition
action is the action of its blocked local matrix.
Source: arXiv:1703.09188, `def:equivalent-symmetry`, line 1366. -/
theorem transposeWithPhysicalMatrix_block (Q : Matrix α α ℂ)
    {k : ℕ} (hk : 0 < k) :
    (transposeWithPhysicalMatrix Q).block k =
      transposeWithPhysicalMatrix (Matrix.piKronecker fun _ : Fin k ↦ Q) := by
  calc
    _ = blockedTransposeWithPhysicalMatrix Q k := by
      apply symmetry_eq
      · exact block_applicable_pos _ rfl hk
      · intro N X
        rfl
    _ = _ := blockedTransposeWithPhysicalMatrix_eq Q k

/-- The identity physical matrix gives ordinary adjunction. -/
@[simp] theorem daggerWithPhysicalMatrix_one [DecidableEq α] :
    daggerWithPhysicalMatrix (1 : Matrix α α ℂ) = daggerSymmetry α := by
  apply symmetry_eq (daggerWithPhysicalMatrix (1 : Matrix α α ℂ))
    (daggerSymmetry α) rfl
  intro N X
  simp [daggerWithPhysicalMatrix, daggerSymmetry, Matrix.piKronecker_one]

/-- The identity physical matrix gives ordinary transposition. -/
@[simp] theorem transposeWithPhysicalMatrix_one [DecidableEq α] :
    transposeWithPhysicalMatrix (1 : Matrix α α ℂ) = transposeSymmetry α := by
  apply symmetry_eq (transposeWithPhysicalMatrix (1 : Matrix α α ℂ))
    (transposeSymmetry α) rfl
  intro N X
  simp [transposeWithPhysicalMatrix, transposeSymmetry, Matrix.piKronecker_one]

end FiniteChainOperatorSymmetry

omit [Fintype α] in
/-- Canonical positive blocking preserves ordinary entrywise conjugation.
Source: arXiv:1703.09188, `def:equivalent-symmetry`, line 1366. -/
theorem conjugationSymmetry_block {k : ℕ} (hk : 0 < k) :
    (conjugationSymmetry α).block k =
      conjugationSymmetry (Fin k → α) := by
  apply symmetry_eq
  · exact block_applicable_pos _ rfl hk
  · intro N X
    ext σ τ
    simp [FiniteChainOperatorSymmetry.block, conjugationSymmetry,
      Matrix.reindex_apply, Matrix.map_apply]

/-- Physical relabelling preserves ordinary entrywise conjugation. -/
theorem conjugationSymmetry_reindex {β γ : Type*} (e : β ≃ γ) :
    (conjugationSymmetry γ).reindex e = conjugationSymmetry β := by
  apply symmetry_eq
  · rfl
  · intro N X
    ext σ τ
    simp [FiniteChainOperatorSymmetry.reindex, conjugationSymmetry,
      Matrix.reindex_apply, Matrix.map_apply]

end MPOTensor
