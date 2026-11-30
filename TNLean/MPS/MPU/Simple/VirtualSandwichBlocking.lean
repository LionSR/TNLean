/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
import TNLean.MPS.MPU.Simple.SimpleSupportCompression
import TNLean.MPS.Operator.Product.BlockOp

/-!
# Bond similarities, blocking and simplicity

For square matrices `A` and `B` with `B * A = 1` (hence also `A * B = 1`), the
virtual sandwich `U ↦ A U B` is a bond similarity. This file shows that it

* commutes with physical blocking: the blocked letters of `A U B` are
  `A (U^{i₁j₁} ⋯ U^{i_Lj_L}) B`, by telescoping `B * A = 1`;
* preserves and reflects simplicity;
* preserves the MPU property, since it leaves every periodic operator unchanged;
* preserves the two source-cut ranks of every blocking.

Each statement has a corollary for `A = X` and `B = X⁻¹` with `X : GL (Fin D) ℂ`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Proposition IV.5,
  lines 773--804 (the treatment of similarities of the bond space).
* MPU programme notes, milestone M-D (`MD.tex`), Lemma 1.2.
-/

open scoped Matrix

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- Word evaluation of a bond similarity is the similarity of the word evaluation.
The empty word uses `A * B = 1`, which follows from `B * A = 1` for square matrices.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem evalWord_virtualSandwich (A : Matrix (Fin D) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) :
    ∀ is js : List α,
      evalWord (virtualSandwich A U B) is js = A * evalWord U is js * B
  | [], [] => by simp [mul_eq_one_comm.mp hBA]
  | [], _ :: _ => by simp [evalWord]
  | i :: is, js => evalWord_sandwich A U B hBA (i :: is) js (List.cons_ne_nil _ _)

/-- Blocking commutes with a bond similarity: `(A U B)_L = A U_L B` for every `L`,
including `L = 0`.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem blockOp_virtualSandwich (A : Matrix (Fin D) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) (L : ℕ) :
    (virtualSandwich A U B).blockOp L = virtualSandwich A (U.blockOp L) B := by
  funext ⟨i, j⟩
  simp only [blockOp_apply_eq_evalWord, virtualSandwich_apply]
  exact evalWord_virtualSandwich A U B hBA _ _

/-- Blocking commutes with the similarity by an invertible matrix `X`.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem blockOp_virtualSandwich_gl (X : GL (Fin D) ℂ) (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    (virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) U
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)).blockOp L =
      virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) (U.blockOp L)
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) :=
  blockOp_virtualSandwich _ U _ (Units.inv_mul X) L

/-- A bond similarity preserves simplicity.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem IsMPUSimple.virtualSandwich [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    (A B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) :
    IsMPUSimple (virtualSandwich A U B) :=
  hU.rectangularSandwich A B hBA

/-- A bond similarity preserves and reflects simplicity.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem isMPUSimple_virtualSandwich_iff [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)}
    (A B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) :
    IsMPUSimple (virtualSandwich A U B) ↔ IsMPUSimple U :=
  ⟨isMPUSimple_of_rectangularSandwich U A B hBA, fun hU ↦ hU.virtualSandwich A B hBA⟩

/-- The similarity by an invertible matrix `X` preserves simplicity.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem IsMPUSimple.virtualSandwich_gl [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    (X : GL (Fin D) ℂ) :
    IsMPUSimple (MPOTensor.virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) U
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :=
  hU.virtualSandwich _ _ (Units.inv_mul X)

/-- A bond similarity leaves every periodic operator unchanged.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem mpo_virtualSandwich (A : Matrix (Fin D) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) (N : ℕ) :
    mpo (virtualSandwich A U B) N = mpo U N := by
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry, evalWord_virtualSandwich A U B hBA]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBA, Matrix.one_mul]

/-- A bond similarity preserves the MPU property.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem IsMPU.virtualSandwich [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (A B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) :
    IsMPU (virtualSandwich A U B) := fun N hN ↦ by
  rw [mpo_virtualSandwich A U B hBA N]
  exact hU N hN

/-- The similarity by an invertible matrix `X` preserves the MPU property.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem IsMPU.virtualSandwich_gl [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (X : GL (Fin D) ℂ) :
    IsMPU (MPOTensor.virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) U
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :=
  hU.virtualSandwich _ _ (Units.inv_mul X)

/-- A bond similarity preserves the right source-cut rank of every blocking.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem rightRank_blockOp_virtualSandwich [Fintype α] (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) (L : ℕ) :
    r[(virtualSandwich A U B).blockOp L] = r[U.blockOp L] := by
  rw [blockOp_virtualSandwich A U B hBA L]
  exact rightRank_virtualSandwich A _ B (Units.mk A B (mul_eq_one_comm.mp hBA) hBA).isUnit
    (Units.mk B A hBA (mul_eq_one_comm.mp hBA)).isUnit

/-- A bond similarity preserves the left source-cut rank of every blocking.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem leftRank_blockOp_virtualSandwich [Fintype α] (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ) (hBA : B * A = 1) (L : ℕ) :
    ℓ[(virtualSandwich A U B).blockOp L] = ℓ[U.blockOp L] := by
  rw [blockOp_virtualSandwich A U B hBA L]
  exact leftRank_virtualSandwich A _ B (Units.mk A B (mul_eq_one_comm.mp hBA) hBA).isUnit
    (Units.mk B A hBA (mul_eq_one_comm.mp hBA)).isUnit

/-- The similarity by an invertible matrix `X` preserves the right source-cut rank of every
blocking.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem rightRank_blockOp_virtualSandwich_gl [Fintype α] (X : GL (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    r[(virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) U
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)).blockOp L] = r[U.blockOp L] :=
  rightRank_blockOp_virtualSandwich _ U _ (Units.inv_mul X) L

/-- The similarity by an invertible matrix `X` preserves the left source-cut rank of every
blocking.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804; MD.tex Lemma 1.2. -/
theorem leftRank_blockOp_virtualSandwich_gl [Fintype α] (X : GL (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    ℓ[(virtualSandwich (X : Matrix (Fin D) (Fin D) ℂ) U
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)).blockOp L] = ℓ[U.blockOp L] :=
  leftRank_blockOp_virtualSandwich _ U _ (Units.inv_mul X) L

end MPOTensor
