/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Defs
public import QICLean.Kraus.Injectivity
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.Tensor.Words.LetterScaledNormality

/-!
# Dressing a matrix product operator by a diagonal on-site operator

Let `M` be a matrix product operator tensor with periodic operators `O_N`, and let
`c : Fin d → ℂ` be the diagonal of an on-site operator `Δ = diag(c)`. Multiplying the letter
`M^{ij}` by `c j` gives the tensor whose periodic operators are `O_N Δ^{⊗N}`: the on-site
operator acts first, on the input leg. On the doubled-index tensor the dressing rescales every
letter by a scalar, so it preserves normality when `c` has no zero entries.

## Main definitions

* `MPOTensor.mulDiagonal`: the dressed tensor `(M.mulDiagonal c)^{ij} = c j • M^{ij}`.

## Main results

* `MPOTensor.mpo_mulDiagonal`: `mpo (M.mulDiagonal c) N = mpo M N * diag(∏_k c (t k))`.
* `MPOTensor.isNormal_mulDiagonal_iff`: for `c` without zero entries, the dressed
  tensor is normal exactly when the original one is.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Section 4.1, lines 623--630
  (the periodic operator `O_N` of a matrix product operator tensor).
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- **Dressing by a diagonal on-site operator.** The letter `(i, j)` of `M` multiplied by the
diagonal entry `c j` at the input index; the periodic operators are those of `M` followed by
the on-site operator `diag(c)` applied first (`MPOTensor.mpo_mulDiagonal`). -/
def mulDiagonal (M : MPTensor (α × α) (Fin D)) (c : α → ℂ) : MPTensor (α × α) (Fin D) :=
  fun (i, j) ↦ c j • M (i, j)

@[simp] theorem mulDiagonal_apply (M : MPTensor (α × α) (Fin D)) (c : α → ℂ) (i j : α) :
    mulDiagonal M c (i, j) = c j • M (i, j) := rfl

/-- **The periodic operators of a dressed tensor**: `O_N diag(c)^{⊗N}`, where `diag(c)^{⊗N}` is
the diagonal matrix with entry `∏_k c (t k)` at the configuration `t`.

Source: arXiv:1606.00608, lines 623--630 (the periodic operator), with the dressing on the input
leg. -/
theorem mpo_mulDiagonal [Fintype α] [DecidableEq α]
    (M : MPTensor (α × α) (Fin D)) (c : α → ℂ) (N : ℕ) :
    mpo (mulDiagonal M c) N = mpo M N * Matrix.diagonal fun t ↦ ∏ k, c (t k) := by
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry, evalWord_ofFn, mulDiagonal_apply, List.prod_ofFn_smul,
    Matrix.trace_smul, Matrix.mul_diagonal, smul_eq_mul]
  ring

/-- **Dressing by an invertible diagonal on-site operator preserves normality**: every letter
`(i, j)` is rescaled by the nonzero scalar `c j`. -/
theorem isNormal_mulDiagonal_iff (M : MPTensor (α × α) (Fin D)) {c : α → ℂ}
    (hc : ∀ j, c j ≠ 0) :
    Kraus.IsNormal (mulDiagonal M c) ↔ Kraus.IsNormal M := by
  have h : mulDiagonal M c = fun a ↦ c a.2 • M a := by
    funext ⟨i, j⟩
    rfl
  rw [h]
  have key := MPSTensor.isNormal_letterSmul_iff (fun a ↦ hc a.2) M
  exact key

end MPOTensor
