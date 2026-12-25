/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.TupleEquiv
public import TNLean.MPS.Operator.DensityOperator.ZCL

/-!
# Physical closures of MPO tensors

This file defines the length-$N$ physical operator obtained by contracting an
arbitrary virtual operator into a chain of MPO tensors while leaving the
physical legs open. It also provides the one-site, two-site, and three-site
specializations used in arXiv:1606.00608.

Physical closure is an algebraic construction. It does not assert literal
idempotence of the physical-trace transfer, source zero correlation length
(`MPOTensor.IsSourceZCL`), or doubled-index zero correlation length
(`MPSTensor.IsTransferIdempotent`).

## Main definitions

* `MPOTensor.physCloseN`: the length-$N$ physical closure.
* `MPOTensor.physClose1`, `MPOTensor.physClose2`, `MPOTensor.physClose3`: the
  one-site, two-site, and three-site specializations.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  lines 638--657 and Proposition C.7
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-! ### Physical operators of arbitrary length -/

/-- The length-$N$ physical operator obtained by contracting an arbitrary
virtual operator $X$ into a chain of $N$ copies of an MPO tensor while leaving
the physical legs open:

For configurations $\sigma$ and $\tau$, its coefficient is
$\operatorname{tr}(M^{\sigma_0\tau_0}\cdots
M^{\sigma_{N-1}\tau_{N-1}}X)$.

The displayed order chooses the cut of the cyclic virtual contraction just
before the first site, so that $X$ follows the last site. For $N=1,2$, this is
the physical closure constructed in arXiv:1606.00608, lines 638--654 and used
in Definition 4.1, line 657. When $M=\mathcal K$, the cases $N=2,3$ are the
operators $\mathcal K_2(X)$ and $\mathcal K_3(X)$ in Proposition C.7,
lines 1510--1516. -/
noncomputable def physCloseN (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin N → α) (Fin N → α) ℂ where
  toFun X := Matrix.of fun σ τ =>
    Matrix.trace (evalWord M (List.ofFn σ) (List.ofFn τ) * X)
  map_add' X Y := by
    ext σ τ
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext σ τ
    simp [Matrix.trace_smul]

@[simp] lemma physCloseN_apply (M : MPTensor (α × α) (Fin D)) (N : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) (σ τ : Fin N → α) :
    physCloseN M N X σ τ =
      Matrix.trace (evalWord M (List.ofFn σ) (List.ofFn τ) * X) :=
  rfl

/-- Closing the virtual boundary by the identity matrix gives the periodic MPO
operator.

Source: arXiv:1606.00608, lines 638--654 and Definition 4.1. -/
theorem physCloseN_identity_eq_mpo (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    physCloseN M N (1 : Matrix (Fin D) (Fin D) ℂ) = mpo M N := by
  ext σ τ
  simp [mpoMatrixEntry]

/-! ### The one-site physical operator -/

/-- The **one-site physical operator** as a linear map in the virtual operator
`X`: contract `X : D × D` into a single copy of the tensor with the physical legs
open, giving `(physClose1 M X) i j = tr(M^{ij} X)` (figure MPDO_XM of
arXiv:1606.00608). -/
noncomputable def physClose1 (M : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := Matrix.of fun i j => Matrix.trace (M (i, j) * X)
  map_add' X Y := by
    ext i j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i j
    simp [Matrix.trace_smul]

@[simp] lemma physClose1_apply (M : MPTensor (α × α) (Fin D)) (X : Matrix (Fin D) (Fin D) ℂ)
    (i j : α) : physClose1 M X i j = Matrix.trace (M (i, j) * X) := rfl

/-- The one-site closure is a linear combination of the physical slices. -/
theorem physClose1_eq_sum_physicalSlice (K : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    physClose1 K X = ∑ b, ∑ a, X a b • physicalSlice K b a := by
  ext i j
  simp [Matrix.trace, Matrix.mul_apply, Matrix.sum_apply, physicalSlice, mul_comm]

/-- The trace of the one-site physical closure is the trace pairing with the
physical-trace transfer.

Source: arXiv:1606.00608, Definition 4.1, line 657, and lines 1333--1340. -/
theorem trace_physClose1_eq [Fintype α] (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (physClose1 M X) = Matrix.trace (physTraceTransfer M * X) := by
  rw [physTraceTransfer, Finset.sum_mul, Matrix.trace_sum]
  rfl

/-- Under the canonical equivalence between one-site configurations and
physical indices, the length-one closure is `physClose1`. This is the one-site
operator in arXiv:1606.00608, Definition 4.1, line 657 and figure MPDO_XM. -/
theorem physCloseN_one_eq_physClose1 (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.funUnique (Fin 1) α)
        (Equiv.funUnique (Fin 1) α)).toLinearMap ∘ₗ physCloseN M 1 =
      physClose1 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv]

/-! ### The two-site physical operator -/

/-- The **two-site physical operator** as a linear map in the virtual operator
`X`: contract `X : D × D` into two copies of the tensor with all four physical
legs open, giving `(physClose2 M X) (i₁,i₂) (j₁,j₂) = tr(M^{i₁j₁} M^{i₂j₂} X)`
(figure MPDO_XMM of arXiv:1606.00608). -/
noncomputable def physClose2 (M : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (α × α) (α × α) ℂ where
  toFun X := Matrix.of fun i j => Matrix.trace (M (i.1, j.1) * M (i.2, j.2) * X)
  map_add' X Y := by
    ext i j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i j
    simp [Matrix.trace_smul]

@[simp] lemma physClose2_apply (M : MPTensor (α × α) (Fin D)) (X : Matrix (Fin D) (Fin D) ℂ)
    (i j : α × α) :
    physClose2 M X i j = Matrix.trace (M (i.1, j.1) * M (i.2, j.2) * X) := rfl

/-- The trace of the two-site physical closure is the trace pairing with the
square of the physical-trace transfer.

Source: arXiv:1606.00608, Definition 4.1, line 657, and lines 1333--1340. -/
theorem trace_physClose2_eq [Fintype α] (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (physClose2 M X) =
      Matrix.trace (physTraceTransfer M * physTraceTransfer M * X) := by
  change (∑ p : α × α, Matrix.trace (M (p.1, p.1) * M (p.2, p.2) * X)) = _
  rw [Fintype.sum_prod_type]
  simp only [physTraceTransfer, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]

/-- Under the canonical equivalence between two-site configurations and pairs
of physical indices, the length-two closure is `physClose2`. This is the
two-site operator constructed in arXiv:1606.00608, lines 638--654 and used in
Definition 4.1, line 657. When $M=\mathcal K$, it is $\mathcal K_2(X)$ in
Proposition C.7, lines 1510--1516. -/
theorem physCloseN_two_eq_physClose2 (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (finTwoArrowEquiv α)
        (finTwoArrowEquiv α)).toLinearMap ∘ₗ physCloseN M 2 =
      physClose2 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv, finTwoArrowEquiv_symm_apply]

/-! ### The three-site physical operator -/

/-- The **three-site physical operator** as a linear map in the virtual operator
$X$. Its physical indices are right-associated as `α × (α × α)`,
and its coefficients are
\[
  M_3(X)_{(i_0,(i_1,i_2)),(j_0,(j_1,j_2))}
  = \operatorname{tr}(M^{i_0j_0}M^{i_1j_1}M^{i_2j_2}X).
\]

When $M=\mathcal K$, this is the operator $\mathcal K_3(X)$ of
arXiv:1606.00608, Proposition C.7, lines 1510--1516. -/
noncomputable def physClose3 (M : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (α × (α × α)) (α × (α × α)) ℂ where
  toFun X := Matrix.of fun i j =>
    Matrix.trace (M (i.1, j.1) * M (i.2.1, j.2.1) * M (i.2.2, j.2.2) * X)
  map_add' X Y := by
    ext i j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i j
    simp [Matrix.trace_smul]

/-- Coefficient formula for the right-associated three-site physical closure.
For $M=\mathcal K$, this is $\mathcal K_3(X)$ in arXiv:1606.00608,
Proposition C.7, lines 1510--1516. -/
@[simp] lemma physClose3_apply (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ)
    (i j : α × (α × α)) :
    physClose3 M X i j =
      Matrix.trace (M (i.1, j.1) * M (i.2.1, j.2.1) * M (i.2.2, j.2.2) * X) :=
  rfl

/-- Under the canonical right-associated identification of three-site
configurations with triples of physical indices, the general length-three
closure is `physClose3`. For $M=\mathcal K$, this identifies the two forms of
$\mathcal K_3(X)$ in arXiv:1606.00608, Proposition C.7, lines 1510--1516. -/
theorem physCloseN_three_eq_physClose3 (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (finThreeArrowEquiv α)
        (finThreeArrowEquiv α)).toLinearMap ∘ₗ physCloseN M 3 =
      physClose3 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv, Matrix.mul_assoc]

/-! ### The four-site physical operator -/

/-- The four-site physical closure, with the physical indices associated as
`α × (α × (α × α))`. Its coefficient is the virtual trace of
four consecutive tensor matrices followed by the inserted virtual operator.
This is the four-site instance of the open physical contraction used in
arXiv:1606.00608, Definition 4.1, lines 638--657. -/
noncomputable def physClose4 (M : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (α × (α × (α × α))) (α × (α × (α × α))) ℂ where
  toFun X := Matrix.of fun i j =>
    Matrix.trace
      (M (i.1, j.1) * M (i.2.1, j.2.1) * M (i.2.2.1, j.2.2.1) *
        M (i.2.2.2, j.2.2.2) * X)
  map_add' X Y := by
    ext i j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i j
    simp [Matrix.trace_smul]

@[simp] lemma physClose4_apply (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ)
    (i j : α × (α × (α × α))) :
    physClose4 M X i j =
      Matrix.trace
        (M (i.1, j.1) * M (i.2.1, j.2.1) * M (i.2.2.1, j.2.2.1) *
          M (i.2.2.2, j.2.2.2) * X) :=
  rfl

/-- Under the canonical right-associated identification of four-site
configurations with quadruples of physical indices, the general length-four
closure is `physClose4`. -/
theorem physCloseN_four_eq_physClose4 (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (_root_.finFourArrowEquiv α)
        (_root_.finFourArrowEquiv α)).toLinearMap ∘ₗ physCloseN M 4 =
      physClose4 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv, Matrix.mul_assoc]

end MPOTensor
