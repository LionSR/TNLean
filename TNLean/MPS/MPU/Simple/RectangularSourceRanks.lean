/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TNLean.MPS.Tensor.Reduction.ReductionBlocking
public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.Operator.Unitary.SourceCuts

/-!
# Source ranks under rectangular reduction

Let $U$ have bond dimension $D$, and let $A$ and $B$ be rectangular matrices
of sizes $E\times D$ and $D\times E$. The tensor $V^{ij}=AU^{ij}B$
satisfies $r[V]\le r[U]$ and $\ell[V]\le\ell[U]$. Each source cut of $V$
is obtained from the corresponding cut of $U$ by multiplication on both sides
by rectangular Kronecker products.

In particular, rectangular reduction cannot increase either source rank.
No equality of ranks is asserted. These inequalities allow the composition
bounds of CPSV17 to pass to a reduced representative before using its exact
rank product.

## Main statements

* `sourceCutM₁_rectangularSandwich`, `sourceCutM₂_rectangularSandwich`:
  the two rectangular multiplication formulas.
* `rightRank_rectangularSandwich_le`, `leftRank_rectangularSandwich_le`:
  monotonicity of the two source ranks.
* `eq_rectangularSandwich_of_isReduction`, `isReduction_blockOp`: a
  rectangular reduction multiplies each letter by its reduction matrices, at
  every common blocking length.
* `rightRank_le_of_isReduction`, `leftRank_le_of_isReduction`: the
  consequences for a rectangular reduction.
* `rightRank_blockOp_le_of_isReduction`,
  `leftRank_blockOp_le_of_isReduction`: the inequalities after common
  blocking.

## References

The source cuts are CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477;
their composition bounds occur in `IndexTh` (ii), lines 837--845.
Rectangular reduction is MGSC18, arXiv:1706.07329v2, Definition following
Proposition 20, `cornerproblem.tex` lines 3137--3139.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {α : Type*} {D E : ℕ}

/-- The second source cut of a rectangular virtual multiplication is
$(A\otimes I_\alpha)M_2(U)(I_\alpha\otimes B)$.
Source: CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem sourceCutM₂_rectangularSandwich [Fintype α] [DecidableEq α]
    (A : Matrix (Fin E) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin E) ℂ) :
    sourceCutM₂ (fun ij => A * U ij * B) =
      (A ⊗ₖ (1 : Matrix α α ℂ)) * sourceCutM₂ U *
        ((1 : Matrix α α ℂ) ⊗ₖ B) := by
  ext ⟨a, i⟩ ⟨j, b⟩
  simp [sourceCutM₂, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Rectangular multiplication on the virtual legs cannot increase the left
source rank. No inverse or one-sided inverse is required.
Source: CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem leftRank_rectangularSandwich_le [Finite α]
    (A : Matrix (Fin E) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin E) ℂ) :
    ℓ[fun ij => A * U ij * B] ≤ ℓ[U] := by
  classical
  cases nonempty_fintype α
  rw [leftRank, sourceCutM₂_rectangularSandwich]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The first source cut of a rectangular virtual multiplication is
$(I_\alpha\otimes B^{\mathsf T})M_1(U)(A^{\mathsf T}\otimes I_\alpha)$.
Source: CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem sourceCutM₁_rectangularSandwich [Fintype α] [DecidableEq α]
    (A : Matrix (Fin E) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin E) ℂ) :
    sourceCutM₁ (fun ij => A * U ij * B) =
      ((1 : Matrix α α ℂ) ⊗ₖ B.transpose) * sourceCutM₁ U *
        (A.transpose ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext ⟨i, b⟩ ⟨a, j⟩
  simp only [sourceCutM₁, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_comm, mul_left_comm]

/-- Rectangular multiplication on the virtual legs cannot increase the right
source rank. No inverse or one-sided inverse is required.
Source: CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem rightRank_rectangularSandwich_le [Finite α]
    (A : Matrix (Fin E) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin E) ℂ) :
    r[fun ij => A * U ij * B] ≤ r[U] := by
  classical
  cases nonempty_fintype α
  rw [rightRank, sourceCutM₁_rectangularSandwich]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A rectangular reduction multiplies every letter by the reduction matrices:
$V^{ij}=AU^{ij}B$. Only the single-letter reduction identities are used.
Source: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20,
`cornerproblem.tex` lines 3137--3139. -/
theorem eq_rectangularSandwich_of_isReduction
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) :
    V = fun ij => A * U ij * B :=
  funext fun ij => by
    simpa [Kraus.evalWord] using (h.evalWord [ij]).symm

/-- A rectangular reduction cannot increase the right source rank.
Sources: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20;
CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem rightRank_le_of_isReduction [Finite α]
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) :
    r[V] ≤ r[U] := by
  rw [eq_rectangularSandwich_of_isReduction h]
  exact rightRank_rectangularSandwich_le A U B

/-- A rectangular reduction cannot increase the left source rank.
Sources: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20;
CPSV17, arXiv:1703.09188, `defnrl`, lines 450--477. -/
theorem leftRank_le_of_isReduction [Finite α]
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) :
    ℓ[V] ≤ ℓ[U] := by
  rw [eq_rectangularSandwich_of_isReduction h]
  exact leftRank_rectangularSandwich_le A U B

/-- A rectangular reduction passes to every common physical blocking, with the
same reduction matrices.
Source: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20,
`cornerproblem.tex` lines 3137--3139. -/
theorem isReduction_blockOp
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) (L : ℕ) :
    MPTensor.IsReduction (U.blockOp L) (V.blockOp L) A B := by
  refine ⟨h.mul_eq_one, fun w ↦ ?_⟩
  simp only [MPTensor.blockOp_eq_reindexPhysical_block, Kraus.evalWord_reindexPhysical,
    Kraus.evalWord_block]
  exact h.evalWord _

/-- A rectangular reduction cannot increase the right source rank after any
common physical blocking.
Sources: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20;
CPSV17, arXiv:1703.09188, `IndexTh` (ii), lines 837--845. -/
theorem rightRank_blockOp_le_of_isReduction [Finite α]
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) (L : ℕ) :
    r[V.blockOp L] ≤ r[U.blockOp L] :=
  rightRank_le_of_isReduction (isReduction_blockOp h L)

/-- A rectangular reduction cannot increase the left source rank after any
common physical blocking.
Sources: MGSC18, arXiv:1706.07329v2, Definition following Proposition 20;
CPSV17, arXiv:1703.09188, `IndexTh` (ii), lines 837--845. -/
theorem leftRank_blockOp_le_of_isReduction [Finite α]
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    {A : Matrix (Fin E) (Fin D) ℂ} {B : Matrix (Fin D) (Fin E) ℂ}
    (h : MPTensor.IsReduction U V A B) (L : ℕ) :
    ℓ[V.blockOp L] ≤ ℓ[U.blockOp L] :=
  leftRank_le_of_isReduction (isReduction_blockOp h L)

end MPOTensor
