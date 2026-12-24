/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Classical.MutualInformation
public import TNLean.MPS.Operator.Defs
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Rank of a diagonal matrix-product-operator cut

For a periodic matrix product operator, split a diagonal physical word into two
consecutive blocks.  The resulting matrix of diagonal coefficients factors
through the space of pairs of virtual indices.  Its ordinary complex rank is
therefore at most the square of the bond dimension.

This is the algebraic part of the classical-diagonal analysis of the estimate
in Proposition 4.5 of arXiv:1606.00608.  Combined with Theorem 4.1 of
arXiv:1704.06507, it gives the stronger classical estimate
$I(X:Y) \leq 2\log D$.  The information-versus-rank theorem is formalized in
`QICLean.Entropy.Classical.MutualInformation`; rank invariance under scalar
normalization is supplied by Mathlib, while scalar extension is proved in
`QICLean.Algebra.Matrix.MatrixRankBaseChange`.

## Main definitions

* `MPOTensor.diagonalCutMatrix`: the matrix whose rows and columns are physical
  words on the two sides of a periodic cut and whose entries are the diagonal
  coefficients of the full MPO.

## Main results

* `MPOTensor.diagonalCutMatrix_rank_le`: the diagonal cut matrix of a periodic
  MPO has rank at most $D^2$.
* `MPOTensor.diagonalCut_classicalMutualInformation_le_two_log`: normalized
  real diagonal coefficients define a joint distribution whose mutual
  information is at most $2\log D$.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace Matrix

variable {D : ℕ} {r c : Type*}

/-- The matrix of trace pairings $(x,y) \mapsto \operatorname{tr}(A_xB_y)$
between two finite families of square matrices. -/
private noncomputable def traceMulMatrix
    (A : r → Matrix (Fin D) (Fin D) ℂ)
    (B : c → Matrix (Fin D) (Fin D) ℂ) : Matrix r c ℂ :=
  fun x y ↦ trace (A x * B y)

/-- A matrix of trace pairings of two families of $D\times D$ matrices has
ordinary complex rank at most $D^2$.

This is the finite-dimensional factorization
$\operatorname{tr}(A_xB_y)=\sum_{a,b}(A_x)_{ab}(B_y)_{ba}$. -/
private theorem rank_traceMulMatrix_le [Finite c]
    (A : r → Matrix (Fin D) (Fin D) ℂ)
    (B : c → Matrix (Fin D) (Fin D) ℂ) :
    (traceMulMatrix A B).rank ≤ D * D := by
  classical
  cases nonempty_fintype c
  let X : Matrix r (Fin D × Fin D) ℂ := fun x ab ↦ A x ab.1 ab.2
  let Y : Matrix (Fin D × Fin D) c ℂ := fun ab y ↦ B y ab.2 ab.1
  have hfactor : traceMulMatrix A B = X * Y := by
    ext x y
    change (∑ i, ∑ j, A x i j * B y j i) =
      ∑ ab : Fin D × Fin D, A x ab.1 ab.2 * B y ab.2 ab.1
    rw [Fintype.sum_prod_type]
  rw [hfactor]
  refine (Matrix.rank_mul_le_left X Y).trans ?_
  simpa using Matrix.rank_le_card_width X

end Matrix

namespace MPOTensor

variable {d D : ℕ}

/-- The matrix of diagonal coefficients across a cut of a periodic MPO.  A row
is a word of length $L$, a column is a word of length $R$, and the corresponding
entry is
$\operatorname{tr}(M^{x_0x_0}\cdots M^{x_{L-1}x_{L-1}}
M^{y_0y_0}\cdots M^{y_{R-1}y_{R-1}})$.

This is the joint-probability matrix when the generated operator on $L+R$
sites is diagonal, positive semidefinite, and normalized. -/
noncomputable def diagonalCutMatrix (M : MPOTensor d D) (L R : ℕ) :
    Matrix (Fin L → Fin d) (Fin R → Fin d) ℂ :=
  fun x y ↦ Matrix.trace
    (evalWord M (List.ofFn x ++ List.ofFn y) (List.ofFn x ++ List.ofFn y))

/-- The ordinary complex rank of the diagonal coefficient matrix across a
periodic MPO cut is at most $D^2$.

This is the virtual-pair factorization used in the classical-diagonal analysis
of Proposition 4.5 of arXiv:1606.00608; see
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_mpdo_mutual_information_bound.pdf>. -/
theorem diagonalCutMatrix_rank_le (M : MPOTensor d D) (L R : ℕ) :
    (diagonalCutMatrix M L R).rank ≤ D * D := by
  classical
  let A : (Fin L → Fin d) → Matrix (Fin D) (Fin D) ℂ :=
    fun x ↦ evalWord M (List.ofFn x) (List.ofFn x)
  let B : (Fin R → Fin d) → Matrix (Fin D) (Fin D) ℂ :=
    fun y ↦ evalWord M (List.ofFn y) (List.ofFn y)
  have hfactor : diagonalCutMatrix M L R = Matrix.traceMulMatrix A B := by
    ext x y
    simp [diagonalCutMatrix, Matrix.traceMulMatrix, A, B, evalWord_append]
  rw [hfactor]
  exact Matrix.rank_traceMulMatrix_le A B

/-- **Classical diagonal-MPO cut estimate.** Let `W` be the real diagonal
coefficient matrix of a periodic MPO cut, let `Z > 0` be its total mass, and
let `P = Z⁻¹ • W` be the normalized joint distribution. Then the classical
mutual information of `P` is at most `2 * log D`.

This is the formal assembly of Riazanov--Vyalyi, Theorem 4.1
(arXiv:1704.06507), with the diagonal cut factorization supporting
arXiv:1606.00608, Proposition 4.5. This statement does not concern unrestricted
quantum mutual information.

This conditional form keeps the real coefficient matrix, its normalization,
and its scalar-extension identity as explicit hypotheses.  For a positive
diagonal finite-chain operator they are derived in
`TNLean.MPS.MPDO.Entropy.DiagonalFiniteChain`. -/
theorem diagonalCut_classicalMutualInformation_le_two_log [NeZero D]
    (M : MPOTensor d D) (L R : ℕ)
    (W P : Matrix (Fin L → Fin d) (Fin R → Fin d) ℝ) (Z : ℝ)
    (hP : P.IsJointDistribution) (hZ : 0 < Z)
    (hnorm : P = Z⁻¹ • W)
    (hcut : W.map Complex.ofReal = diagonalCutMatrix M L R) :
    Entropy.classicalMutualInformation P ≤ 2 * Real.log D := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hPrank : P.rank = W.rank := by
    rw [hnorm, Matrix.rank_smul_of_mem_nonZeroDivisors W
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hZ.ne'))]
  have hmap : W.map (algebraMap ℝ ℂ) = W.map Complex.ofReal := rfl
  have hWrank : W.rank ≤ D * D := by
    rw [← Matrix.rank_map_algebraMap (L := ℂ) W, hmap, hcut]
    exact diagonalCutMatrix_rank_le M L R
  have hPrank_pos : 0 < P.rank := by
    rw [← Matrix.finrank_range_mulVecLin, Module.finrank_pos_iff_exists_ne_zero]
    by_contra h
    push Not at h
    have hrange : LinearMap.range P.mulVecLin = ⊥ := by
      ext v
      simp only [Submodule.mem_bot]
      constructor
      · intro hv
        exact congrArg Subtype.val (h ⟨v, hv⟩)
      · rintro rfl
        exact Submodule.zero_mem _
    have hlin : P.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
    have hPzero : P = 0 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_apply', hlin, map_zero]
    rw [hPzero] at hP
    simpa using hP.2
  calc
    Entropy.classicalMutualInformation P ≤ Real.log P.rank :=
      Entropy.classicalMutualInformation_le_log_rank P hP
    _ ≤ Real.log (D * D) :=
      Real.log_le_log (by exact_mod_cast hPrank_pos) (by exact_mod_cast hPrank ▸ hWrank)
    _ = 2 * Real.log D := by
      rw [Real.log_mul hD hD]
      ring

end MPOTensor
