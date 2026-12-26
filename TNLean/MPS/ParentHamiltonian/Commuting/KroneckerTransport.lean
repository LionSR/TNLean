/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.TupleEquiv
public import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupport

/-!
# Three-site transport of commuting pair matrices

This file contains the finite-dimensional matrix calculation used in the
Appendix B argument to transport two commuting adjacent pair operators through
a tensor cube of an isometry.  The calculation does not depend on the
particular virtual bond operator, but its exported names remain Appendix B
specific because they support that argument.

It also contains the following results.

* `MPSTensor.leftPairLift_toMatrix_reindex`, `MPSTensor.rightPairLift_toMatrix_reindex`: matrix
  coordinates of adjacent pair lifts.
-/

@[expose] public section

section KroneckerTransport

open scoped Matrix BigOperators Kronecker

namespace MPSTensor

/-- A pair matrix on the first two factors, with a possibly different
spectator type. -/
noncomputable def appendixBLeftPairMatrixAux
    {a b s : Type*} [DecidableEq s]
    (B : Matrix (a × a) (b × b) ℂ) :
    Matrix (a × (a × s)) (b × (b × s)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc a a s) (Equiv.prodAssoc b b s)
    (B ⊗ₖ (1 : Matrix s s ℂ))

/-- A pair matrix on the final two factors, with a possibly different
spectator type. -/
noncomputable def appendixBRightPairMatrixAux
    {s a b : Type*} [DecidableEq s]
    (B : Matrix (a × a) (b × b) ℂ) :
    Matrix (s × (a × a)) (s × (b × b)) ℂ :=
  (1 : Matrix s s ℂ) ⊗ₖ B

/-- A square pair matrix on the first two factors. -/
noncomputable abbrev appendixBLeftPairMatrix
    {a : Type*} [DecidableEq a]
    (B : Matrix (a × a) (a × a) ℂ) :=
  appendixBLeftPairMatrixAux (s := a) B

/-- A square pair matrix on the final two factors. -/
noncomputable abbrev appendixBRightPairMatrix
    {a : Type*} [DecidableEq a]
    (B : Matrix (a × a) (a × a) ℂ) :=
  appendixBRightPairMatrixAux (s := a) B

/-- The matrix `B ⊗ S` of a pair matrix on the first two factors and a matrix on the third, with
right-associated indices. -/
private noncomputable def pairTensor {a b c d s t : Type*} (B : Matrix (a × b) (c × d) ℂ)
    (S : Matrix s t ℂ) : Matrix (a × (b × s)) (c × (d × t)) ℂ :=
  (B ⊗ₖ S).submatrix (Equiv.prodAssoc a b s).symm (Equiv.prodAssoc c d t).symm

private theorem pairTensor_mul {a b c d e f s t u : Type*} [Fintype c] [Fintype d] [Fintype t]
    (B : Matrix (a × b) (c × d) ℂ) (S : Matrix s t ℂ) (B' : Matrix (c × d) (e × f) ℂ)
    (S' : Matrix t u ℂ) :
    pairTensor B S * pairTensor B' S' = pairTensor (B * B') (S * S') := by
  rw [pairTensor, pairTensor, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, pairTensor]

private theorem pairTensor_kronecker {a b c d s t : Type*} (P : Matrix a c ℂ) (Q : Matrix b d ℂ)
    (S : Matrix s t ℂ) : pairTensor (P ⊗ₖ Q) S = P ⊗ₖ (Q ⊗ₖ S) :=
  Matrix.kronecker_assoc P Q S

/-- The product of the two transported pair matrices is the tensor-cube sandwich of the product
of the pair matrices: between them `(U† ⊗ U† ⊗ 1)(1 ⊗ U ⊗ U) = (1 ⊗ 1 ⊗ U)(U† ⊗ 1 ⊗ 1)`, and the
two factors on the right act on sites that the adjacent pair matrices leave fixed. -/
private theorem transportedPairProduct_left
    {p v : Type*} [Fintype p] [DecidableEq p] [Fintype v] [DecidableEq v]
    (U : Matrix p v ℂ) (B : Matrix (v × v) (v × v) ℂ) (hU : Uᴴ * U = 1) :
    appendixBLeftPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) *
        appendixBRightPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) =
      U ⊗ₖ (U ⊗ₖ U) * (appendixBLeftPairMatrix B * appendixBRightPairMatrix B) *
        (Uᴴ ⊗ₖ (Uᴴ ⊗ₖ Uᴴ)) := by
  have hCross : pairTensor (Uᴴ ⊗ₖ Uᴴ) (1 : Matrix p p ℂ) * ((1 : Matrix p p ℂ) ⊗ₖ (U ⊗ₖ U)) =
      pairTensor (1 : Matrix (v × v) (v × v) ℂ) U *
        (Uᴴ ⊗ₖ (1 : Matrix (v × v) (v × v) ℂ)) := by
    rw [← Matrix.one_kronecker_one, pairTensor_kronecker, pairTensor_kronecker]
    simp only [← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.mul_one]
  change pairTensor _ (1 : Matrix p p ℂ) * ((1 : Matrix p p ℂ) ⊗ₖ _) =
    _ * (pairTensor B (1 : Matrix v v ℂ) * ((1 : Matrix v v ℂ) ⊗ₖ B)) * _
  calc
    _ = pairTensor ((U ⊗ₖ U) * B) (1 : Matrix p p ℂ) *
          (pairTensor (Uᴴ ⊗ₖ Uᴴ) (1 : Matrix p p ℂ) * ((1 : Matrix p p ℂ) ⊗ₖ (U ⊗ₖ U))) *
          ((1 : Matrix p p ℂ) ⊗ₖ (B * (Uᴴ ⊗ₖ Uᴴ))) := by
      rw [← Matrix.mul_assoc, pairTensor_mul, Matrix.mul_assoc _ (_ ⊗ₖ _),
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc (U ⊗ₖ U)]
    _ = pairTensor ((U ⊗ₖ U) * B) U * (Uᴴ ⊗ₖ (B * (Uᴴ ⊗ₖ Uᴴ))) := by
      rw [hCross, ← Matrix.mul_assoc, pairTensor_mul, Matrix.mul_assoc _ (_ ⊗ₖ _),
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      rw [← pairTensor_kronecker U U U, ← Matrix.mul_assoc, pairTensor_mul,
        Matrix.mul_assoc _ (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem appendixBLeftPairMatrix_conjTranspose {a : Type*} [DecidableEq a]
    (B : Matrix (a × a) (a × a) ℂ) :
    (appendixBLeftPairMatrix B)ᴴ = appendixBLeftPairMatrix Bᴴ := by
  rw [appendixBLeftPairMatrix, appendixBLeftPairMatrixAux, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

private theorem appendixBRightPairMatrix_conjTranspose {a : Type*} [DecidableEq a]
    (B : Matrix (a × a) (a × a) ℂ) :
    (appendixBRightPairMatrix B)ᴴ = appendixBRightPairMatrix Bᴴ := by
  rw [appendixBRightPairMatrix, appendixBRightPairMatrixAux, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  rfl

/-- The product in the reverse order, by taking adjoints. -/
private theorem transportedPairProduct_right
    {p v : Type*} [Fintype p] [DecidableEq p] [Fintype v] [DecidableEq v]
    (U : Matrix p v ℂ) (B : Matrix (v × v) (v × v) ℂ) (hU : Uᴴ * U = 1) :
    appendixBRightPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) *
        appendixBLeftPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) =
      U ⊗ₖ (U ⊗ₖ U) * (appendixBRightPairMatrix B * appendixBLeftPairMatrix B) *
        (Uᴴ ⊗ₖ (Uᴴ ⊗ₖ Uᴴ)) := by
  simpa only [Matrix.conjTranspose_mul, appendixBLeftPairMatrix_conjTranspose,
    appendixBRightPairMatrix_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    congrArg Matrix.conjTranspose (transportedPairProduct_left U Bᴴ hU)

/-- An isometric one-site matrix transports commuting adjacent pair matrices
to commuting adjacent pair matrices on the physical space. -/
theorem appendixB_transportedPairMatrices_comm
    {p v : Type*} [Fintype p] [DecidableEq p]
    [Fintype v] [DecidableEq v]
    (U : Matrix p v ℂ) (B : Matrix (v × v) (v × v) ℂ)
    (hU : Uᴴ * U = 1)
    (hB : appendixBLeftPairMatrix B * appendixBRightPairMatrix B =
      appendixBRightPairMatrix B * appendixBLeftPairMatrix B) :
    appendixBLeftPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) *
        appendixBRightPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) =
      appendixBRightPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) *
        appendixBLeftPairMatrix (((U ⊗ₖ U) * B) * (Uᴴ ⊗ₖ Uᴴ)) := by
  rw [transportedPairProduct_left U B hU, transportedPairProduct_right U B hU, hB]

end MPSTensor

end KroneckerTransport

section PairLiftCoordinates

/-!
## Matrix coordinates of adjacent pair lifts

This file identifies the matrices of the two overlapping lifts of a two-site
linear map in canonical right-associated coordinates.  The first-pair lift is
the Kronecker product of the two-site matrix with the identity, and the
final-pair lift is the identity Kronecker the two-site matrix.
-/

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Matrices of adjacent pair lifts -/

omit [DecidableEq α] [Fintype α] in
/-- Replacing the first pair gives a prescribed triple precisely when the new
pair and untouched final coordinate agree. -/
private theorem replaceAXCfg_eq_iff (sigma tau : (Fin 3 → α)) (alpha : (Fin 2 → α)) :
    replaceAXCfg sigma alpha = tau ↔
      alpha = axPairCfg tau ∧ sigma 2 = tau 2 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg axPairCfg h,
      by simpa [replaceAXCfg] using congrFun h (2 : Fin 3)⟩
  · rintro ⟨rfl, h⟩
    funext k
    fin_cases k <;> simp [replaceAXCfg, axPairCfg, h]

omit [DecidableEq α] [Fintype α] in
/-- Replacing the final pair gives a prescribed triple precisely when the new
pair and untouched initial coordinate agree. -/
private theorem replaceXBCfg_eq_iff (sigma tau : (Fin 3 → α)) (beta : (Fin 2 → α)) :
    replaceXBCfg sigma beta = tau ↔
      beta = xbPairCfg tau ∧ sigma 0 = tau 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg xbPairCfg h,
      by simpa [replaceXBCfg] using congrFun h (0 : Fin 3)⟩
  · rintro ⟨rfl, h⟩
    funext k
    fin_cases k <;> simp [replaceXBCfg, xbPairCfg, h]

/-- Under the canonical two-site and three-site reindexings, the first-pair
action is \(Q\otimes 1\).

This is the homogeneous three-single-site coefficient-space specialization of
the \(AX\) factor action in arXiv:1606.00608, lines 2185--2186 and 2205--2218.
-/
theorem leftPairLift_toMatrix_reindex
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    Matrix.reindex (finThreeArrowEquiv α)
        (finThreeArrowEquiv α)
        (LinearMap.toMatrix' (leftPairLift Q)) =
      appendixBLeftPairMatrix (Matrix.reindex (finTwoArrowEquiv α)
        (finTwoArrowEquiv α) (LinearMap.toMatrix' Q)) := by
  classical
  ext σ τ
  change Q (fun ω ↦
      (Pi.single ((finThreeArrowEquiv α).symm τ) (1 : ℂ) :
        NSiteSpace α 3)
        (replaceAXCfg ((finThreeArrowEquiv α).symm σ) ω))
      (axPairCfg ((finThreeArrowEquiv α).symm σ)) =
    Q (Pi.single ((finTwoArrowEquiv α).symm (τ.1, τ.2.1)) (1 : ℂ))
      ((finTwoArrowEquiv α).symm (σ.1, σ.2.1)) *
        (if σ.2.2 = τ.2.2 then 1 else 0)
  have hslice : (fun ω ↦
      (Pi.single ((finThreeArrowEquiv α).symm τ) (1 : ℂ) : NSiteSpace α 3)
        (replaceAXCfg ((finThreeArrowEquiv α).symm σ) ω)) =
      (if σ.2.2 = τ.2.2 then (1 : ℂ) else 0) •
        (Pi.single ((finTwoArrowEquiv α).symm (τ.1, τ.2.1)) (1 : ℂ) : NSiteSpace α 2) := by
    funext ω
    by_cases h : σ.2.2 = τ.2.2 <;>
      simp [Pi.single_apply, replaceAXCfg_eq_iff, finTwoArrowEquiv, h]
  rw [hslice, map_smul]
  simp [finTwoArrowEquiv]

/-- Under the canonical two-site and three-site reindexings, the final-pair
action is \(1\otimes Q\).

This is the homogeneous three-single-site coefficient-space specialization of
the \(XB\) factor action in arXiv:1606.00608, lines 2185--2186 and 2205--2218.
-/
theorem rightPairLift_toMatrix_reindex
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    Matrix.reindex (finThreeArrowEquiv α)
        (finThreeArrowEquiv α)
        (LinearMap.toMatrix' (rightPairLift Q)) =
      appendixBRightPairMatrix (Matrix.reindex (finTwoArrowEquiv α)
        (finTwoArrowEquiv α) (LinearMap.toMatrix' Q)) := by
  classical
  ext σ τ
  change Q (fun β ↦
      (Pi.single ((finThreeArrowEquiv α).symm τ) (1 : ℂ) :
        NSiteSpace α 3)
        (replaceXBCfg ((finThreeArrowEquiv α).symm σ) β))
      (xbPairCfg ((finThreeArrowEquiv α).symm σ)) =
    (if σ.1 = τ.1 then 1 else 0) *
      Q (Pi.single ((finTwoArrowEquiv α).symm (τ.2.1, τ.2.2)) (1 : ℂ))
        ((finTwoArrowEquiv α).symm (σ.2.1, σ.2.2))
  have hslice : (fun β ↦
      (Pi.single ((finThreeArrowEquiv α).symm τ) (1 : ℂ) : NSiteSpace α 3)
        (replaceXBCfg ((finThreeArrowEquiv α).symm σ) β)) =
      (if σ.1 = τ.1 then (1 : ℂ) else 0) •
        (Pi.single ((finTwoArrowEquiv α).symm (τ.2.1, τ.2.2)) (1 : ℂ) : NSiteSpace α 2) := by
    funext β
    by_cases h : σ.1 = τ.1 <;>
      simp [Pi.single_apply, replaceXBCfg_eq_iff, finTwoArrowEquiv, h]
  rw [hslice, map_smul]
  simp [finTwoArrowEquiv]

/-- The two pair lifts of an operator commute if its two pair matrices do. -/
theorem commute_pairLifts_of_commute_pairMatrices {α : Type*} [Fintype α] [DecidableEq α]
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2)
    (h : Commute
      (appendixBLeftPairMatrix (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
        (LinearMap.toMatrix' Q)))
      (appendixBRightPairMatrix (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
        (LinearMap.toMatrix' Q)))) :
    leftPairLift Q * rightPairLift Q = rightPairLift Q * leftPairLift Q := by
  let e := finThreeArrowEquiv α
  have hmul (F G : NSiteSpace α 3 →ₗ[ℂ] NSiteSpace α 3) :
      Matrix.reindex e e (LinearMap.toMatrix' (F * G)) =
        Matrix.reindex e e (LinearMap.toMatrix' F) *
          Matrix.reindex e e (LinearMap.toMatrix' G) := by
    rw [LinearMap.toMatrix'_mul, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  apply LinearMap.toMatrix'.injective
  apply (Matrix.reindex e e).injective
  rw [hmul, hmul, leftPairLift_toMatrix_reindex, rightPairLift_toMatrix_reindex]
  exact h

end MPSTensor

end PairLiftCoordinates
