/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ZigzagProduct
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# Ends of the strings of an operator and of its adjoint

For an operator tensor `A` let `Ā` be the tensor of the adjoint operators, whose letters are the
entrywise conjugates of the matrices `A^{ji}`. The structure `MPOTensor.StringEnds A` consists of
positive definite bond matrices `X, Y` whose strings are localized at the two ends and satisfy the
zigzag identities

`A⁽ⁿ⁾ X A⁽ⁿ⁾† Y A⁽ⁿ⁾ = κ A⁽ⁿ⁾`,  `Ā⁽ⁿ⁾ X̄ Ā⁽ⁿ⁾† Ȳ Ā⁽ⁿ⁾ = κ' Ā⁽ⁿ⁾`.

String ends multiply: the constants of a product tensor are the products of the constants.

## Main definitions

* `MPOTensor.StringEnds`.

## Main results

* `MPOTensor.StringEnds.mulTensor`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D D₁ D₂ : ℕ}

/-- The entrywise conjugate of a matrix. -/
noncomputable abbrev conjMat {m n : Type*} (X : Matrix m n ℂ) : Matrix m n ℂ :=
  X.map (starRingEnd ℂ)

/-- The entrywise conjugate of a product. -/
theorem conjMat_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) :
    conjMat (M * N) = conjMat M * conjMat N := Matrix.map_mul

theorem conjMat_conjTranspose {m n : Type*} (M : Matrix m n ℂ) :
    conjMat Mᴴ = (conjMat M)ᴴ := by ext; simp

theorem conjMat_smul_ofReal {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    conjMat ((r : ℂ) • M) = (r : ℂ) • conjMat M := by ext; simp

theorem conjMat_sum {ι m n : Type*} (s : Finset ι) (M : ι → Matrix m n ℂ) :
    conjMat (∑ i ∈ s, M i) = ∑ i ∈ s, conjMat (M i) := by
  ext; simp [Matrix.sum_apply]

theorem _root_.Matrix.PosDef.conjMat {n : Type*} {X : Matrix n n ℂ} (hX : X.PosDef) :
    (conjMat X).PosDef := by
  have h := hX.transpose
  rwa [← hX.isHermitian.eq, show Xᴴᵀ = MPOTensor.conjMat X from rfl] at h

open scoped Matrix.Norms.L2Operator in
/-- The open operators of a tensor are uniformly bounded. -/
def IsBounded (A : MPOTensor d D) : Prop := ∃ c : ℝ, ∀ n, ‖openOp A n‖ ≤ c

open scoped Matrix.Norms.L2Operator in
theorem _root_.Matrix.l2_opNorm_ampliate_le {Z S T : Type*} [Fintype Z] [DecidableEq Z] [Fintype S]
    [DecidableEq S] [Finite T] [DecidableEq T] (e : Z ≃ S × T) (M : Matrix S S ℂ) :
    ‖ampliate e M‖ ≤ ‖M‖ := by
  have := Fintype.ofFinite T
  rcases isEmpty_or_nonempty T with _ | _
  · have : IsEmpty Z := e.isEmpty
    rw [Matrix.ext (N := 0) (M := ampliate e M) fun x => isEmptyElim x, norm_zero]
    exact norm_nonneg _
  exact (Matrix.l2_opNorm_submatrix_le_of_injective _ e.injective e.injective).trans
    (Matrix.l2_opNorm_kronecker_one M).le

open scoped Matrix.Norms.L2Operator in
theorem IsBounded.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂} (hA : IsBounded A)
    (hB : IsBounded B) : IsBounded (MPOTensor.mulTensor A B) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a * b, fun n => ?_⟩
  set P := pairBond D₁ D₂ (Fin n → Fin d)
  have h : openOp (MPOTensor.mulTensor A B) n =
      ((openOp (MPOTensor.mulTensor A B) n).submatrix P P).submatrix P.symm P.symm := by
    ext; simp
  rw [h, openOp_mulTensor]
  refine (Matrix.l2_opNorm_submatrix_le_of_injective _ P.symm.injective P.symm.injective).trans
    ((Matrix.l2_opNorm_mul _ _).trans ?_)
  exact mul_le_mul ((Matrix.l2_opNorm_ampliate_le _ _).trans (ha n))
    ((Matrix.l2_opNorm_ampliate_le _ _).trans (hb n)) (norm_nonneg _)
    ((norm_nonneg _).trans (ha n))

/-- Positive definite bond matrices at the two ends of the strings of `A` and of the adjoint
tensor `Ā`, with the constants of the zigzag identities. -/
structure StringEnds (A : MPOTensor d D) where
  /-- the matrix at the end of the string of `A A†` -/
  X : Matrix (Fin D) (Fin D) ℂ
  /-- the matrix at the end of the string of `A† A` -/
  Y : Matrix (Fin D) (Fin D) ℂ
  /-- the constant of the zigzag identity of `A` -/
  κ : ℂ
  /-- the constant of the zigzag identity of `Ā` -/
  κ' : ℂ
  isBounded : IsBounded A
  posDef_X : X.PosDef
  posDef_Y : Y.PosDef
  left : IsLeftLocalized A X
  right : IsLeftLocalized (daggerTensor A) Y
  zigzag : IsZigzag A X Y κ
  left' : IsLeftLocalized (physicalAdjointTensor A) (conjMat X)
  right' : IsLeftLocalized (daggerTensor (physicalAdjointTensor A)) (conjMat Y)
  zigzag' : IsZigzag (physicalAdjointTensor A) (conjMat X) (conjMat Y) κ'

/-! ### Localization of products -/

/-- `X, X' ↦ X ⊗ X'` as a bilinear map. -/
noncomputable def pairMatrixₗ (D₁ D₂ : ℕ) : Matrix (Fin D₁) (Fin D₁) ℂ →ₗ[ℂ] Matrix (Fin D₂) (Fin
    D₂) ℂ →ₗ[ℂ]
    Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) ℂ :=
  LinearMap.mk₂ ℂ productBoundary
    (fun _ _ _ => by ext; simp [productBoundary, add_mul])
    (fun _ _ _ => by ext; simp [productBoundary, mul_assoc])
    (fun _ _ _ => by ext; simp [productBoundary, mul_add])
    (fun _ _ _ => by ext; simp [productBoundary, mul_left_comm])

theorem pairMatrix_mul (X M : Matrix (Fin D₁) (Fin D₁) ℂ) (X' M' : Matrix (Fin D₂) (Fin D₂) ℂ) :
    productBoundary X X' * productBoundary M M' = productBoundary (X * M) (X' * M') := by
  rw [productBoundary, productBoundary, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]; rfl

theorem conjTranspose_pairMatrix (X : Matrix (Fin D₁) (Fin D₁) ℂ)
    (X' : Matrix (Fin D₂) (Fin D₂) ℂ) : (productBoundary X X')ᴴ = productBoundary Xᴴ X'ᴴ := by
  rw [productBoundary, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]; rfl

theorem mulTensor_eq_sum_pairMatrix (A : MPOTensor d D₁) (B : MPOTensor d D₂) (i k : Fin d) :
    mulTensor A B (i, k) = ∑ j, productBoundary (A (i, j)) (B (j, k)) := by
  ext x y
  simp [productBoundary, Matrix.sum_apply]

theorem gramEnd_mulTensor_pairMatrix (A : MPOTensor d D₁) (B : MPOTensor d D₂)
    (p : Fin d × Fin d) (M : Matrix (Fin D₁) (Fin D₁) ℂ) (M' : Matrix (Fin D₂) (Fin D₂) ℂ) :
    gramEnd (MPOTensor.mulTensor A B) p (productBoundary M M') =
    ∑ q, pairMatrixₗ D₁ D₂ (A (p.1, q.1) * M * (A (p.2, q.2))ᴴ) (gramEnd B q M') := by
  simp only [gramEnd_apply, mulTensor_eq_sum_pairMatrix, Matrix.conjTranspose_sum, Matrix.sum_mul,
    Matrix.mul_sum, conjTranspose_pairMatrix, pairMatrix_mul, map_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- The left end of the string of a product. -/
theorem IsLocalizedAt.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X : Matrix (Fin D₁) (Fin D₁) ℂ} {X' : Matrix (Fin D₂) (Fin D₂) ℂ} {k l : ℕ}
    (hA : IsLocalizedAt (gramEnd A) X k) (hB : IsLocalizedAt (gramEnd B) X' l) :
    IsLocalizedAt (gramEnd (mulTensor A B)) (productBoundary X X') (k + l) :=
  IsLocalizedAt.pairing (t := pairMatrixₗ D₁ D₂)
    (fun p q M => A (p.1, q.1) * M * (A (p.2, q.2))ᴴ)
    (gramEnd_mulTensor_pairMatrix A B)
    (fun p M => (gramEnd_apply A p M).symm) hA hB

theorem IsStableAt.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X : Matrix (Fin D₁) (Fin D₁) ℂ} {X' : Matrix (Fin D₂) (Fin D₂) ℂ} {l : ℕ}
    (hA : ∑ i, gramEnd A (i, i) X = (d : ℂ) • X)
    (hB : IsLocalizedAt (gramEnd B) X' l) :
    IsStableAt (gramEnd (mulTensor A B)) (productBoundary X X') l :=
  IsStableAt.pairing (t := pairMatrixₗ D₁ D₂)
    (fun p q M => A (p.1, q.1) * M * (A (p.2, q.2))ᴴ)
    (gramEnd_mulTensor_pairMatrix A B)
    (fun p M => (gramEnd_apply A p M).symm) hA hB

theorem IsLeftLocalized.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X : Matrix (Fin D₁) (Fin D₁) ℂ} {X' : Matrix (Fin D₂) (Fin D₂) ℂ} (hA : IsLeftLocalized A X)
    (hB : IsLeftLocalized B X') : IsLeftLocalized (mulTensor A B) (productBoundary X X') := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨l, hl⟩ := hB
  exact ⟨k + l, hk.mulTensor hl⟩

theorem gramEnd_daggerTensor_mulTensor_pairMatrix (A : MPOTensor d D₁) (B : MPOTensor d D₂)
    (p : Fin d × Fin d) (M' : Matrix (Fin D₂) (Fin D₂) ℂ) (M : Matrix (Fin D₁) (Fin D₁) ℂ) :
    gramEnd (daggerTensor (MPOTensor.mulTensor A B)) p (productBoundary M M') =
    ∑ q, pairMatrixₗ D₁ D₂ (gramEnd (daggerTensor A) q M)
      (daggerTensor B (p.1, q.1) * M' * (daggerTensor B (p.2, q.2))ᴴ) := by
  have h : ∀ {D : ℕ} (A : MPOTensor d D) (i j), daggerTensor A (i, j) = (A (j, i))ᴴ :=
    fun _ _ _ => rfl
  simp only [gramEnd_apply, h, mulTensor_eq_sum_pairMatrix, Matrix.conjTranspose_sum,
    Matrix.sum_mul, Matrix.conjTranspose_conjTranspose, LinearMap.sum_apply,
    Matrix.mul_sum, conjTranspose_pairMatrix, pairMatrix_mul, map_sum, Fintype.sum_prod_type]
  conv_lhs => enter [2, l]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  rfl

/-- The right end of the string of a product. -/
theorem IsLocalizedAt.daggerTensor_mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {Y : Matrix (Fin D₁) (Fin D₁) ℂ} {Y' : Matrix (Fin D₂) (Fin D₂) ℂ}
    {k l : ℕ} (hA : IsLocalizedAt (gramEnd (daggerTensor A)) Y k)
    (hB : IsLocalizedAt (gramEnd (daggerTensor B)) Y' l) :
    IsLocalizedAt (gramEnd (daggerTensor (MPOTensor.mulTensor A B))) (productBoundary Y Y') (l + k)
        :=
  IsLocalizedAt.pairing (t := (pairMatrixₗ D₁ D₂).flip)
    (fun p q M => daggerTensor B (p.1, q.1) * M * (daggerTensor B (p.2, q.2))ᴴ)
    (gramEnd_daggerTensor_mulTensor_pairMatrix A B)
    (fun p M => (gramEnd_apply (daggerTensor B) p M).symm) hB hA

theorem IsStableAt.daggerTensor_mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {Y : Matrix (Fin D₁) (Fin D₁) ℂ} {Y' : Matrix (Fin D₂) (Fin D₂) ℂ}
    {k : ℕ} (hA : IsLocalizedAt (gramEnd (daggerTensor A)) Y k)
    (hB : ∑ i, gramEnd (daggerTensor B) (i, i) Y' = (d : ℂ) • Y') :
    IsStableAt (gramEnd (daggerTensor (MPOTensor.mulTensor A B))) (productBoundary Y Y') k :=
  IsStableAt.pairing (t := (pairMatrixₗ D₁ D₂).flip)
    (fun p q M => daggerTensor B (p.1, q.1) * M * (daggerTensor B (p.2, q.2))ᴴ)
    (gramEnd_daggerTensor_mulTensor_pairMatrix A B)
    (fun p M => (gramEnd_apply (daggerTensor B) p M).symm) hB hA

theorem IsLeftLocalized.daggerTensor_mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {Y : Matrix (Fin D₁) (Fin D₁) ℂ} {Y' : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : IsLeftLocalized (daggerTensor A) Y) (hB : IsLeftLocalized (daggerTensor B) Y') :
    IsLeftLocalized (daggerTensor (MPOTensor.mulTensor A B)) (productBoundary Y Y') := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨l, hl⟩ := hB
  exact ⟨l + k, hk.daggerTensor_mulTensor hl⟩

/-! ### Relabelling the bond -/

theorem wordMap_gramEnd_submatrix (A : MPOTensor d D₁) (e : Fin D₂ ≃ Fin D₁)
    (w : List (Fin d × Fin d)) (X : Matrix (Fin D₁) (Fin D₁) ℂ) :
    wordMap (gramEnd fun p => (A p).submatrix e e) w (X.submatrix e e) =
      (wordMap (gramEnd A) w X).submatrix e e := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, ih, wordMap_cons, gramEnd_apply, gramEnd_apply]
    simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    ext a b
    simp [Matrix.sum_apply]

theorem IsLocalizedAt.submatrix {A : MPOTensor d D₁} {X : Matrix (Fin D₁) (Fin D₁) ℂ}
    {k : ℕ} (h : IsLocalizedAt (gramEnd A) X k) (e : Fin D₂ ≃ Fin D₁) :
    IsLocalizedAt (gramEnd fun p => (A p).submatrix e e) (X.submatrix e e) k := by
  intro w v hw
  rw [wordMap_gramEnd_submatrix, wordMap_gramEnd_submatrix, h w v hw]
  split_ifs <;> rfl

theorem IsStableAt.submatrix {A : MPOTensor d D₁} {X : Matrix (Fin D₁) (Fin D₁) ℂ}
    {k : ℕ} (h : IsStableAt (gramEnd A) X k) (e : Fin D₂ ≃ Fin D₁) :
    IsStableAt (gramEnd fun p => (A p).submatrix e e) (X.submatrix e e) k := by
  intro w hw
  have he (i : Fin d) := wordMap_gramEnd_submatrix A e (w ++ [(i, i)]) X
  simp only [wordMap_append, wordMap_cons, wordMap_nil, one_apply_eq_self] at he
  simp only [he, wordMap_gramEnd_submatrix]
  ext a b
  simpa [Matrix.sum_apply] using congrArg (fun M => M (e a) (e b)) (h w hw)

theorem IsLeftLocalized.submatrix {A : MPOTensor d D₁} {X : Matrix (Fin D₁) (Fin D₁) ℂ}
    (h : IsLeftLocalized A X) (e : Fin D₂ ≃ Fin D₁) :
    IsLeftLocalized (fun p => (A p).submatrix e e) (X.submatrix e e) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.submatrix e⟩

theorem IsZigzag.submatrix {A : MPOTensor d D₁} {X Y : Matrix (Fin D₁) (Fin D₁) ℂ} {κ : ℂ}
    (h : IsZigzag A X Y κ) (e : Fin D₂ ≃ Fin D₁) :
    IsZigzag (fun p => (A p).submatrix e e) (X.submatrix e e) (Y.submatrix e e) κ := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n hn => ?_⟩
  let f : Fin D₂ × (Fin n → Fin d) ≃ Fin D₁ × (Fin n → Fin d) := e.prodCongr (Equiv.refl _)
  have h1 : openOp (fun p => (A p).submatrix e e) n = (openOp A n).submatrix f f :=
    openOp_submatrix_equiv A e n
  have h2 : ∀ Z : Matrix (Fin D₁) (Fin D₁) ℂ,
      (Z.submatrix e e ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) =
        (Z ⊗ₖ 1).submatrix f f := fun Z => by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    simp [f]
  rw [openGram, h1, h2, h2, Matrix.conjTranspose_submatrix]
  simp only [Matrix.submatrix_mul_equiv]
  exact congrArg (fun M => M.submatrix f f) (hk n hn)

theorem conjMat_pairMatrix (X : Matrix (Fin D₁) (Fin D₁) ℂ) (X' : Matrix (Fin D₂) (Fin D₂) ℂ) :
    conjMat (productBoundary X X') =
      (productBoundary (conjMat X') (conjMat X)).submatrix (productBondSwapEquiv D₁ D₂)
        (productBondSwapEquiv D₁ D₂) := by
  ext x y
  simp only [Matrix.map_apply, productBoundary, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    map_mul, productBondSwapEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- **String ends of a product.** -/
noncomputable def StringEnds.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    (S : StringEnds A) (T : StringEnds B) : StringEnds (mulTensor A B) where
  X := productBoundary S.X T.X
  Y := productBoundary S.Y T.Y
  κ := S.κ * T.κ
  κ' := T.κ' * S.κ'
  isBounded := S.isBounded.mulTensor T.isBounded
  posDef_X := (S.posDef_X.kronecker T.posDef_X).submatrix finProdFinEquiv.symm.injective
  posDef_Y := (S.posDef_Y.kronecker T.posDef_Y).submatrix finProdFinEquiv.symm.injective
  left := S.left.mulTensor T.left
  right := S.right.daggerTensor_mulTensor T.right
  zigzag := S.zigzag.mulTensor T.zigzag S.right.isRightLocalized T.left
  left' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix]
    exact (T.left'.mulTensor S.left').submatrix _
  right' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix]
    exact (T.right'.daggerTensor_mulTensor S.right').submatrix _
  zigzag' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix, conjMat_pairMatrix]
    exact (T.zigzag'.mulTensor S.zigzag' T.right'.isRightLocalized S.left').submatrix _

/-! ### Exact fixed points -/

theorem IsZigzag.congr {A : MPOTensor d D} {X Y X₁ Y₁ : Matrix (Fin D) (Fin D) ℂ} {κ : ℂ}
    (h : IsZigzag A X Y κ)
    (hX : ∃ k, ∀ w : List (Fin d × Fin d), k ≤ w.length →
      wordMap (gramEnd A) w X₁ = wordMap (gramEnd A) w X)
    (hY : ∃ k, ∀ w : List (Fin d × Fin d), k ≤ w.length →
      wordMap (gramEnd (daggerTensor A)) w Y₁ = wordMap (gramEnd (daggerTensor A)) w Y) :
    IsZigzag A X₁ Y₁ κ := by
  obtain ⟨k₀, h⟩ := h
  obtain ⟨k₁, hX⟩ := hX
  obtain ⟨k₂, hY⟩ := hY
  refine ⟨max k₀ (max k₁ k₂), fun n hn => ?_⟩
  have h1 : openGram A X₁ n = openGram A X n := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    rw [openGram_eq_wordMap, openGram_eq_wordMap, hX _ (by simp; lia)]
  have h2 : openCogram A Y₁ n = openCogram A Y n := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    rw [openCogram_eq_wordMap, openCogram_eq_wordMap, hY _ (by simp; lia)]
  rw [h1, ← h n (by lia), openGram_mul_eq, openGram_mul_eq, h2]

theorem sum_gramEnd_physicalAdjointTensor (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, gramEnd (physicalAdjointTensor A) (i, i) (conjMat X) =
      conjMat (∑ i, gramEnd A (i, i) X) := by
  rw [sum_gramEnd, sum_gramEnd, conjMat_sum, ← (Equiv.prodComm (Fin d) (Fin d)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjMat_mul, conjMat_mul, conjMat_conjTranspose]
  rfl

theorem sum_gramEnd_daggerTensor (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, gramEnd (daggerTensor A) (i, i) Y = ∑ p, (A p)ᴴ * Y * A p := by
  rw [sum_gramEnd, sum_daggerTensor_mul_mul]

theorem daggerTensor_physicalAdjointTensor (A : MPOTensor d D) :
    daggerTensor (physicalAdjointTensor A) = physicalAdjointTensor (daggerTensor A) := by
  ext ⟨i, j⟩ a b
  rfl

/-- The average `d⁻¹ ∑_i E_{ii}` over one site of the string of `A A†`. -/
noncomputable def siteAverage (A : MPOTensor d D) : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  (d : ℂ)⁻¹ • ∑ i, gramEnd A (i, i)

theorem posSemidef_siteAverage_pow (A : MPOTensor d D) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.PosSemidef) (k : ℕ) : ((siteAverage A ^ k) X).PosSemidef := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, siteAverage, LinearMap.smul_apply, LinearMap.sum_apply,
      sum_gramEnd]
    exact (Matrix.posSemidef_sum _ fun p _ => ih.mul_mul_conjTranspose_same (A p)).smul
      (by positivity)

theorem conjMat_siteAverage_pow (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    conjMat ((siteAverage A ^ k) X) = (siteAverage (physicalAdjointTensor A) ^ k) (conjMat X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih, siteAverage, siteAverage,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      sum_gramEnd_physicalAdjointTensor]
    ext a b
    simp

/-- **Exact fixed points.** Averaging the sites beyond the ends of the strings replaces `X` and `Y`
by positive semidefinite fixed points with the same zigzag identities. -/
theorem StringEnds.exists_fixed [NeZero d] {A : MPOTensor d D} (S : StringEnds A) :
    ∃ X Y : Matrix (Fin D) (Fin D) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧
      ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X ∧ ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y ∧
      IsZigzag A X Y S.κ ∧ IsZigzag (physicalAdjointTensor A) (conjMat X) (conjMat Y) S.κ' := by
  obtain ⟨k₁, h₁⟩ := IsLocalized.exists_fixed S.left
  obtain ⟨k₂, h₂⟩ := IsLocalized.exists_fixed S.right
  obtain ⟨k₃, h₃⟩ := IsLocalized.exists_fixed S.left'
  obtain ⟨k₄, h₄⟩ := IsLocalized.exists_fixed S.right'
  let k := k₁ + k₂ + k₃ + k₄
  refine ⟨(siteAverage A ^ k) S.X, (siteAverage (daggerTensor A) ^ k) S.Y,
    posSemidef_siteAverage_pow A S.posDef_X.posSemidef k,
    posSemidef_siteAverage_pow _ S.posDef_Y.posSemidef k, ?_, ?_, ?_, ?_⟩
  · rw [← sum_gramEnd]
    exact (h₁ k (by lia)).1
  · rw [← sum_gramEnd_daggerTensor]
    exact (h₂ k (by lia)).1
  · exact S.zigzag.congr ⟨k₁, (h₁ k (by lia)).2⟩ ⟨k₂, (h₂ k (by lia)).2⟩
  · rw [conjMat_siteAverage_pow, conjMat_siteAverage_pow, ← daggerTensor_physicalAdjointTensor]
    exact S.zigzag'.congr ⟨k₃, (h₃ k (by lia)).2⟩ ⟨k₄, (h₄ k (by lia)).2⟩

end MPOTensor
