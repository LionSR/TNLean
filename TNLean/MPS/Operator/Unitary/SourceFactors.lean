/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.CompactSVD
public import QICLean.Algebra.Unitary.MatrixIsometryEntries
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import TNLean.MPS.Operator.Unitary.SourceCuts
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Source factorizations of a matrix product unitary tensor

This module constructs the six source factors $X_1,Y_1,Z_1,X_2,Y_2,Z_2$ from the two compact
singular-value decompositions of an `MPOTensor`, following arXiv:1703.09188, equations
`eq:sf-svd`--`YZ=1` (lines 479--506).

The first source cut has row order (up physical, right virtual), matching the
external legs of the paper's $X_1$, while the second has row order (left
virtual, up physical), matching the external legs of $X_2$.  Thus the first
source weight is literally $I_d\otimes\rho$. The first factorization is
normalized for this weight; the second is normalized for the ordinary inner
product.

## Main definitions

* `MPOTensor.sourceWeight`: the product-index matrix $I_d\otimes\rho$.
* `MPOTensor.SourceCutSVD`, `MPOTensor.sourceSVD₁`, `MPOTensor.sourceSVD₂`: the two
  product-index compact singular-value decompositions.
* `MPOTensor.SourceFactors`: the six factors together with their source-cut factorizations,
  normalization identities, and right-inverse identities.
* `MPOTensor.sourceGram₁`: the positive normalization matrix for the first source cut.
* `MPOTensor.sourceX₁`, `sourceY₁`, `sourceZ₁`, `sourceX₂`, `sourceY₂`, `sourceZ₂`:
  the six source factors.
* `MPOTensor.sourceFactors`: the factors obtained from compact SVD for a positive-definite
  source weight $\rho$.

## Main results

* `MPOTensor.sourceWeight_posDef`, `MPOTensor.sourceGram₁_posDef`: positivity of the weight
  and first normalization matrix.
* `MPOTensor.sourceX₁_apply`, `sourceY₁_apply`, `sourceZ₁_apply`, `sourceX₂_apply`,
  `sourceY₂_apply`, `sourceZ₂_apply`: stable entry formulas for all six factors.
* `MPOTensor.sourceCutM₁_eq_sourceX₁_mul_sourceY₁`,
  `MPOTensor.sourceCutM₂_eq_sourceX₂_mul_sourceY₂`: the exact source-cut factorizations.
* `MPOTensor.sourceX₁_mul_sourceY₁_apply`, `MPOTensor.sourceX₂_mul_sourceY₂_apply`: the
  entry formulas identifying the two graphical source decompositions with the tensor entries.
* `MPOTensor.sourceX₁_weighted_isometry`, `MPOTensor.sourceX₁_weighted_isometry_apply`,
  `MPOTensor.sourceX₂_isometry`,
  `MPOTensor.sourceX₂_isometry_apply`: the two left-factor normalizations and their entrywise
  forms.
* `MPOTensor.sourceY₁_mul_sourceZ₁`, `MPOTensor.sourceY₂_mul_sourceZ₂`: the two right-inverse
  identities.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017, arXiv:1703.09188], equations
  `eq:sf-svd`, `Y1Y1X1X1`, `Z1Z2`, and `YZ=1`, lines 479--506.
-/

@[expose] public section

open scoped ComplexOrder Kronecker Matrix

namespace MPOTensor

section SourceWeight

variable {α : Type*} [DecidableEq α] {D : ℕ}

/-- The first source-cut weight in product-index order.

The row of `sourceCutM₁` is (up physical, right virtual), which is precisely
the external-leg order of the paper's $X_1$.  Hence the graphical weight is
represented literally as $I_\alpha\otimes\rho$. This is arXiv:1703.09188,
`Y1Y1X1X1` and Figure `II_X2bX1b.png` (lines 487--524). -/
noncomputable def sourceWeight (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (α × Fin D) (α × Fin D) ℂ :=
  (1 : Matrix α α ℂ) ⊗ₖ ρ

/-- A positive-definite virtual weight gives a positive-definite product-index source weight.
This supplies the square root and inverse square root used in arXiv:1703.09188,
`Y1Y1X1X1` and `Z1Z2` (lines 487--502). -/
theorem sourceWeight_posDef [Finite α] {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) :
    (sourceWeight (α := α) ρ).PosDef := by
  have := Fintype.ofFinite α
  exact Matrix.PosDef.one.kronecker hρ

end SourceWeight

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} (U : MPTensor (α × α) (Fin D))

/-- A compact SVD transported to a product-index source cut and its paper rank.
This is the coordinate form of arXiv:1703.09188, `eq:sf-svd` (lines 479--486). -/
structure SourceCutSVD {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (r : ℕ) where
  /-- The left row-coisometry. -/
  V : Matrix (Fin r) α ℂ
  /-- The right row-coisometry. -/
  U : Matrix (Fin r) β ℂ
  /-- The strictly positive diagonal singular-value matrix. -/
  diagonal : Matrix (Fin r) (Fin r) ℂ
  /-- The inverse diagonal singular-value matrix. -/
  inverseDiagonal : Matrix (Fin r) (Fin r) ℂ
  /-- The compact SVD factorization. -/
  factorization : M = Vᴴ * diagonal * U
  /-- The left SVD matrix is a row coisometry. -/
  V_coisometry : V.IsCoisometry
  /-- The right SVD matrix is a row coisometry. -/
  U_coisometry : U.IsCoisometry
  /-- The singular-value matrix is diagonal. -/
  diagonal_isDiag : diagonal.IsDiag
  /-- Every retained singular value is strictly positive. -/
  diagonal_posDef : diagonal.PosDef
  /-- The inverse singular-value matrix is diagonal. -/
  inverseDiagonal_isDiag : inverseDiagonal.IsDiag
  /-- Every inverse singular value is strictly positive. -/
  inverseDiagonal_posDef : inverseDiagonal.PosDef
  /-- The diagonal singular-value matrix cancels its inverse. -/
  diagonal_mul_inverseDiagonal : diagonal * inverseDiagonal = 1

/-- A singular value decomposition of a matrix with product indices, from one of its enumerated
form. -/
noncomputable def productCompactSVD
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {m n r : ℕ} (M : Matrix α β ℂ) (MFin : Matrix (Fin m) (Fin n) ℂ)
    (rowEquiv : Fin m ≃ α) (colEquiv : Fin n ≃ β)
    (hM : Matrix.reindex rowEquiv colEquiv MFin = M) (hrank : MFin.rank = r) :
    SourceCutSVD M r := by
  let S : Matrix.CompactSVD MFin := Classical.choice (Matrix.exists_compactSVD MFin)
  let rankEquiv : Fin MFin.rank ≃ Fin r := Equiv.cast (congrArg Fin hrank)
  let V : Matrix (Fin r) α ℂ := Matrix.reindex rankEquiv rowEquiv S.V
  let U' : Matrix (Fin r) β ℂ := Matrix.reindex rankEquiv colEquiv S.U
  let diagonal : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.reindex rankEquiv rankEquiv S.diagonal
  let inverseDiagonal : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.reindex rankEquiv rankEquiv S.inverseDiagonal
  have hV : V.IsCoisometry := by
    apply Matrix.IsCoisometry.reindex S.V
    exact S.V_mul_conjTranspose
  have hU : U'.IsCoisometry := by
    apply Matrix.IsCoisometry.reindex S.U
    exact S.U_mul_conjTranspose
  have hdiagonal_isDiag : diagonal.IsDiag := by
    change (S.diagonal.submatrix rankEquiv.symm rankEquiv.symm).IsDiag
    exact (Matrix.isDiag_diagonal _).submatrix rankEquiv.symm.injective
  have hdiagonal_posDef : diagonal.PosDef := by
    change (S.diagonal.submatrix rankEquiv.symm rankEquiv.symm).PosDef
    exact S.diagonal_posDef.submatrix rankEquiv.symm.injective
  have hinverseDiagonal_isDiag : inverseDiagonal.IsDiag := by
    change (S.inverseDiagonal.submatrix rankEquiv.symm rankEquiv.symm).IsDiag
    exact (Matrix.isDiag_diagonal _).submatrix rankEquiv.symm.injective
  have hinverseDiagonal_posDef : inverseDiagonal.PosDef := by
    change (S.inverseDiagonal.submatrix rankEquiv.symm rankEquiv.symm).PosDef
    exact S.inverseDiagonal_posDef.submatrix rankEquiv.symm.injective
  have hdiagonal : diagonal * inverseDiagonal = 1 := by
    change Matrix.reindexLinearEquiv ℂ ℂ rankEquiv rankEquiv S.diagonal *
      Matrix.reindexLinearEquiv ℂ ℂ rankEquiv rankEquiv S.inverseDiagonal = 1
    rw [Matrix.reindexLinearEquiv_mul, S.diagonal_mul_inverseDiagonal,
      Matrix.reindexLinearEquiv_one]
  have hfactorization : M = Vᴴ * diagonal * U' := by
    have hVstar :
        (Matrix.reindex rankEquiv rowEquiv S.V)ᴴ =
          Matrix.reindex rowEquiv rankEquiv S.Vᴴ :=
      Matrix.conjTranspose_reindex _ _ _
    calc
      M = Matrix.reindex rowEquiv colEquiv MFin := hM.symm
      _ = Matrix.reindex rowEquiv colEquiv (S.Vᴴ * S.diagonal * S.U) :=
        congrArg (Matrix.reindex rowEquiv colEquiv) S.factorization_diagonal
      _ = Vᴴ * diagonal * U' := by
        change Matrix.reindex _ _ (S.Vᴴ * S.diagonal * S.U) =
          (Matrix.reindex _ _ S.V)ᴴ * Matrix.reindex _ _ S.diagonal *
            Matrix.reindex _ _ S.U
        rw [hVstar]
        change Matrix.reindexLinearEquiv ℂ ℂ _ _ (S.Vᴴ * S.diagonal * S.U) =
          Matrix.reindexLinearEquiv ℂ ℂ _ _ S.Vᴴ *
            Matrix.reindexLinearEquiv ℂ ℂ _ _ S.diagonal *
            Matrix.reindexLinearEquiv ℂ ℂ _ _ S.U
        rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul]
  exact ⟨V, U', diagonal, inverseDiagonal, hfactorization, hV, hU,
    hdiagonal_isDiag, hdiagonal_posDef, hinverseDiagonal_isDiag,
    hinverseDiagonal_posDef, hdiagonal⟩

/-- The product-index compact SVD of the first source cut, with intermediate dimension $r$.
This is arXiv:1703.09188, `eq:sf-svd` for $\mathcal M_1$ (lines 479--486). -/
noncomputable def sourceSVD₁ :
    SourceCutSVD (sourceCutM₁ U) r[U] :=
  let eRow := (Fintype.equivFin (α × Fin D)).symm
  let eCol := (Fintype.equivFin (Fin D × α)).symm
  let MFin := Matrix.reindex eRow.symm eCol.symm (sourceCutM₁ U)
  productCompactSVD (sourceCutM₁ U) MFin eRow eCol
    (by simp [MFin, Matrix.reindex_apply])
    (by simp [MFin, rightRank])

/-- The product-index compact SVD of the second source cut, with intermediate dimension $\ell$.
This is arXiv:1703.09188, `eq:sf-svd` for $\mathcal M_2$ (lines 479--486). -/
noncomputable def sourceSVD₂ :
    SourceCutSVD (sourceCutM₂ U) ℓ[U] :=
  let eRow := (Fintype.equivFin (Fin D × α)).symm
  let eCol := (Fintype.equivFin (α × Fin D)).symm
  let MFin := Matrix.reindex eRow.symm eCol.symm (sourceCutM₂ U)
  productCompactSVD (sourceCutM₂ U) MFin eRow eCol
    (by simp [MFin, Matrix.reindex_apply])
    (by simp [MFin, leftRank])

/-- The left multiplication by a row coisometry is injective on row vectors. -/
theorem vecMul_injective_of_isCoisometry {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] {V : Matrix m k ℂ} (hV : V.IsCoisometry) : Function.Injective V.vecMul := by
  intro x y hxy
  calc
    x = x ᵥ* (V * Vᴴ) := by rw [hV, Matrix.vecMul_one]
    _ = (x ᵥ* V) ᵥ* Vᴴ := (Matrix.vecMul_vecMul _ _ _).symm
    _ = (y ᵥ* V) ᵥ* Vᴴ := congrArg (fun z ↦ z ᵥ* Vᴴ) hxy
    _ = y ᵥ* (V * Vᴴ) := Matrix.vecMul_vecMul _ _ _
    _ = y := by rw [hV, Matrix.vecMul_one]

/-- The positive normalization matrix $A=V_1(I_\alpha\otimes\rho)V_1^*$ from
arXiv:1703.09188, `Y1Y1X1X1` (lines 487--494). -/
noncomputable def sourceGram₁ (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin r[U]) (Fin r[U]) ℂ :=
  (sourceSVD₁ U).V * sourceWeight (α := α) ρ * (sourceSVD₁ U).Vᴴ

/-- The first source normalization matrix is positive definite when $\rho$ is.
This justifies the inverse square root in arXiv:1703.09188, `Y1Y1X1X1` (lines 487--494). -/
theorem sourceGram₁_posDef {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosDef) : (sourceGram₁ U ρ).PosDef :=
  (sourceWeight_posDef (α := α) hρ).mul_mul_conjTranspose_same
    (vecMul_injective_of_isCoisometry (sourceSVD₁ U).V_coisometry)

/-- The weighted factor $X_1=V_1^*A^{-1/2}$ from arXiv:1703.09188,
`Y1Y1X1X1` (lines 487--494). -/
noncomputable def sourceX₁ (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    Matrix (α × Fin D) (Fin r[U]) ℂ :=
  (sourceSVD₁ U).Vᴴ * (sourceGram₁_posDef U hρ).posSemidef.supportInvSqrt

/-- The weighted factor $Y_1=A^{1/2}D_1U_1$ determined by
$\mathcal M_1=X_1Y_1$, arXiv:1703.09188, `eq:sf-svd`--`Y1Y1X1X1` (lines 479--494). -/
noncomputable def sourceY₁ (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    Matrix (Fin r[U]) (Fin D × α) ℂ :=
  (sourceGram₁_posDef U hρ).isHermitian.cfc Real.sqrt *
    (sourceSVD₁ U).diagonal * (sourceSVD₁ U).U

/-- The factor $Z_1=U_1^*D_1^{-1}A^{-1/2}$ from arXiv:1703.09188,
`Z1Z2` (lines 495--502). -/
noncomputable def sourceZ₁ (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    Matrix (Fin D × α) (Fin r[U]) ℂ :=
  (sourceSVD₁ U).Uᴴ * (sourceSVD₁ U).inverseDiagonal *
    (sourceGram₁_posDef U hρ).posSemidef.supportInvSqrt

/-- The ordinary factor $X_2=V_2^*$ from arXiv:1703.09188,
`Y1Y1X1X1` (lines 487--494). -/
noncomputable def sourceX₂ : Matrix (Fin D × α) (Fin ℓ[U]) ℂ :=
  (sourceSVD₂ U).Vᴴ

/-- The ordinary factor $Y_2=D_2U_2$ determined by
$\mathcal M_2=X_2Y_2$, arXiv:1703.09188, `eq:sf-svd` (lines 479--494). -/
noncomputable def sourceY₂ : Matrix (Fin ℓ[U]) (α × Fin D) ℂ :=
  (sourceSVD₂ U).diagonal * (sourceSVD₂ U).U

/-- The factor $Z_2=U_2^*D_2^{-1}$ from arXiv:1703.09188,
`Z1Z2` (lines 495--502). -/
noncomputable def sourceZ₂ : Matrix (α × Fin D) (Fin ℓ[U]) ℂ :=
  (sourceSVD₂ U).Uᴴ * (sourceSVD₂ U).inverseDiagonal

/-- Entry formula for the weighted factor $X_1$ from arXiv:1703.09188,
`Y1Y1X1X1` (lines 487--494). -/
@[simp]
theorem sourceX₁_apply (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (a : α × Fin D) (q : Fin r[U]) :
    sourceX₁ U ρ hρ a q = ∑ k,
      star ((sourceSVD₁ U).V k a) *
        (sourceGram₁_posDef U hρ).posSemidef.supportInvSqrt k q := by
  simp [sourceX₁, Matrix.mul_apply]

/-- Entry formula for the weighted factor $Y_1$ from arXiv:1703.09188,
`eq:sf-svd`--`Y1Y1X1X1` (lines 479--494). -/
@[simp]
theorem sourceY₁_apply (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (q : Fin r[U]) (b : Fin D × α) :
    sourceY₁ U ρ hρ q b = ∑ k,
      (∑ l, (sourceGram₁_posDef U hρ).isHermitian.cfc Real.sqrt q l *
        (sourceSVD₁ U).diagonal l k) * (sourceSVD₁ U).U k b := by
  simp [sourceY₁, Matrix.mul_apply]

/-- Entry formula for the weighted factor $Z_1$ from arXiv:1703.09188,
`Z1Z2` (lines 495--502). -/
@[simp]
theorem sourceZ₁_apply (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (b : Fin D × α) (q : Fin r[U]) :
    sourceZ₁ U ρ hρ b q = ∑ k,
      (∑ l, star ((sourceSVD₁ U).U l b) * (sourceSVD₁ U).inverseDiagonal l k) *
        (sourceGram₁_posDef U hρ).posSemidef.supportInvSqrt k q := by
  simp [sourceZ₁, Matrix.mul_apply]

/-- Entry formula for the ordinary factor $X_2$ from arXiv:1703.09188,
`Y1Y1X1X1` (lines 487--494). -/
@[simp]
theorem sourceX₂_apply (a : Fin D × α) (q : Fin ℓ[U]) :
    sourceX₂ U a q = star ((sourceSVD₂ U).V q a) := rfl

/-- Entry formula for the ordinary factor $Y_2$ from arXiv:1703.09188,
`eq:sf-svd` (lines 479--494). -/
@[simp]
theorem sourceY₂_apply (q : Fin ℓ[U]) (b : α × Fin D) :
    sourceY₂ U q b = ∑ k, (sourceSVD₂ U).diagonal q k * (sourceSVD₂ U).U k b := by
  simp [sourceY₂, Matrix.mul_apply]

/-- Entry formula for the ordinary factor $Z_2$ from arXiv:1703.09188,
`Z1Z2` (lines 495--502). -/
@[simp]
theorem sourceZ₂_apply (b : α × Fin D) (q : Fin ℓ[U]) :
    sourceZ₂ U b q = ∑ k,
      star ((sourceSVD₂ U).U k b) * (sourceSVD₂ U).inverseDiagonal k q := by
  simp [sourceZ₂, Matrix.mul_apply]

/-- The six source factors and their algebraic identities from arXiv:1703.09188,
`eq:sf-svd`--`YZ=1` (lines 479--506).

Here `X₁` has the paper's weighted normalization for $I_\alpha\otimes\rho$ (represented as
`sourceWeight ρ`), while `X₂` has the ordinary isometry normalization. -/
structure SourceFactors (ρ : Matrix (Fin D) (Fin D) ℂ) where
  /-- The weighted left factor of the first source cut. -/
  X₁ : Matrix (α × Fin D) (Fin r[U]) ℂ
  /-- The right factor of the first source cut. -/
  Y₁ : Matrix (Fin r[U]) (Fin D × α) ℂ
  /-- The right inverse of `Y₁` defined by arXiv:1703.09188, `Z1Z2`. -/
  Z₁ : Matrix (Fin D × α) (Fin r[U]) ℂ
  /-- The isometric left factor of the second source cut. -/
  X₂ : Matrix (Fin D × α) (Fin ℓ[U]) ℂ
  /-- The right factor of the second source cut. -/
  Y₂ : Matrix (Fin ℓ[U]) (α × Fin D) ℂ
  /-- The right inverse of `Y₂` defined by arXiv:1703.09188, `Z1Z2`. -/
  Z₂ : Matrix (α × Fin D) (Fin ℓ[U]) ℂ
  /-- The exact first source-cut factorization, arXiv:1703.09188, `eq:sf-svd`. -/
  sourceCutM₁_eq : sourceCutM₁ U = X₁ * Y₁
  /-- The exact second source-cut factorization, arXiv:1703.09188, `eq:sf-svd`. -/
  sourceCutM₂_eq : sourceCutM₂ U = X₂ * Y₂
  /-- The weighted normalization $X_1^*(I_\alpha\otimes\rho)X_1=I$,
  arXiv:1703.09188, `Y1Y1X1X1`. -/
  X₁_weighted_isometry : X₁ᴴ * sourceWeight (α := α) ρ * X₁ = 1
  /-- The normalization $X_2^*X_2=I$, arXiv:1703.09188, `Y1Y1X1X1`. -/
  X₂_isometry : X₂.IsIsometry
  /-- The right-inverse identity $Y_1Z_1=I$, arXiv:1703.09188, `YZ=1`. -/
  Y₁_mul_Z₁ : Y₁ * Z₁ = 1
  /-- The right-inverse identity $Y_2Z_2=I$, arXiv:1703.09188, `YZ=1`. -/
  Y₂_mul_Z₂ : Y₂ * Z₂ = 1

/-- Construct the paper's source factors from compact SVD and a positive-definite virtual weight.

For the first cut, if $V_1^*D_1U_1$ is the compact SVD and
$A=V_1(I_\alpha\otimes\rho)V_1^*$, then
$X_1=V_1^*A^{-1/2}$, $Y_1=A^{1/2}D_1U_1$, and
$Z_1=U_1^*D_1^{-1}A^{-1/2}$. The second cut uses
$X_2=V_2^*$, $Y_2=D_2U_2$, and $Z_2=U_2^*D_2^{-1}$.
These are exactly arXiv:1703.09188, `Y1Y1X1X1` and `Z1Z2` (lines 487--502). -/
noncomputable def sourceFactors (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    SourceFactors U ρ := by
  let S₁ := sourceSVD₁ U
  let S₂ := sourceSVD₂ U
  let hA := sourceGram₁_posDef U hρ
  let AinvSqrt := hA.posSemidef.supportInvSqrt
  let Asqrt := hA.isHermitian.cfc Real.sqrt
  let X₁ := sourceX₁ U ρ hρ
  let Y₁ := sourceY₁ U ρ hρ
  let Z₁ := sourceZ₁ U ρ hρ
  let X₂ := sourceX₂ U
  let Y₂ := sourceY₂ U
  let Z₂ := sourceZ₂ U
  have hcut₁ : sourceCutM₁ U = X₁ * Y₁ := by
    rw [S₁.factorization]
    change S₁.Vᴴ * S₁.diagonal * S₁.U =
      (S₁.Vᴴ * AinvSqrt) * (Asqrt * S₁.diagonal * S₁.U)
    calc
      S₁.Vᴴ * S₁.diagonal * S₁.U =
          S₁.Vᴴ * (1 : Matrix (Fin r[U]) (Fin r[U]) ℂ) * S₁.diagonal * S₁.U := by
        simp only [Matrix.mul_one]
      _ = S₁.Vᴴ * (AinvSqrt * Asqrt) * S₁.diagonal * S₁.U := by
        rw [hA.posSemidef.supportInvSqrt_mul_cfc_sqrt, hA.supportProj_eq_one]
      _ = (S₁.Vᴴ * AinvSqrt) * (Asqrt * S₁.diagonal * S₁.U) := by
        simp only [Matrix.mul_assoc]
  have hcut₂ : sourceCutM₂ U = X₂ * Y₂ := by
    rw [S₂.factorization]
    simp only [X₂, Y₂, sourceX₂, sourceY₂, S₂, Matrix.mul_assoc]
  have hX₁ : X₁ᴴ * sourceWeight (α := α) ρ * X₁ = 1 := by
    change (S₁.Vᴴ * AinvSqrt)ᴴ * sourceWeight (α := α) ρ *
      (S₁.Vᴴ * AinvSqrt) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.posSemidef.supportInvSqrt_isHermitian.eq]
    calc
      AinvSqrt * S₁.V * sourceWeight (α := α) ρ * (S₁.Vᴴ * AinvSqrt) =
          AinvSqrt * sourceGram₁ U ρ * AinvSqrt := by
        simp [sourceGram₁, S₁, AinvSqrt, Matrix.mul_assoc]
      _ = hA.posSemidef.supportProj :=
        hA.posSemidef.supportInvSqrt_mul_self_mul_supportInvSqrt
      _ = 1 := hA.supportProj_eq_one
  have hX₂ : X₂.IsIsometry := by
    exact S₂.V_coisometry.conjTranspose S₂.V
  have hY₁Z₁ : Y₁ * Z₁ = 1 := by
    change (Asqrt * S₁.diagonal * S₁.U) *
      (S₁.Uᴴ * S₁.inverseDiagonal * AinvSqrt) = 1
    calc
      (Asqrt * S₁.diagonal * S₁.U) *
          (S₁.Uᴴ * S₁.inverseDiagonal * AinvSqrt) =
        Asqrt * S₁.diagonal * (S₁.U * S₁.Uᴴ) * S₁.inverseDiagonal *
          AinvSqrt := by simp only [Matrix.mul_assoc]
      _ = Asqrt * (S₁.diagonal * S₁.inverseDiagonal) * AinvSqrt := by
        rw [S₁.U_coisometry, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Asqrt * AinvSqrt := by
        rw [S₁.diagonal_mul_inverseDiagonal, Matrix.mul_one]
      _ = hA.posSemidef.supportProj := hA.posSemidef.cfc_sqrt_mul_supportInvSqrt
      _ = 1 := hA.supportProj_eq_one
  have hY₂Z₂ : Y₂ * Z₂ = 1 := by
    change (S₂.diagonal * S₂.U) * (S₂.Uᴴ * S₂.inverseDiagonal) = 1
    calc
      (S₂.diagonal * S₂.U) * (S₂.Uᴴ * S₂.inverseDiagonal) =
          S₂.diagonal * (S₂.U * S₂.Uᴴ) * S₂.inverseDiagonal := by
        simp only [Matrix.mul_assoc]
      _ = S₂.diagonal * S₂.inverseDiagonal := by
        rw [S₂.U_coisometry, Matrix.mul_one]
      _ = 1 := S₂.diagonal_mul_inverseDiagonal
  exact ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, hcut₁, hcut₂, hX₁, hX₂, hY₁Z₁, hY₂Z₂⟩


/-- The first exact source-cut factorization $\mathcal M_1=X_1Y_1$.
This is arXiv:1703.09188, `eq:sf-svd`, `XY`, and `SVDforms2` (lines 479--528). -/
theorem sourceCutM₁_eq_sourceX₁_mul_sourceY₁
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    sourceCutM₁ U = sourceX₁ U ρ hρ * sourceY₁ U ρ hρ :=
  (sourceFactors U ρ hρ).sourceCutM₁_eq

/-- The second exact source-cut factorization $\mathcal M_2=X_2Y_2$.
This is arXiv:1703.09188, `eq:sf-svd`, `XY`, and `SVDforms2` (lines 479--528). -/
theorem sourceCutM₂_eq_sourceX₂_mul_sourceY₂ :
    sourceCutM₂ U = sourceX₂ U * sourceY₂ U := by
  simpa [sourceX₂, sourceY₂, Matrix.mul_assoc] using (sourceSVD₂ U).factorization

/-- Entry form of the first graphical factorization, arXiv:1703.09188,
`X1Y1` and `SVDforms2` (lines 508--528). -/
@[simp]
theorem sourceX₁_mul_sourceY₁_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (i : α) (b : Fin D) (a : Fin D) (j : α) :
    (sourceX₁ U ρ hρ * sourceY₁ U ρ hρ) (i, b) (a, j) = U (i, j) a b := by
  rw [← sourceCutM₁_eq_sourceX₁_mul_sourceY₁ U ρ hρ]
  rfl

/-- Entry form of the second graphical factorization, arXiv:1703.09188,
`X2Y2` and `SVDforms2` (lines 508--528). -/
@[simp]
theorem sourceX₂_mul_sourceY₂_apply
    (a : Fin D) (i : α) (j : α) (b : Fin D) :
    (sourceX₂ U * sourceY₂ U) (a, i) (j, b) = U (i, j) a b := by
  rw [← sourceCutM₂_eq_sourceX₂_mul_sourceY₂ U]
  rfl

/-- The weighted $X_1$ normalization, arXiv:1703.09188,
`Y1Y1X1X1` and its graphical form `X1X2b` (lines 487--524). -/
theorem sourceX₁_weighted_isometry
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    (sourceX₁ U ρ hρ)ᴴ * sourceWeight (α := α) ρ * sourceX₁ U ρ hρ = 1 :=
  (sourceFactors U ρ hρ).X₁_weighted_isometry

/-- Entrywise form of the weighted $X_1$ normalization
$X_1^\dagger W_\rho X_1=\Id_r$.

Source: arXiv:1703.09188, equation `Y1Y1X1X1`, lines 479--494. -/
theorem sourceX₁_weighted_isometry_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) (r r' : Fin r[U]) :
    (∑ y : α × Fin D, ∑ x : α × Fin D,
      star (sourceX₁ U ρ hρ x r) * sourceWeight (α := α) ρ x y *
        sourceX₁ U ρ hρ y r') = if r = r' then 1 else 0 := by
  have h := congrArg (fun M ↦ M r r') (sourceX₁_weighted_isometry U ρ hρ)
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul] using h

/-- The ordinary $X_2$ normalization, arXiv:1703.09188,
`Y1Y1X1X1` and its graphical form `X1X2b` (lines 487--524). -/
theorem sourceX₂_isometry : (sourceX₂ U).IsIsometry := by
  exact (sourceSVD₂ U).V_coisometry.conjTranspose (sourceSVD₂ U).V

/-- Entrywise form of the column-isometry identity $X_2^\dagger X_2=1$.

Source: arXiv:1703.09188, equation `Y1Y1X1X1`, lines 479--494. -/
theorem sourceX₂_isometry_apply (l l' : Fin ℓ[U]) :
    (∑ b : Fin D, ∑ i : α,
      star (sourceX₂ U (b, i) l) * sourceX₂ U (b, i) l') =
      if l = l' then 1 else 0 := by
  simpa only [Fintype.sum_prod_type] using
    Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one
      (sourceX₂ U) (sourceX₂_isometry U) l l'

/-- The weighted right-inverse identity $Y_1Z_1=I$ from arXiv:1703.09188,
`YZ=1` (lines 503--506). -/
theorem sourceY₁_mul_sourceZ₁
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    sourceY₁ U ρ hρ * sourceZ₁ U ρ hρ = 1 :=
  (sourceFactors U ρ hρ).Y₁_mul_Z₁

/-- The ordinary right-inverse identity $Y_2Z_2=I$ from arXiv:1703.09188,
`YZ=1` (lines 503--506). -/
theorem sourceY₂_mul_sourceZ₂ : sourceY₂ U * sourceZ₂ U = 1 := by
  rw [sourceY₂, sourceZ₂]
  calc
    ((sourceSVD₂ U).diagonal * (sourceSVD₂ U).U) *
        ((sourceSVD₂ U).Uᴴ * (sourceSVD₂ U).inverseDiagonal) =
      (sourceSVD₂ U).diagonal * ((sourceSVD₂ U).U * (sourceSVD₂ U).Uᴴ) *
        (sourceSVD₂ U).inverseDiagonal := by simp only [Matrix.mul_assoc]
    _ = (sourceSVD₂ U).diagonal * (sourceSVD₂ U).inverseDiagonal := by
      rw [(sourceSVD₂ U).U_coisometry, Matrix.mul_one]
    _ = 1 := (sourceSVD₂ U).diagonal_mul_inverseDiagonal

end MPOTensor
