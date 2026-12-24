/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import TNLean.MPS.Operator.Unitary.Simple
public import TNLean.MPS.Operator.Unitary.SourceUV

/-!
# The dressed source-v Gram equation

This file formalizes the algebraic cancellation surrounding the source tensor
$v$ in arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601).  The right source
factors are tensorized in the exact dotted/solid leg order, and their explicit
right inverse removes the dressing from
$Y^\dagger(v^\dagger v)Y=Y^\dagger Y$.

The separate identification of this dressed equation with the supplied
fixed-witness `simple2` contraction is not asserted here.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} (U : MPTensor (α × α) (Fin D))

omit [DecidableEq α] in
/-- Gram contraction of any right factor of the second source cut.  If
$\mathcal M_2=X_2Y_2$ with $X_2^\dagger X_2=I$, then the Gram entries of $Y_2$
are the physical/virtual Gram contraction of $\mathcal M_2$, rotated by
$90^\circ$.  The physical index $p$ and virtual index $a$ occur in the starred
factor.

Source: arXiv:1703.09188, equations `Y1Y1X1X1` and `uUnitary`
(lines 479--557). -/
theorem gram_eq_rotated_sourceCutM₂_gram_of_eq_mul
    {X₂ : Matrix (Fin D × α) (Fin ℓ[U]) ℂ}
    {Y₂ : Matrix (Fin ℓ[U]) (α × Fin D) ℂ}
    (hX₂ : X₂.IsIsometry) (hcut : sourceCutM₂ U = X₂ * Y₂)
    (p q : α) (a b : Fin D) :
    (∑ l : Fin ℓ[U], star (Y₂ l (p, a)) * Y₂ l (q, b)) =
      ∑ β : Fin D, ∑ j : α,
        star (U (j, p) β a) * U (j, q) β b := by
  have hgram : Y₂ᴴ * Y₂ = (sourceCutM₂ U)ᴴ * sourceCutM₂ U := by
    calc
      Y₂ᴴ * Y₂ = Y₂ᴴ * (X₂ᴴ * X₂) * Y₂ := by
        rw [show X₂ᴴ * X₂ = 1 by exact hX₂]
        simp
      _ = (X₂ * Y₂)ᴴ * (X₂ * Y₂) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [← hcut]
  have hentry := congrArg (fun M ↦ M (p, a) (q, b)) hgram
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, sourceCutM₂_apply] at hentry
  exact hentry

namespace SourceFactors

/-- The tensor product \(Y_1\otimes Y_2\) for supplied source factors, in the
paper's dotted/solid source-bond order `(r,l)`.

Source: CPSV17 equations `uu` and `uUnitary` (lines 532--557). -/
noncomputable def sourceYTensor {ρ : Matrix (Fin D) (Fin D) ℂ}
    (S : SourceFactors U ρ) :
    Matrix (Fin r[U] × Fin ℓ[U])
      ((Fin D × α) × (α × Fin D)) ℂ :=
  S.Y₁ ⊗ₖ S.Y₂

/-- Entry formula for the supplied \(Y_1\otimes Y_2\).

Source: CPSV17 equations `uu` and `uUnitary` (lines 532--557). -/
@[simp] theorem sourceYTensor_apply {ρ : Matrix (Fin D) (Fin D) ℂ}
    (S : SourceFactors U ρ) (r : Fin r[U]) (l : Fin ℓ[U])
    (x₁ : Fin D × α) (x₂ : α × Fin D) :
    sourceYTensor U S (r, l) (x₁, x₂) = S.Y₁ r x₁ * S.Y₂ l x₂ := rfl

/-- The weighted first source-cut Gram contraction for supplied source factors.
The weighted normalization \(X_1^\dagger(I_d\otimes\rho)X_1=I\) turns the Gram
entries of \(Y_1\) into the \(\rho\)-weighted Gram contraction of
\(\mathcal M_1\); the physical index \(p\) and virtual index \(a\) occur in the
starred factor.

Source: CPSV17 equations `Y1Y1X1X1`, `X1X2b`, and `uUnitary`
(lines 479--557). -/
theorem Y₁_gram_eq_weighted_sourceCutM₁_gram
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (p q : α) (a b : Fin D) :
    (∑ r : Fin r[U], star (S.Y₁ r (a, p)) * S.Y₁ r (b, q)) =
      ∑ β : Fin D, ∑ β' : Fin D, ∑ i : α,
        star (U (i, p) a β) * ρ β β' * U (i, q) b β' := by
  have hgram : S.Y₁ᴴ * S.Y₁ =
      (sourceCutM₁ U)ᴴ * sourceWeight (α := α) ρ * sourceCutM₁ U := by
    calc
      S.Y₁ᴴ * S.Y₁ =
          S.Y₁ᴴ * (S.X₁ᴴ * sourceWeight (α := α) ρ * S.X₁) * S.Y₁ := by
        rw [S.X₁_weighted_isometry]
        simp
      _ = (S.X₁ * S.Y₁)ᴴ * sourceWeight (α := α) ρ *
          (S.X₁ * S.Y₁) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [← S.sourceCutM₁_eq]
  have hentry := congrArg (fun M ↦ M (a, p) (b, q)) hgram
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sourceWeight,
    Matrix.kronecker_apply, sourceCutM₁_apply, Fintype.sum_prod_type] at hentry
  conv_rhs at hentry =>
    simp [Matrix.one_apply]
    arg 2
    ext i
    arg 2
    ext β'
    rw [Finset.sum_mul]
  calc
    (∑ r : Fin r[U], star (S.Y₁ r (a, p)) * S.Y₁ r (b, q)) =
        ∑ i : α, ∑ β' : Fin D, ∑ β : Fin D,
          star (U (i, p) a β) * ρ β β' * U (i, q) b β' := hentry
    _ = ∑ β : Fin D, ∑ β' : Fin D, ∑ i : α,
          star (U (i, p) a β) * ρ β β' * U (i, q) b β' := by
      rw [Fintype.sum_reverse_three]

/-- Complete expansion of the supplied \(Y_1\otimes Y_2\) Gram entry into
four local tensor entries.  The first cut retains the source weight, and the
second cut uses only the column-isometry normalization of \(X_2\).

Source: CPSV17 equations `X1X2b` and `uUnitary` (lines 487--557). -/
theorem sourceYTensor_gram_eq_four_u_weighted
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (p q : α × α) (a b : Fin D × Fin D) :
    (∑ t : Fin r[U] × Fin ℓ[U],
      star (sourceYTensor U S t ((a.1, p.1), (p.2, a.2))) *
        sourceYTensor U S t ((b.1, q.1), (q.2, b.2))) =
      ∑ β : Fin D, ∑ β' : Fin D, ∑ γ : Fin D,
      ∑ j₁ : α, ∑ j₂ : α,
        star (U (j₁, p.1) a.1 β) * ρ β β' * U (j₁, q.1) b.1 β' *
          (star (U (j₂, p.2) γ a.2) * U (j₂, q.2) γ b.2) := by
  rw [Fintype.sum_prod_type]
  simp only [sourceYTensor_apply, star_mul]
  calc
    _ = (∑ r : Fin r[U], star (S.Y₁ r (a.1, p.1)) *
          S.Y₁ r (b.1, q.1)) *
        (∑ l : Fin ℓ[U], star (S.Y₂ l (p.2, a.2)) *
          S.Y₂ l (q.2, b.2)) := by
      simp_rw [Finset.sum_mul_sum]
      refine Finset.sum_congr₂ fun r _ l _ ↦ ?_
      ring
    _ = (∑ β : Fin D, ∑ β' : Fin D, ∑ j₁ : α,
          star (U (j₁, p.1) a.1 β) * ρ β β' * U (j₁, q.1) b.1 β') *
        (∑ γ : Fin D, ∑ j₂ : α,
          star (U (j₂, p.2) γ a.2) * U (j₂, q.2) γ b.2) := by
      rw [Y₁_gram_eq_weighted_sourceCutM₁_gram,
        gram_eq_rotated_sourceCutM₂_gram_of_eq_mul U S.X₂_isometry S.sourceCutM₂_eq]
    _ = _ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext β; arg 2; ext β'; rw [Finset.sum_comm]

end SourceFactors

/-- Rotating the second source cut by $90^\circ$ identifies its physical/virtual
Gram contraction with the ordinary Gram contraction of $Y_2$.

The physical index $p$ and virtual index $a$ occur in the starred factor, while
$q$ and $b$ occur in the unstarred factor.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601). -/
theorem sourceY₂_gram_eq_rotated_sourceCutM₂_gram
    (p q : α) (a b : Fin D) :
    (∑ β : Fin D, ∑ z : α,
      star (U (z, p) β a) * U (z, q) β b) =
      ∑ l : Fin ℓ[U],
        star (sourceY₂ U l (p, a)) * sourceY₂ U l (q, b) :=
  (gram_eq_rotated_sourceCutM₂_gram_of_eq_mul U (sourceX₂_isometry U)
    (sourceCutM₂_eq_sourceX₂_mul_sourceY₂ U) p q a b).symm

/-- The weighted first source-cut Gram contraction with the physical index $p$
and virtual index $a$ in the starred factor.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601). -/
theorem sourceY₁_gram_eq_weighted_sourceCutM₁_gram
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (p q : α) (a b : Fin D) :
    (∑ r : Fin r[U],
      star (sourceY₁ U ρ hρ r (a, p)) * sourceY₁ U ρ hρ r (b, q)) =
      ∑ i : α, ∑ β' : Fin D, ∑ β : Fin D,
        star (U (i, p) a β) * ρ β β' * U (i, q) b β' :=
  ((sourceFactors U ρ hρ).Y₁_gram_eq_weighted_sourceCutM₁_gram U p q a b).trans
    (Fintype.sum_reverse_three _)

omit [DecidableEq α] in
/-- Entry expansion of two ordinary double-layer letters. The physical pair $p$
is starred, $q$ is unstarred, and the doubled-bond row and column are
`(a.1, b.1)` and `(a.2, b.2)`.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601). -/
theorem doubleLayerTensor_mul_apply_four_u
    (p q : α × α) (a b : Fin D × Fin D) :
    (doubleLayerTensor U (p.1, q.1) * doubleLayerTensor U (p.2, q.2))
        (finProdFinEquiv (a.1, b.1)) (finProdFinEquiv (a.2, b.2)) =
      ∑ γ : Fin D, ∑ β : Fin D, ∑ j₁ : α, ∑ j₂ : α,
        star (U (j₁, p.1) a.1 γ) * U (j₁, q.1) b.1 β *
          (star (U (j₂, p.2) γ a.2) * U (j₂, q.2) β b.2) := by
  classical
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [doubleLayerTensor_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.sum_apply, kroneckerMap_apply,
    physicalAdjointTensor_apply, RCLike.star_def]
  simp_rw [Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]

omit [DecidableEq α] in
/-- Entry expansion of two double-layer letters with the supplied rank-one
matrix inserted between them. The vectors use the source order fixed by
`Matrix.vec` and `finProdFinEquiv`.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601). -/
theorem doubleLayerTensor_rankOne_mul_apply_four_u
    (ρ : Matrix (Fin D) (Fin D) ℂ) (p q : α × α)
    (a b : Fin D × Fin D) :
    (doubleLayerTensor U (p.1, q.1) *
        Matrix.vecMulVec
          (fun x ↦ ρ.vec (finProdFinEquiv.symm x))
          (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
            (finProdFinEquiv.symm x)) *
        doubleLayerTensor U (p.2, q.2))
        (finProdFinEquiv (a.1, b.1)) (finProdFinEquiv (a.2, b.2)) =
      ∑ γ : Fin D, ∑ γ' : Fin D, ∑ β : Fin D,
      ∑ j₁ : α, ∑ j₂ : α,
        star (U (j₁, p.1) a.1 γ) * U (j₁, q.1) b.1 γ' * ρ γ' γ *
          (star (U (j₂, p.2) β a.2) * U (j₂, q.2) β b.2) := by
  classical
  let ρ' : Fin (D * D) → ℂ := fun x ↦ ρ.vec (finProdFinEquiv.symm x)
  let Φ' : Fin (D * D) → ℂ := fun x ↦
    (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)
  have hleft :
      (doubleLayerTensor U (p.1, q.1) *ᵥ ρ') (finProdFinEquiv (a.1, b.1)) =
        ∑ γ : Fin D, ∑ γ' : Fin D, ∑ j₁ : α,
          star (U (j₁, p.1) a.1 γ) * U (j₁, q.1) b.1 γ' * ρ γ' γ := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [ρ', Matrix.vec, doubleLayerTensor_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.sum_apply, kroneckerMap_apply,
      physicalAdjointTensor_apply, RCLike.star_def]
    simp_rw [Finset.sum_mul]
    rw [Fintype.sum_prod_type]
  have hright :
      Matrix.vecMul Φ' (doubleLayerTensor U (p.2, q.2))
          (finProdFinEquiv (a.2, b.2)) =
        ∑ β : Fin D, ∑ j₂ : α,
          star (U (j₂, p.2) β a.2) * U (j₂, q.2) β b.2 := by
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Φ', Matrix.vec, Matrix.one_apply, doubleLayerTensor_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
      kroneckerMap_apply, physicalAdjointTensor_apply, RCLike.star_def,
      ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (doubleLayerTensor U (p.1, q.1) * Matrix.vecMulVec ρ' Φ' *
      doubleLayerTensor U (p.2, q.2))
      (finProdFinEquiv (a.1, b.1)) (finProdFinEquiv (a.2, b.2)) = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
    hleft, hright]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext γ; arg 2; ext γ'; rw [Finset.sum_comm]

/-- The tensor product $Y_1\otimes Y_2$ in the source-bond order $(r,\ell)$.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
noncomputable def sourceYTensor
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    Matrix (Fin r[U] × Fin ℓ[U])
      ((Fin D × α) × (α × Fin D)) ℂ :=
  sourceY₁ U ρ hρ ⊗ₖ sourceY₂ U

/-- The tensor product $Z_1\otimes Z_2$, the explicit right inverse of
`sourceYTensor`.

Source: arXiv:1703.09188, equations `YZ=1` and `vUnitary`, lines 495--506 and
577--588. -/
noncomputable def sourceZTensor
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    Matrix ((Fin D × α) × (α × Fin D))
      (Fin r[U] × Fin ℓ[U]) ℂ :=
  sourceZ₁ U ρ hρ ⊗ₖ sourceZ₂ U

/-- Entry formula for $Y_1\otimes Y_2$ in dotted/solid source-bond order.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
@[simp] theorem sourceYTensor_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (r : Fin r[U]) (l : Fin ℓ[U])
    (x₁ : Fin D × α) (x₂ : α × Fin D) :
    sourceYTensor U ρ hρ (r, l) (x₁, x₂) =
      sourceY₁ U ρ hρ r x₁ * sourceY₂ U l x₂ := rfl

/-- Complete expansion of the $Y_1\otimes Y_2$ Gram entry into four local
$U$ entries. The first cut retains the source weight, while the second cut is
rotated using its column-isometry normalization.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--601). -/
theorem sourceYTensor_gram_eq_four_u_weighted
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (p q : α × α) (a b : Fin D × Fin D) :
    (∑ t : Fin r[U] × Fin ℓ[U],
      star (sourceYTensor U ρ hρ t ((a.1, p.1), (p.2, a.2))) *
        sourceYTensor U ρ hρ t ((b.1, q.1), (q.2, b.2))) =
      ∑ i₁ : α, ∑ β' : Fin D, ∑ β : Fin D,
      ∑ δ : Fin D, ∑ i₂ : α,
        star (U (i₁, p.1) a.1 β) * ρ β β' * U (i₁, q.1) b.1 β' *
          (star (U (i₂, p.2) δ a.2) * U (i₂, q.2) δ b.2) :=
  ((sourceFactors U ρ hρ).sourceYTensor_gram_eq_four_u_weighted U p q a b).trans
    (Fintype.sum_permute_five _)

/-- Open-leg identity for the paper gate $v=X_1\mathbin{-}X_2$ after
contraction with $Y_1\otimes Y_2$. Both source cuts close to local tensor
coefficients, with source-bond order `Fin r[U] × Fin ℓ[U]` explicit.

Source: CPSV17 equations `SVDforms2` and `vdagger` (lines 526--543), and FBC25
equation `eq:uv` (lines 704--760). -/
theorem sourceV_mul_sourceYTensor_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (z p : α × α) (a : Fin D × Fin D) :
    (sourceV U ρ hρ * sourceYTensor U ρ hρ) z
        (((a.1, p.1), (p.2, a.2))) =
      ∑ γ : Fin D,
        U (z.1, p.1) a.1 γ * U (z.2, p.2) γ a.2 := by
  classical
  simp only [Matrix.mul_apply, sourceV, SourceFactors.sourceV,
    sourceYTensor_apply, Fintype.sum_prod_type, Finset.sum_mul]
  let f := fun (r : Fin r[U]) (l : Fin ℓ[U]) (γ : Fin D) ↦
    sourceX₁ U ρ hρ (z.1, γ) r * sourceX₂ U (γ, z.2) l *
      (sourceY₁ U ρ hρ r (a.1, p.1) * sourceY₂ U l (p.2, a.2))
  change (∑ r, ∑ l, ∑ γ, f r l γ) = _
  calc
    _ = ∑ r, ∑ γ, ∑ l, f r l γ := by
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ γ, ∑ r, ∑ l, f r l γ := Finset.sum_comm
    _ = ∑ γ,
        (∑ r, sourceX₁ U ρ hρ (z.1, γ) r *
          sourceY₁ U ρ hρ r (a.1, p.1)) *
        (∑ l, sourceX₂ U (γ, z.2) l * sourceY₂ U l (p.2, a.2)) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp_rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [f]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change
        (sourceX₁ U ρ hρ * sourceY₁ U ρ hρ) (z.1, γ) (a.1, p.1) *
          (sourceX₂ U * sourceY₂ U) (γ, z.2) (p.2, a.2) = _
      rw [sourceX₁_mul_sourceY₁_apply, sourceX₂_mul_sourceY₂_apply]

/-- Entry formula for $Z_1\otimes Z_2$ in dotted/solid source-bond order.

Source: arXiv:1703.09188, equations `YZ=1` and `vUnitary`, lines 495--506 and
577--588. -/
@[simp] theorem sourceZTensor_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (x₁ : Fin D × α) (x₂ : α × Fin D)
    (r : Fin r[U]) (l : Fin ℓ[U]) :
    sourceZTensor U ρ hρ (x₁, x₂) (r, l) =
      sourceZ₁ U ρ hρ x₁ r * sourceZ₂ U x₂ l := rfl

/-- The two source right inverses tensorize to
$(Y_1\otimes Y_2)(Z_1\otimes Z_2)=1$.

Source: arXiv:1703.09188, equations `YZ=1` and `vUnitary`, lines 495--506 and
577--588. -/
theorem sourceYTensor_mul_sourceZTensor
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    sourceYTensor U ρ hρ * sourceZTensor U ρ hρ = 1 := by
  rw [sourceYTensor, sourceZTensor, ← Matrix.mul_kronecker_mul,
    sourceY₁_mul_sourceZ₁, sourceY₂_mul_sourceZ₂, Matrix.one_kronecker_one]

omit [Fintype α] [DecidableEq α] in
/-- Regroup the two source-cut output indices into the two physical indices
and the canonically flattened pair of virtual indices.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
def sourceVRegroupEquiv :
    ((Fin D × α) × (α × Fin D)) ≃
      ((α × α) × Fin (D * D)) where
  toFun x := ((x.1.2, x.2.1), finProdFinEquiv (x.1.1, x.2.2))
  invFun x := (((finProdFinEquiv.symm x.2).1, x.1.1),
    (x.1.2, (finProdFinEquiv.symm x.2).2))
  left_inv x := by
    rcases x with ⟨⟨a, i⟩, ⟨j, b⟩⟩
    simp
  right_inv x := by
    rcases x with ⟨⟨i, j⟩, a⟩
    change ((i, j), finProdFinEquiv (finProdFinEquiv.symm a)) = ((i, j), a)
    rw [finProdFinEquiv.apply_symm_apply]

omit [Fintype α] [DecidableEq α] in
/-- The regrouping equivalence sends two source-cut indices to their physical pair and
flattened virtual pair.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
@[simp] theorem sourceVRegroupEquiv_apply
    (x₁ : Fin D × α) (x₂ : α × Fin D) :
    sourceVRegroupEquiv (α := α) (D := D) (x₁, x₂) =
      ((x₁.2, x₂.1), finProdFinEquiv (x₁.1, x₂.2)) := rfl

omit [Fintype α] [DecidableEq α] in
/-- The inverse regrouping equivalence separates a physical pair and flattened virtual pair
into two source-cut indices.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
@[simp] theorem sourceVRegroupEquiv_symm_apply
    (p : α × α) (a : Fin (D * D)) :
    (sourceVRegroupEquiv (α := α) (D := D)).symm (p, a) =
      (((finProdFinEquiv.symm a).1, p.1),
        (p.2, (finProdFinEquiv.symm a).2)) := rfl

/-- The equation $Y^\dagger(v^\dagger v)Y=Y^\dagger Y$, where
$Y=Y_1\otimes Y_2$ has source-bond order $(r,\ell)$.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
def SourceVDressedGram
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) : Prop :=
  let Y := sourceYTensor U ρ hρ
  Yᴴ * ((sourceV U ρ hρ)ᴴ * sourceV U ρ hρ) * Y = Yᴴ * Y

/-- Entrywise characterization of the dressed source-v Gram equation after the
explicit physical/virtual regrouping.  This is the finite-sum orientation to
which the supplied `simple2` contraction must be compared.

Source: arXiv:1703.09188, equation `vUnitary`, lines 577--588. -/
theorem sourceVDressedGram_iff_regrouped_entries
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    SourceVDressedGram U ρ hρ ↔
      ∀ p q : α × α, ∀ a b : Fin (D * D),
        let x := (sourceVRegroupEquiv (α := α) (D := D)).symm (p, a)
        let y := (sourceVRegroupEquiv (α := α) (D := D)).symm (q, b)
        ∑ t,
            (∑ s, star (sourceYTensor U ρ hρ s x) *
              ∑ z, star (sourceV U ρ hρ z s) * sourceV U ρ hρ z t) *
              sourceYTensor U ρ hρ t y =
          ∑ t, star (sourceYTensor U ρ hρ t x) * sourceYTensor U ρ hρ t y := by
  constructor
  · intro h p q a b
    have hentry := congrArg (fun M ↦ M
      ((sourceVRegroupEquiv (α := α) (D := D)).symm (p, a))
      ((sourceVRegroupEquiv (α := α) (D := D)).symm (q, b))) h
    simpa only [SourceVDressedGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
      using hentry
  · intro h
    unfold SourceVDressedGram
    ext x y
    let px := sourceVRegroupEquiv (α := α) (D := D) x
    let py := sourceVRegroupEquiv (α := α) (D := D) y
    have hentry := h px.1 py.1 px.2 py.2
    have hx : (sourceVRegroupEquiv (α := α) (D := D)).symm (px.1, px.2) = x := by
      change (sourceVRegroupEquiv (α := α) (D := D)).symm px = x
      exact Equiv.symm_apply_apply _ x
    have hy : (sourceVRegroupEquiv (α := α) (D := D)).symm (py.1, py.2) = y := by
      change (sourceVRegroupEquiv (α := α) (D := D)).symm py = y
      exact Equiv.symm_apply_apply _ y
    rw [hx, hy] at hentry
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry

/-- Removing the $Y_1\otimes Y_2$ dressing with $Z_1\otimes Z_2$ gives
$v^\dagger v=1$.

Source: arXiv:1703.09188, equation `vUnitary`, lines 583--588. -/
theorem sourceVDressedGram_iff_isIsometry
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    SourceVDressedGram U ρ hρ ↔ (sourceV U ρ hρ).IsIsometry := by
  apply Matrix.conjTranspose_mul_mul_eq_conjTranspose_mul_iff_of_mul_eq_one
  exact sourceYTensor_mul_sourceZTensor U ρ hρ

end MPOTensor
