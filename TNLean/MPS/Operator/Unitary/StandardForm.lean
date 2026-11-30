/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Product.PhysicalBlocking
import TNLean.MPS.Operator.Unitary.SourceUV
import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Two-site source-gate equations

This file records the two source-faithful factorizations of a two-site MPO
letter through the paper gates $u=Y_2\mathbin{-}Y_1$ and
$v=X_1\mathbin{-}X_2$, together with the open one-sided contraction of the
gate $v$ against the first right source factor.

Source: arXiv:1703.09188, equations `uuvv`, `uu`, and `vdagger`
(lines 532--543), used by the standard form of Definition `SF`
(lines 603--622).
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace MPOTensor

variable {α : Type*} {D : ℕ} (U : MPTensor (α × α) (Fin D))

/-- Two raw source-cut factorizations give the open two-letter contraction
through the ordered product of their right factors. No normalization,
minimality, inverse or canonical datum is needed.

Source: CPSV17, equations `uuvv` and `uu`, lines 532--543. -/
theorem mul_apply_eq_sum_of_sourceCut_factorizations
    {L R : Type*} [Fintype L] [Fintype R]
    (X₁ : Matrix (α × Fin D) R ℂ) (Y₁ : Matrix R (Fin D × α) ℂ)
    (X₂ : Matrix (Fin D × α) L ℂ) (Y₂ : Matrix L (α × Fin D) ℂ)
    (h₁ : sourceCutM₁ U = X₁ * Y₁) (h₂ : sourceCutM₂ U = X₂ * Y₂)
    (i₁ j₁ i₂ j₂ : α) (a c : Fin D) :
    (U (i₁, j₁) * U (i₂, j₂)) a c =
      ∑ l : L, ∑ r : R, X₂ (a, i₁) l *
        (∑ b : Fin D, Y₂ l (j₁, b) * Y₁ r (b, j₂)) * X₁ (i₂, c) r := by
  classical
  simp only [Matrix.mul_apply]
  have hleft (b : Fin D) : U (i₁, j₁) a b =
      ∑ l : L, X₂ (a, i₁) l * Y₂ l (j₁, b) := by
    simpa only [sourceCutM₂_apply, Matrix.mul_apply] using
      congrArg (fun M ↦ M (a, i₁) (j₁, b)) h₂
  have hright (b : Fin D) : U (i₂, j₂) b c =
      ∑ r : R, X₁ (i₂, c) r * Y₁ r (b, j₂) := by
    simpa only [sourceCutM₁_apply, Matrix.mul_apply] using
      congrArg (fun M ↦ M (i₂, c) (b, j₂)) h₁
  simp_rw [hleft, hright, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  refine Finset.sum_congr₂ fun r _ b _ ↦ ?_
  ring

variable [Fintype α] [DecidableEq α]

namespace SourceFactors

/-- Contracting the right source leg of $v=X_1\mathbin{-}X_2$ with $Y_1$
leaves the open $X_2$ leg for supplied source factors.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem sum_sourceV_mul_Y₁
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (i₁ j₁ i₂ : α) (a : Fin D) (l : Fin ℓ[U]) :
    (∑ r : Fin r[U], sourceV U S (i₁, i₂) (r, l) * S.Y₁ r (a, j₁)) =
      ∑ b : Fin D, U (i₁, j₁) a b * S.X₂ (b, i₂) l := by
  classical
  simp only [sourceV_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (∑ r : Fin r[U], S.X₁ (i₁, b) r * S.Y₁ r (a, j₁)) *
        S.X₂ (b, i₂) l := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [← Matrix.mul_apply, X₁_mul_Y₁_apply]

/-- The open two-site product factors through the paper gate $v=X_1\mathbin{-}X_2$
and the two right source factors.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem mul_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (i₁ j₁ i₂ j₂ : α) (a c : Fin D) :
    (U (i₁, j₁) * U (i₂, j₂)) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U S (i₁, i₂) (r, l) * S.Y₁ r (a, j₁) * S.Y₂ l (j₂, c) := by
  classical
  symm
  calc
    _ = ∑ l : Fin ℓ[U],
        (∑ r : Fin r[U], sourceV U S (i₁, i₂) (r, l) * S.Y₁ r (a, j₁)) *
          S.Y₂ l (j₂, c) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
    _ = ∑ l : Fin ℓ[U], (∑ b : Fin D, U (i₁, j₁) a b * S.X₂ (b, i₂) l) *
          S.Y₂ l (j₂, c) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [sum_sourceV_mul_Y₁ U S]
    _ = ∑ b : Fin D, U (i₁, j₁) a b *
        (∑ l : Fin ℓ[U], S.X₂ (b, i₂) l * S.Y₂ l (j₂, c)) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ b : Fin D, U (i₁, j₁) a b * U (i₂, j₂) b c := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Matrix.mul_apply, X₂_mul_Y₂_apply]
    _ = _ := by rw [Matrix.mul_apply]

/-- The two-site product factors through the two left source factors, the paper
gate $u=Y_2\mathbin{-}Y_1$, and the remaining $X_1$ factor:
$$
  (U^{i_1j_1}U^{i_2j_2})_{\alpha\gamma}
  =\sum_{\ell,r}(X_2)_{(\alpha,i_1),\ell}
    u_{(\ell,r),(j_1,j_2)}(X_1)_{(i_2,\gamma),r}.
$$

Source: CPSV17 equations `uuvv` and `uu`, lines 532--543. -/
theorem mul_apply_eq_sum_X₂_mul_sourceU_mul_X₁
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (i₁ j₁ i₂ j₂ : α) (a c : Fin D) :
    (U (i₁, j₁) * U (i₂, j₂)) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        S.X₂ (a, i₁) l * sourceU U S (l, r) (j₁, j₂) * S.X₁ (i₂, c) r := by
  simpa only [sourceU_apply] using
    mul_apply_eq_sum_of_sourceCut_factorizations U S.X₁ S.Y₁ S.X₂ S.Y₂
      S.sourceCutM₁_eq S.sourceCutM₂_eq i₁ j₁ i₂ j₂ a c

/-- The two-site operator block `U.blockOp 2` has the $X_2$--$u$--$X_1$ source form.

Source: CPSV17 equations `uuvv` and `uu`, lines 532--543. -/
theorem blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        S.X₂ (a, σ 0) l * sourceU U S (l, r) (τ 0, τ 1) * S.X₁ (σ 1, c) r := by
  rw [MPTensor.blockOp_two_apply]
  exact mul_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U S (σ 0) (τ 0) (σ 1) (τ 1) a c

/-- The two-site operator block `U.blockOp 2` has the $v$--$Y_1$--$Y_2$ source form.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem blockOp_two_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U S (σ 0, σ 1) (r, l) * S.Y₁ r (a, τ 0) * S.Y₂ l (τ 1, c) := by
  rw [MPTensor.blockOp_two_apply]
  exact mul_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ U S (σ 0) (τ 0) (σ 1) (τ 1) a c

/-- The concrete two-site block has the $X_2$--$u$--$X_1$ source form.

Source: CPSV17 equations `uuvv` and `uu`, lines 532--543. -/
theorem blockTwo_apply_eq_sum_X₂_mul_sourceU_mul_X₁ {d : ℕ} (U : MPOTensor d D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (i j : Fin (d * d)) (a c : Fin D) :
    blockTwo U (i, j) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        S.X₂ (a, (finProdFinEquiv.symm i).1) l *
          sourceU U S (l, r) (finProdFinEquiv.symm j) *
            S.X₁ ((finProdFinEquiv.symm i).2, c) r := by
  rw [blockTwo_eq_reindexPhysical_blockOp]
  simpa [reindexPhysical, finTwoArrowEquiv_symm_apply] using
    blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U S
      ((finTwoArrowEquiv (Fin d)).symm (finProdFinEquiv.symm i))
      ((finTwoArrowEquiv (Fin d)).symm (finProdFinEquiv.symm j)) a c

/-- The concrete two-site block has the $v$--$Y_1$--$Y_2$ source form.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem blockTwo_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ {d : ℕ} (U : MPOTensor d D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (i j : Fin (d * d)) (a c : Fin D) :
    blockTwo U (i, j) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U S (finProdFinEquiv.symm i) (r, l) *
          S.Y₁ r (a, (finProdFinEquiv.symm j).1) *
            S.Y₂ l ((finProdFinEquiv.symm j).2, c) := by
  rw [blockTwo_eq_reindexPhysical_blockOp]
  simpa [reindexPhysical, finTwoArrowEquiv_symm_apply] using
    blockOp_two_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ U S
      ((finTwoArrowEquiv (Fin d)).symm (finProdFinEquiv.symm i))
      ((finTwoArrowEquiv (Fin d)).symm (finProdFinEquiv.symm j)) a c

end SourceFactors

/-- Contracting the right source leg of the paper gate $v=X_1\mathbin{-}X_2$
with $Y_1$ leaves the open $X_2$ leg of the first tensor letter.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem sum_sourceV_mul_sourceY₁
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (i₁ j₁ i₂ : α) (a : Fin D) (l : Fin ℓ[U]) :
    (∑ r : Fin r[U],
      sourceV U ρ hρ (i₁, i₂) (r, l) * sourceY₁ U ρ hρ r (a, j₁)) =
      ∑ b : Fin D, U (i₁, j₁) a b * sourceX₂ U (b, i₂) l := by
  classical
  simp only [sourceV_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (∑ r : Fin r[U], sourceX₁ U ρ hρ (i₁, b) r *
          sourceY₁ U ρ hρ r (a, j₁)) * sourceX₂ U (b, i₂) l := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [← Matrix.mul_apply, sourceX₁_mul_sourceY₁_apply]

/-- The open two-site matrix product factors through the paper gate $v$ and
the two right source factors.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem mul_apply_eq_sum_sourceV_mul_sourceY₁_mul_sourceY₂
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (i₁ j₁ i₂ j₂ : α) (a c : Fin D) :
    (U (i₁, j₁) * U (i₂, j₂)) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U ρ hρ (i₁, i₂) (r, l) * sourceY₁ U ρ hρ r (a, j₁) *
          sourceY₂ U l (j₂, c) := by
  simpa [sourceFactors, sourceFactors_sourceV] using
    SourceFactors.mul_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ U
      (sourceFactors U ρ hρ) i₁ j₁ i₂ j₂ a c

/-- Pair-index reformulation of the open two-site factorization. The output
pair is \(q\), while \(j\) is the input pair. The name \(p\) remains reserved for the
retained output pair in the conjugated factor of a later Gram contraction.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. This source-$v$
identity does not prove equation `uUnitary` or Lemma `lemuisometry`, which concern
source gate $u$. -/
theorem mul_apply_eq_sum_sourceV_mul_sourceY₁_mul_sourceY₂_pair
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (q j : α × α) (a c : Fin D) :
    (U (q.1, j.1) * U (q.2, j.2)) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U ρ hρ q (r, l) * sourceY₁ U ρ hρ r (a, j.1) *
          sourceY₂ U l (j.2, c) :=
  mul_apply_eq_sum_sourceV_mul_sourceY₁_mul_sourceY₂ U ρ hρ
    q.1 j.1 q.2 j.2 a c

/-- The two-site operator block `U.blockOp 2` has the compact-SVD $X_2$--$u$--$X_1$ source
form.

Source: CPSV17 equations `uuvv` and `uu`, lines 532--543. -/
theorem blockOp_two_apply_eq_sum_sourceX₂_mul_sourceU_mul_sourceX₁
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        sourceX₂ U (a, σ 0) l * sourceU U ρ hρ (l, r) (τ 0, τ 1) *
          sourceX₁ U ρ hρ (σ 1, c) r := by
  simpa [sourceFactors, sourceFactors_sourceU] using
    SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U
      (sourceFactors U ρ hρ) σ τ a c

/-- The two-site operator block `U.blockOp 2` has the compact-SVD $v$--$Y_1$--$Y_2$ source
form.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem blockOp_two_apply_eq_sum_sourceV_mul_sourceY₁_mul_sourceY₂
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U ρ hρ (σ 0, σ 1) (r, l) * sourceY₁ U ρ hρ r (a, τ 0) *
          sourceY₂ U l (τ 1, c) := by
  simpa [sourceFactors, sourceFactors_sourceV] using
    SourceFactors.blockOp_two_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ U
      (sourceFactors U ρ hρ) σ τ a c

/-- The concrete two-site block has the compact-SVD $X_2$--$u$--$X_1$ source
form.

Source: CPSV17 equations `uuvv` and `uu`, lines 532--543. -/
theorem blockTwo_apply_eq_sum_sourceX₂_mul_sourceU_mul_sourceX₁ {d : ℕ} (U : MPOTensor d D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (i j : Fin (d * d)) (a c : Fin D) :
    blockTwo U (i, j) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        sourceX₂ U (a, (finProdFinEquiv.symm i).1) l *
          sourceU U ρ hρ (l, r) (finProdFinEquiv.symm j) *
            sourceX₁ U ρ hρ ((finProdFinEquiv.symm i).2, c) r := by
  simpa [sourceFactors, sourceFactors_sourceU] using
    SourceFactors.blockTwo_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U
      (sourceFactors U ρ hρ) i j a c

/-- The concrete two-site block has the compact-SVD $v$--$Y_1$--$Y_2$ source
form.

Source: CPSV17 equations `uuvv` and `vdagger`, lines 532--543. -/
theorem blockTwo_apply_eq_sum_sourceV_mul_sourceY₁_mul_sourceY₂ {d : ℕ} (U : MPOTensor d D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (i j : Fin (d * d)) (a c : Fin D) :
    blockTwo U (i, j) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        sourceV U ρ hρ (finProdFinEquiv.symm i) (r, l) *
          sourceY₁ U ρ hρ r (a, (finProdFinEquiv.symm j).1) *
            sourceY₂ U l ((finProdFinEquiv.symm j).2, c) := by
  simpa [sourceFactors, sourceFactors_sourceV] using
    SourceFactors.blockTwo_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ U
      (sourceFactors U ρ hρ) i j a c

end MPOTensor
