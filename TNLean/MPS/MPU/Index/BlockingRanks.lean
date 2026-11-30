/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.Operator.Unitary.SourceFactors
import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Source-cut ranks under physical blocking

This module proves the blocking upper bounds for the right and left source-cut
ranks in the proof of Proposition IV.2 (`index-well-defined`) of
[Cirac--Perez-Garcia--Schuch--Verstraete 2017, arXiv:1703.09188], lines 697--703.
The first pair of results bounds a direct block one site longer. Iteration gives
the factor $|\alpha|^{k-k_0}$ between any two direct blocking lengths $k_0 \leq k$.

The orientations follow the paper: the right rank $r$ is the rank of
$\mathcal M_1$, while the left rank $\ell$ is the rank of $\mathcal M_2$.
No simplicity or MPU hypothesis is needed for these rank inequalities.

## Main results

* `rightRank_blockOp_succ_le`: one-site right-rank bound.
* `leftRank_blockOp_succ_le`: one-site left-rank bound.
* `rightRank_blockOp_le_pow_mul`: iterated right-rank bound.
* `leftRank_blockOp_le_pow_mul`: iterated left-rank bound.
* `blockingRanks_eq_pow_mul_of_products`: simultaneous exact rank growth.
* `rightRank_blockOp_eq_pow_mul_of_products`: exact right-rank growth.
* `leftRank_blockOp_eq_pow_mul_of_products`: exact left-rank growth.
-/

open scoped BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

private lemma sourceCutSVD_factorization_apply
    {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℂ} {r : ℕ}
    (S : SourceCutSVD M r) (row : ι) (col : κ) :
    ∑ q, Matrix.conjTranspose S.V row q * (S.diagonal * S.U) q col = M row col := by
  have hfactor : M = Matrix.conjTranspose S.V * (S.diagonal * S.U) := by
    simpa only [Matrix.mul_assoc] using S.factorization
  have h := congrArg (fun A => A row col) hfactor
  simpa only [Matrix.mul_apply] using h.symm

/-- The left factor for the first source cut after adjoining one blocked site.

Source: CPSV17 equations `II_SVD` and `eq:sf-svd`, lines 450--486, as used in
Proposition `index-well-defined`, lines 697--703. -/
private noncomputable def rightSuccLeft [DecidableEq α]
    (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    Matrix ((Fin (k + 1) → α) × Fin D) (α × Fin r[U.blockOp k]) ℂ :=
  fun (I, β) (i, q) =>
    if i = I 0 then
      Matrix.conjTranspose (sourceSVD₁ (U.blockOp k)).V (I ∘ Fin.succ, β) q
    else 0

/-- The right factor for the first source cut after adjoining one blocked site.

Source: CPSV17 equations `II_SVD` and `eq:sf-svd`, lines 450--486, as used in
Proposition `index-well-defined`, lines 697--703. -/
private noncomputable def rightSuccRight [DecidableEq α]
    (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    Matrix (α × Fin r[U.blockOp k]) (Fin D × (Fin (k + 1) → α)) ℂ :=
  fun (i, q) (a, J) =>
    ∑ γ : Fin D,
      ((sourceSVD₁ (U.blockOp k)).diagonal *
        (sourceSVD₁ (U.blockOp k)).U) q (γ, J ∘ Fin.succ) *
          U (i, J 0) a γ

/-- The first source cut after adjoining one blocked site factors through a space of
size $|\alpha|\,r[\operatorname{blockOp}(U,k)]$.

Source: CPSV17 equations `II_SVD` and `eq:sf-svd`, lines 450--486, as used in
Proposition `index-well-defined`, lines 697--703. -/
private theorem sourceCutM₁_blockOp_succ_factorization [DecidableEq α]
    (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    sourceCutM₁ (U.blockOp (k + 1)) =
      rightSuccLeft U k * rightSuccRight U k := by
  let S := sourceSVD₁ (U.blockOp k)
  ext ⟨I, β⟩ ⟨a, J⟩
  symm
  simp only [sourceCutM₁_apply, Matrix.mul_apply, rightSuccLeft, rightSuccRight]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (I 0)]
  · simp only [ite_eq_left]
    change (∑ q, Matrix.conjTranspose S.V (I ∘ Fin.succ, β) q *
      ∑ γ, (S.diagonal * S.U) q (γ, J ∘ Fin.succ) *
        U (I 0, J 0) a γ) = _
    calc
      _ = ∑ γ, U (I 0, J 0) a γ *
          ∑ q, Matrix.conjTranspose S.V (I ∘ Fin.succ, β) q *
            (S.diagonal * S.U) q (γ, J ∘ Fin.succ) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr₂ fun γ _ q _ ↦ ?_
            ring
      _ = ∑ γ, U (I 0, J 0) a γ *
            sourceCutM₁ (U.blockOp k) (I ∘ Fin.succ, β) (γ, J ∘ Fin.succ) := by
            apply Finset.sum_congr rfl
            intro γ _
            rw [sourceCutSVD_factorization_apply S]
      _ = (U (I 0, J 0) * U.blockOp k (I ∘ Fin.succ, J ∘ Fin.succ)) a β := by
            simp only [sourceCutM₁_apply, Matrix.mul_apply]
      _ = U.blockOp (k + 1) (I, J) a β := by
            rw [MPTensor.blockOp_succ_apply]
  · intro i hi
    simp [hi]

/-- Blocking one additional site multiplies the right source-cut rank by at most $|\alpha|$.

This is the one-site form of the right-rank upper bound in the proof of
arXiv:1703.09188, Proposition IV.2 (`index-well-defined`), lines 697--703. -/
theorem rightRank_blockOp_succ_le (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    r[U.blockOp (k + 1)] ≤ Fintype.card α * r[U.blockOp k] := by
  classical
  rw [rightRank, sourceCutM₁_blockOp_succ_factorization]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width (rightSuccLeft U k)).trans_eq (by simp))

/-- Blocking one additional site multiplies the left source-cut rank by at most $|\alpha|$.

This is the one-site form of the left-rank upper bound in the proof of
arXiv:1703.09188, Proposition IV.2 (`index-well-defined`), lines 697--703. -/
theorem leftRank_blockOp_succ_le (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    ℓ[U.blockOp (k + 1)] ≤ Fintype.card α * ℓ[U.blockOp k] := by
  calc ℓ[U.blockOp (k + 1)]
      = r[(physicalAdjointTensor U).blockOp (k + 1)] := by
        rw [← physicalAdjointTensor_blockOp, rightRank_physicalAdjointTensor]
    _ ≤ Fintype.card α * r[(physicalAdjointTensor U).blockOp k] :=
        rightRank_blockOp_succ_le (physicalAdjointTensor U) k
    _ = Fintype.card α * ℓ[U.blockOp k] := by
        rw [← physicalAdjointTensor_blockOp, rightRank_physicalAdjointTensor]

/-- Between direct blocking lengths $k_0 \leq k$, the right rank grows by at most
$|\alpha|^{k-k_0}$.

This is the right-rank inequality in the proof of arXiv:1703.09188,
Proposition IV.2 (`index-well-defined`), lines 697--703. -/
theorem rightRank_blockOp_le_pow_mul (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) :
    r[U.blockOp k] ≤ Fintype.card α ^ (k - k₀) * r[U.blockOp k₀] := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      calc
        r[U.blockOp (k + 1)] ≤ Fintype.card α * r[U.blockOp k] :=
          rightRank_blockOp_succ_le U k
        _ ≤ Fintype.card α * (Fintype.card α ^ (k - k₀) * r[U.blockOp k₀]) :=
          Nat.mul_le_mul_left (Fintype.card α) ih
        _ = Fintype.card α ^ (k + 1 - k₀) * r[U.blockOp k₀] := by
          rw [Nat.succ_sub (by omega), pow_succ]
          simp [Nat.mul_assoc, Nat.mul_comm]

/-- Between direct blocking lengths $k_0 \leq k$, the left rank grows by at most
$|\alpha|^{k-k_0}$.

This is the left-rank inequality in the proof of arXiv:1703.09188,
Proposition IV.2 (`index-well-defined`), lines 697--703. -/
theorem leftRank_blockOp_le_pow_mul (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) :
    ℓ[U.blockOp k] ≤ Fintype.card α ^ (k - k₀) * ℓ[U.blockOp k₀] := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      calc
        ℓ[U.blockOp (k + 1)] ≤ Fintype.card α * ℓ[U.blockOp k] :=
          leftRank_blockOp_succ_le U k
        _ ≤ Fintype.card α * (Fintype.card α ^ (k - k₀) * ℓ[U.blockOp k₀]) :=
          Nat.mul_le_mul_left (Fintype.card α) ih
        _ = Fintype.card α ^ (k + 1 - k₀) * ℓ[U.blockOp k₀] := by
          rw [Nat.succ_sub (by omega), pow_succ]
          simp [Nat.mul_assoc, Nat.mul_comm]

/-- If the endpoint right--left rank products have their physical-dimension
values, then both blocking rank bounds are saturated.

This is the arithmetic saturation step in the proof of arXiv:1703.09188,
Proposition IV.2 (`index-well-defined`), line 703. The endpoint product
identities are supplied explicitly; a later application of the paper's
fundamental theorem will establish them for simple MPU blocks.

**Local fix (rank-product exponent):** Source line 703 prints $d^k$; consistently
with Theorem III.8 and the blocked physical dimension $d^k$, the endpoint
product is $d^{2k}$. See
`docs/paper-gaps/mpu_blocking_rank_product_exponent.tex`. -/
theorem blockingRanks_eq_pow_mul_of_products (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) (hd : 0 < Fintype.card α)
    (hprod₀ : r[U.blockOp k₀] * ℓ[U.blockOp k₀] = Fintype.card α ^ (2 * k₀))
    (hprod : r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k)) :
    r[U.blockOp k] = Fintype.card α ^ (k - k₀) * r[U.blockOp k₀] ∧
      ℓ[U.blockOp k] = Fintype.card α ^ (k - k₀) * ℓ[U.blockOp k₀] := by
  apply eq_and_eq_of_pos_of_le_of_mul_le_mul
  · exact Nat.pos_of_mul_pos_right (hprod.symm ▸ Nat.pow_pos hd)
  · exact Nat.pos_of_mul_pos_left (hprod.symm ▸ Nat.pow_pos hd)
  · exact rightRank_blockOp_le_pow_mul U h
  · exact leftRank_blockOp_le_pow_mul U h
  · rw [hprod]
    calc
      Fintype.card α ^ (k - k₀) * r[U.blockOp k₀] *
          (Fintype.card α ^ (k - k₀) * ℓ[U.blockOp k₀]) =
          Fintype.card α ^ (2 * (k - k₀)) *
            (r[U.blockOp k₀] * ℓ[U.blockOp k₀]) := by ring
      _ = Fintype.card α ^ (2 * (k - k₀)) * Fintype.card α ^ (2 * k₀) := by rw [hprod₀]
      _ = Fintype.card α ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
    exact le_rfl

/-- The right source-cut rank attains its blocking upper bound when
$r_{k₀}\ell_{k₀}=|\alpha|^{2k₀}$ and $r_k\ell_k=|\alpha|^{2k}$.

This is the right-rank conclusion of the saturation step in the proof of
arXiv:1703.09188, Proposition IV.2 (`index-well-defined`), line 703.

**Local fix (rank-product exponent):** Source line 703 prints $d^k$; consistently
with Theorem III.8 and the blocked physical dimension $d^k$, the endpoint
product is $d^{2k}$. See
`docs/paper-gaps/mpu_blocking_rank_product_exponent.tex`. -/
theorem rightRank_blockOp_eq_pow_mul_of_products (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) (hd : 0 < Fintype.card α)
    (hprod₀ : r[U.blockOp k₀] * ℓ[U.blockOp k₀] = Fintype.card α ^ (2 * k₀))
    (hprod : r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k)) :
    r[U.blockOp k] = Fintype.card α ^ (k - k₀) * r[U.blockOp k₀] :=
  (blockingRanks_eq_pow_mul_of_products U h hd hprod₀ hprod).1

/-- The left source-cut rank attains its blocking upper bound when
$r_{k₀}\ell_{k₀}=|\alpha|^{2k₀}$ and $r_k\ell_k=|\alpha|^{2k}$.

This is the left-rank conclusion of the saturation step in the proof of
arXiv:1703.09188, Proposition IV.2 (`index-well-defined`), line 703.

**Local fix (rank-product exponent):** Source line 703 prints $d^k$; consistently
with Theorem III.8 and the blocked physical dimension $d^k$, the endpoint
product is $d^{2k}$. See
`docs/paper-gaps/mpu_blocking_rank_product_exponent.tex`. -/
theorem leftRank_blockOp_eq_pow_mul_of_products (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) (hd : 0 < Fintype.card α)
    (hprod₀ : r[U.blockOp k₀] * ℓ[U.blockOp k₀] = Fintype.card α ^ (2 * k₀))
    (hprod : r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k)) :
    ℓ[U.blockOp k] = Fintype.card α ^ (k - k₀) * ℓ[U.blockOp k₀] :=
  (blockingRanks_eq_pow_mul_of_products U h hd hprod₀ hprod).2

end MPOTensor
