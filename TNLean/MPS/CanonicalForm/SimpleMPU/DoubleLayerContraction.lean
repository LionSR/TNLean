/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Matrix.MatrixReindex
import Mathlib.LinearAlgebra.BilinearForm.Properties
import QICLean.Algebra.Word.OrderedProduct
import QICLean.Algebra.Matrix.MatrixTracePairing
import QICLean.Algebra.Matrix.RankOneSandwich
import QICLean.Spectral.Eigenvalue.ShiftedZeroTraceNilpotent
import TNLean.MPS.Tensor.Physical.BlockingTransfer
import TNLean.MPS.Operator.Product.PhysicalBlocking
import TNLean.MPS.Operator.Unitary.Simple
import TNLean.MPS.CanonicalForm.SimpleMPU.TransferStabilization

/-!
# Double-layer blocking and mixed physical contractions

This file formalizes the first algebraic part of the blocking argument in
arXiv:1703.09188, Proposition `blockingsimple`, lines 390--409.

-/

open scoped Matrix BigOperators
open Matrix

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- Simultaneous reindexing of both physical coordinates commutes entrywise with
formation of the double layer. This is the local coordinate identity used to compare
iterated and direct physical blockings. -/
theorem doubleLayerTensor_reindexPhysical {α' : Type*} [Fintype α] [Fintype α']
    (e : α' ≃ α) (U : MPTensor (α × α) (Fin D)) (i j : α') :
    doubleLayerTensor (reindexPhysical e U) (i, j) = doubleLayerTensor U (e i, e j) := by
  classical
  simp only [doubleLayerTensor_apply, reindexPhysical]
  rw [← e.sum_comp]
  rfl

/-- Simultaneous reindexing of both physical coordinates commutes with formation of the
double layer. -/
theorem doubleLayerTensor_reindexPhysical_eq {α' : Type*} [Fintype α] [Fintype α']
    (e : α' ≃ α) (U : MPTensor (α × α) (Fin D)) :
    doubleLayerTensor (reindexPhysical e U) = reindexPhysical e (doubleLayerTensor U) := by
  funext ⟨i, j⟩
  exact doubleLayerTensor_reindexPhysical e U i j

/-- Physical blocking commutes with formation of the physical-adjoint double
layer. This is the local compatibility used when applying `WIsom` after
blocking.

Source: arXiv:1703.09188, lines 390--405. -/
theorem doubleLayerTensor_blockTensor {d : ℕ} (U : MPOTensor d D) (L : ℕ) :
    doubleLayerTensor (blockTensor U L) = blockTensor (doubleLayerTensor U) L := by
  rw [blockTensor, doubleLayerTensor_reindexPhysical_eq, doubleLayerTensor_blockOp]
  rfl

/-- A blocked double-layer letter encoded by two finite words is their
unblocked double-layer word evaluation. -/
@[simp] theorem doubleLayerTensor_blockTensor_decodeBlockEquiv_symm {d : ℕ}
    (U : MPOTensor d D) (L : ℕ) (σ τ : Fin L → Fin d) :
    doubleLayerTensor (blockTensor U L)
        ((Kraus.decodeBlockEquiv d L).symm σ, (Kraus.decodeBlockEquiv d L).symm τ) =
      evalWord (doubleLayerTensor U) (List.ofFn σ) (List.ofFn τ) := by
  rw [doubleLayerTensor_blockTensor, blockTensor_apply]
  simp [Kraus.wordOfBlock]

/-- Contract the two physical legs of an MPO letter against a physical matrix.
The transpose in the coefficient makes `contractPhysical W (single j i 1) = W (i, j)`.

Source: arXiv:1703.09188, equation `WIsom`, lines 390--395. -/
noncomputable def contractPhysical [Fintype α] (W : MPTensor (α × α) (Fin D))
    (X : Matrix α α ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ i : α, ∑ j : α, (X j i) • W (i, j)

@[simp] theorem contractPhysical_single [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) (i j : α) :
    contractPhysical W (Matrix.single j i 1) = W (i, j) := by
  classical
  simp only [contractPhysical]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Matrix.single, Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Matrix.single, Ne.symm ha]
  · simp

/-- Physical contraction is linear in the physical matrix. -/
noncomputable def contractPhysicalLinear [Fintype α] (W : MPTensor (α × α) (Fin D)) :
    Matrix α α ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun := contractPhysical W
  map_add' X Y := by simp [contractPhysical, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [contractPhysical, smul_smul, Finset.smul_sum]

@[simp] theorem contractPhysicalLinear_apply [Fintype α] (W : MPTensor (α × α) (Fin D))
    (X : Matrix α α ℂ) :
    contractPhysicalLinear W X = contractPhysical W X := rfl

/-- Physical contraction commutes with physical relabelling. -/
theorem contractPhysical_reindexPhysical {α' : Type*} [Fintype α] [Fintype α']
    (e : α' ≃ α) (W : MPTensor (α × α) (Fin D)) (X : Matrix α' α' ℂ) :
    contractPhysical (reindexPhysical e W) X =
      contractPhysical W (Matrix.reindex e e X) := by
  simp only [contractPhysical, reindexPhysical, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  simp

/-- The normalized physical diagonal of an MPO tensor. -/
noncomputable def normalizedDiagonal [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  (Fintype.card α : ℂ)⁻¹ • contractPhysical W 1

/-- Physical relabelling leaves the normalized physical diagonal unchanged. -/
theorem normalizedDiagonal_reindexPhysical {α' : Type*} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] (e : α' ≃ α) (W : MPTensor (α × α) (Fin D)) :
    normalizedDiagonal (reindexPhysical e W) = normalizedDiagonal W := by
  simp only [normalizedDiagonal, contractPhysical, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    reindexPhysical, Fintype.card_congr e]
  congr 1
  exact e.sum_comp (fun i : α ↦ W (i, i))

/-- The normalized diagonal turns operator blocking into matrix powers. -/
theorem normalizedDiagonal_blockOp [Fintype α] [DecidableEq α] (L : ℕ)
    (W : MPTensor (α × α) (Fin D)) :
    normalizedDiagonal (W.blockOp L) = normalizedDiagonal W ^ L := by
  have hdim : (Fintype.card (Fin L → α) : ℂ)⁻¹ = ((Fintype.card α : ℂ)⁻¹) ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  simp only [normalizedDiagonal, contractPhysical, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    blockOp_apply_eq_evalWord, hdim, evalWord_ofFn]
  have hprod := List.prod_ofFn_sum (fun _ : Fin L ↦ fun i : α ↦ W (i, i))
  rw [← hprod, smul_pow]
  congr 1
  simp [List.ofFn_const]

/-- The normalized diagonal turns physical blocking into matrix powers. -/
theorem normalizedDiagonal_blockTensor {d : ℕ} [NeZero d] (L : ℕ)
    (W : MPOTensor d D) :
    normalizedDiagonal (blockTensor W L) = normalizedDiagonal W ^ L := by
  rw [blockTensor, normalizedDiagonal_reindexPhysical, normalizedDiagonal_blockOp]

/-- A normalized physical-diagonal power is the normalized sum of diagonal
open words.

This is the algebraic expansion of the diagonal tail used in the complete
source-factor networks.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--600). -/
theorem normalizedDiagonal_pow_eq_sum_evalWord [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) (K : ℕ) :
    normalizedDiagonal W ^ K =
      ((Fintype.card α : ℂ)⁻¹) ^ K •
        ∑ τ : Fin K → α, evalWord W (List.ofFn τ) (List.ofFn τ) := by
  classical
  simp only [normalizedDiagonal, contractPhysical, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    evalWord_ofFn]
  rw [smul_pow]
  congr 1
  simpa [List.ofFn_const] using
    (List.prod_ofFn_sum (fun _ : Fin K ↦ fun i : α ↦ W (i, i)))

/-- The normalized diagonal of the physical-adjoint double layer is the
normalized transfer matrix, with the row and column pair indices explicitly
encoded by `finProdFinEquiv`.

Source: arXiv:1703.09188, equations `eq:transfer-op` and `WIsom`, lines
336--340 and 390--395. -/
theorem normalizedDiagonal_doubleLayerTensor [Fintype α] [DecidableEq α] [Nonempty α]
    (U : MPTensor (α × α) (Fin D)) :
    normalizedDiagonal (doubleLayerTensor U) =
      (transferMatrix (Kraus.transferMap (normalizedFlattening U))).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  classical
  have hd : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hnorm : ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) = (Fintype.card α : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
    simp
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨p₁, p₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨q₁, q₂⟩, rfl⟩
  simp only [normalizedDiagonal, contractPhysical, doubleLayerTensor_apply,
    normalizedFlattening, Kraus.transferMap_apply, transferMatrix,
    Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
    physicalAdjointTensor_apply, Matrix.kronecker_apply,
    Equiv.symm_apply_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.of_apply, ite_and, Finset.mul_sum, Finset.sum_mul]
  simp only [RCLike.star_def, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, mul_one,
    star_mul', star_inv₀, Complex.conj_ofReal, Finset.sum_ite_eq]
  let g : α × α → ℂ := fun x ↦
    ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) * U (x.1, x.2) p₂ q₂ *
      (((Real.sqrt (Fintype.card α) : ℂ)⁻¹) * (starRingEnd ℂ) (U (x.1, x.2) p₁ q₁))
  calc
    (∑ i : α, ∑ j : α,
        (Fintype.card α : ℂ)⁻¹ * ((starRingEnd ℂ) (U (j, i) p₁ q₁) * U (j, i) p₂ q₂)) =
        ∑ x : α × α, g x := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      apply Finset.sum_congr₂
      intro i _ j _
      simp only [g]
      rw [← hnorm]
      ring
    _ = _ := rfl

/-- The exact normalized diagonal after operator blocking is the corresponding power of
the normalized transfer matrix. Both sides use the explicit encoding
`Fin D × Fin D ≃ Fin (D * D)` in the same orientation.

Source: arXiv:1703.09188, lines 397--405. -/
theorem normalizedDiagonal_doubleLayerTensor_blockOp [Fintype α] [DecidableEq α] [Nonempty α]
    (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    normalizedDiagonal (doubleLayerTensor (U.blockOp L)) =
      (transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ L).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [doubleLayerTensor_blockOp, normalizedDiagonal_blockOp L,
    normalizedDiagonal_doubleLayerTensor]
  let E := transferMatrix (Kraus.transferMap (normalizedFlattening U))
  change (E.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) ^ L =
    (E ^ L).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  induction L with
  | zero =>
      simp [Matrix.submatrix_one_equiv]
  | succ L ih =>
      rw [pow_succ, pow_succ, ih]
      exact Matrix.submatrix_mul_equiv (E ^ L) E
        finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm

/-- The exact normalized diagonal after blocking is the corresponding power of
the normalized transfer matrix. Both sides use the explicit encoding
`Fin D × Fin D ≃ Fin (D * D)` in the same orientation.

Source: arXiv:1703.09188, lines 397--405. -/
theorem normalizedDiagonal_doubleLayerTensor_blockTensor {d : ℕ} [NeZero d]
    (U : MPOTensor d D) (L : ℕ) :
    normalizedDiagonal (doubleLayerTensor (blockTensor U L)) =
      (transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ L).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [blockTensor, doubleLayerTensor_reindexPhysical_eq, normalizedDiagonal_reindexPhysical,
    normalizedDiagonal_doubleLayerTensor_blockOp]

/-- At the MPU stabilization exponent, the normalized blocked double-layer
diagonal is the explicitly reindexed rank-one transfer projector.

Source: arXiv:1703.09188, lines 397--405. -/
theorem IsMPU.normalizedDiagonal_doubleLayerTensor_blockOp_eq_vecMulVec
    [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hD : 1 < D) :
    normalizedDiagonal
        (doubleLayerTensor (U.blockOp
          (hU.normalizedTransferStabilization hD).exponent)) =
      (Matrix.vecMulVec
        (hU.normalizedTransferStabilization hD).right
        (hU.normalizedTransferStabilization hD).left).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [normalizedDiagonal_doubleLayerTensor_blockOp]
  rw [(hU.normalizedTransferStabilization hD).power_eq]

/-- At the MPU stabilization exponent, the normalized blocked double-layer
diagonal is the explicitly reindexed rank-one transfer projector.

Source: arXiv:1703.09188, lines 397--405. -/
theorem IsMPU.normalizedDiagonal_doubleLayerTensor_blockTensor_eq_vecMulVec
    {d : ℕ} [NeZero d] [NeZero D] {U : MPOTensor d D} (hU : IsMPU U) (hD : 1 < D) :
    normalizedDiagonal
        (doubleLayerTensor (MPOTensor.blockTensor U
          (hU.normalizedTransferStabilization hD).exponent)) =
      (Matrix.vecMulVec
        (hU.normalizedTransferStabilization hD).right
        (hU.normalizedTransferStabilization hD).left).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [normalizedDiagonal_doubleLayerTensor_blockTensor]
  rw [(hU.normalizedTransferStabilization hD).power_eq]

/-- A supplied trace-one rank-one normalized transfer power at exponent \(J\)
remains the same rank-one projector after the further positive \(D^2\)
blocking, so the normalized diagonal of the direct length-\(JD^2\) operator block is the
explicitly reindexed projector.

Source: arXiv:1703.09188, lines 397--405. -/
theorem normalizedDiagonal_blockOp_mul_sq_eq_vecMulVec_of_transfer_power
    [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    (U : MPTensor (α × α) (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρtrace : Matrix.trace ρ = 1)
    (J : ℕ)
    (hpower : transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ J =
      Matrix.vecMulVec ρ.vec (1 : Matrix (Fin D) (Fin D) ℂ).vec) :
    normalizedDiagonal (doubleLayerTensor (U.blockOp (J * (D * D)))) =
      Matrix.vecMulVec
        (fun x : Fin (D * D) ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x : Fin (D * D) ↦
          (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)) := by
  let R := Matrix.vecMulVec ρ.vec (1 : Matrix (Fin D) (Fin D) ℂ).vec
  have hpair : (1 : Matrix (Fin D) (Fin D) ℂ).vec ⬝ᵥ ρ.vec = 1 := by
    rw [Matrix.vec_one_dotProduct_vec_eq_trace, hρtrace]
  have hRidem : R * R = R := by
    simp only [R, Matrix.vecMulVec_mul_vecMulVec, hpair, one_smul]
  have hDsq : 0 < D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
  have hpowpos : ∀ n : ℕ, 0 < n → R ^ n = R := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    clear hn
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hRidem]
  have hRpow : R ^ (D * D) = R := hpowpos _ hDsq
  have hpowerR :
      transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ J = R := hpower
  rw [normalizedDiagonal_doubleLayerTensor_blockOp, pow_mul, hpowerR, hRpow]
  rfl

/-- A supplied trace-one rank-one normalized transfer power at exponent \(J\)
remains the same rank-one projector after the further positive \(D^2\)
blocking, so the normalized diagonal of the direct length-\(JD^2\) block is the
explicitly reindexed projector.

Source: arXiv:1703.09188, lines 397--405. -/
theorem normalizedDiagonal_blockTensor_mul_sq_eq_vecMulVec_of_transfer_power
    {d : ℕ} [NeZero d] [NeZero D] (U : MPOTensor d D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρtrace : Matrix.trace ρ = 1)
    (J : ℕ)
    (hpower : transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ J =
      Matrix.vecMulVec ρ.vec (1 : Matrix (Fin D) (Fin D) ℂ).vec) :
    normalizedDiagonal (doubleLayerTensor (blockTensor U (J * (D * D)))) =
      Matrix.vecMulVec
        (fun x : Fin (D * D) ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x : Fin (D * D) ↦
          (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)) := by
  rw [blockTensor, doubleLayerTensor_reindexPhysical_eq, normalizedDiagonal_reindexPhysical]
  exact normalizedDiagonal_blockOp_mul_sq_eq_vecMulVec_of_transfer_power U ρ hρtrace J hpower

/-- The normalized double-layer diagonal of an MPU in canonical form II
stabilizes at the positive exponent \(J=\max(D^2-1,1)\) to the vectorized
rank-one projector \(\lvert\rho)(\Phi\rvert\) built from the ambient fixed
matrix recorded by the convention.

Source: arXiv:1703.09188, equation `Erightleft` (lines 269--281) and lines
397--405. -/
theorem IsMPUCanonicalFormII.normalizedDiagonal_pow_eq_vecMulVec
    [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    normalizedDiagonal (doubleLayerTensor U) ^ max (D * D - 1) 1 =
      Matrix.vecMulVec
        (fun x : Fin (D * D) ↦ hU.ρ.vec (finProdFinEquiv.symm x))
        (fun x : Fin (D * D) ↦
          (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)) := by
  have := hU.neZero_bond
  have := hU.nonempty_phys
  have h := normalizedDiagonal_doubleLayerTensor_blockOp U (max (D * D - 1) 1)
  rw [doubleLayerTensor_blockOp, normalizedDiagonal_blockOp] at h
  rw [h, hU.normalized_transfer_power_eq_vecMulVec]
  rfl

/-- A residual physical slice: subtract the identity coefficient from a physical
contraction. This is the basis-free form of the residual matrices `S_α` in
`WIsom`.

Source: arXiv:1703.09188, equation `WIsom`, lines 390--395. -/
noncomputable def residualSlice [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) (X : Matrix α α ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  contractPhysical W X - Matrix.trace X • normalizedDiagonal W

/-- Physical relabelling commutes with taking residual slices. -/
theorem residualSlice_reindexPhysical {α' : Type*} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] (e : α' ≃ α) (W : MPTensor (α × α) (Fin D))
    (X : Matrix α' α' ℂ) :
    residualSlice (reindexPhysical e W) X =
      residualSlice W (Matrix.reindex e e X) := by
  rw [residualSlice, residualSlice, contractPhysical_reindexPhysical,
    normalizedDiagonal_reindexPhysical, Matrix.trace_reindex]

@[simp] theorem residualSlice_one [Fintype α] [DecidableEq α] [Nonempty α]
    (W : MPTensor (α × α) (Fin D)) :
    residualSlice W 1 = 0 := by
  simp [residualSlice, normalizedDiagonal, Matrix.trace_one, Fintype.card_ne_zero]

/-- Every double-layer-style MPO letter splits into its normalized-diagonal
identity term and the residual slice against the dual physical matrix
`Matrix.single j i 1`.

Source: arXiv:1703.09188, equation `WIsom`, lines 390--395. -/
theorem entry_eq_diagonal_add_residual [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) (i j : α) :
    W (i, j) = (if i = j then (1 : ℂ) else 0) • normalizedDiagonal W +
      residualSlice W (Matrix.single j i 1) := by
  rw [residualSlice, contractPhysical_single]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Matrix.trace_single_eq_same]
    simp
  · rw [ite_eq_right hij, Matrix.trace_single_eq_of_ne j i (1 : ℂ) (Ne.symm hij)]
    simp

/-- Residual slices are contractions against the traceless projection
`X - (|α|⁻¹ * trace X) • 1`. -/
private theorem residualSlice_eq_contractPhysical_sub_trace [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) (X : Matrix α α ℂ) :
    residualSlice W X =
      contractPhysical W (X - (((Fintype.card α : ℂ)⁻¹ * Matrix.trace X) • 1)) := by
  change contractPhysical W X -
      Matrix.trace X • ((Fintype.card α : ℂ)⁻¹ • contractPhysical W 1) =
    contractPhysicalLinear W (X - (((Fintype.card α : ℂ)⁻¹ * Matrix.trace X) • 1))
  rw [map_sub, map_smul]
  simp only [contractPhysicalLinear_apply, smul_smul]
  rw [mul_comm (Matrix.trace X)]

/-- Residual slices are exactly contractions against traceless physical matrices. -/
theorem residualSlice_eq_contractPhysical_tracelessPart {d : ℕ} [NeZero d]
    (W : MPOTensor d D) (X : Matrix (Fin d) (Fin d) ℂ) :
    residualSlice W X = contractPhysical W (Matrix.tracelessPart X) := by
  simpa [Matrix.tracelessPart, Fintype.card_fin] using
    residualSlice_eq_contractPhysical_sub_trace W X

/-- Source-facing `WIsom` decomposition. There is a physical basis `σ` with a
distinguished identity vector and traceless remaining vectors, and virtual
coefficients `S`, such that every double-layer letter is the identity term
plus the residual basis terms. The coefficients are constructed by contracting
against the trace-dual basis.

Source: arXiv:1703.09188, equation `WIsom`, lines 390--395. -/
theorem exists_identity_add_traceless_decomposition {d : ℕ} [NeZero d]
    (W : MPOTensor d D) :
    ∃ (σ : Module.Basis (Fin (d * d)) ℂ (Matrix (Fin d) (Fin d) ℂ))
      (e : Fin (d * d)) (S : Fin (d * d) → Matrix (Fin D) (Fin D) ℂ),
      σ e = 1 ∧
      (∀ a, a ≠ e → Matrix.trace (σ a) = 0) ∧
      S e = normalizedDiagonal W ∧
      ∀ i j, W (i, j) =
        (if i = j then normalizedDiagonal W else 0) +
          ∑ a ∈ (Finset.univ.erase e), (σ a i j) • S a := by
  obtain ⟨σ, e, he, htr⟩ := Matrix.exists_identity_traceless_basis (d := d)
  let B := Matrix.traceBilinForm (Fin d)
  have hB : B.Nondegenerate := Matrix.traceBilinForm_nondegenerate
  let τ := B.dualBasis hB σ
  let S : Fin (d * d) → Matrix (Fin D) (Fin D) ℂ := fun a ↦ contractPhysical W (τ a)
  have hτe : τ e = ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    apply τ.ext_elem
    intro a
    rw [τ.repr_self, Finsupp.single_apply]
    rw [LinearMap.BilinForm.dualBasis_repr_apply]
    simp only [B, Matrix.traceBilinForm_apply, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.one_mul, smul_eq_mul]
    by_cases hae : a = e
    · subst a
      rw [he, Matrix.trace_one, Fintype.card_fin, ite_eq_left rfl]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]
    · rw [htr a hae, mul_zero, ite_eq_right (Ne.symm hae)]
  have hSe : S e = normalizedDiagonal W := by
    simp only [S, hτe, normalizedDiagonal, Fintype.card_fin]
    change contractPhysicalLinear W (((d : ℂ)⁻¹) • 1) = _
    rw [map_smul]
    rfl
  have hfull (i j : Fin d) : W (i, j) = ∑ a : Fin (d * d), (σ a i j) • S a := by
    have hexpand := τ.sum_repr (Matrix.single j i (1 : ℂ))
    calc
      W (i, j) = contractPhysicalLinear W (Matrix.single j i (1 : ℂ)) := by simp
      _ = contractPhysicalLinear W
          (∑ a : Fin (d * d), (τ.repr (Matrix.single j i (1 : ℂ)) a) • τ a) := by
            rw [hexpand]
      _ = ∑ a : Fin (d * d), (σ a i j) • S a := by
            simp only [map_sum, map_smul, contractPhysicalLinear_apply, S]
            apply Finset.sum_congr rfl
            intro a _
            congr 1
            rw [LinearMap.BilinForm.dualBasis_repr_apply]
            simp [B, Matrix.traceBilinForm_apply, Matrix.trace_single_mul]
  refine ⟨σ, e, S, he, htr, hSe, ?_⟩
  intro i j
  rw [hfull i j, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hSe]
  simp [he, Matrix.one_apply]

/-- Multilinear extraction from a closed MPO identity. Contracting every physical
site against `X k` turns the closed virtual product into the product of the
physical traces.

The assumption `1 < N` matches the lengths controlled by `IsMPU`; the algebraic
statement itself only needs the displayed closed-chain equality.

Source: arXiv:1703.09188, lines 405--410. -/
theorem trace_prod_contractPhysical_of_mpo_eq_one [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D)) {N : ℕ}
    (hW : mpo W N = (1 : Matrix (Fin N → α) (Fin N → α) ℂ))
    (X : Fin N → Matrix α α ℂ) :
    Matrix.trace (List.ofFn (fun k ↦ contractPhysical W (X k))).prod =
      ∏ k, Matrix.trace (X k) := by
  classical
  change Matrix.trace
      (List.ofFn (fun k ↦ ∑ i : α, ∑ j : α, ((X k) j i) • W (i, j))).prod = _
  rw [List.prod_ofFn_sum]
  simp_rw [List.prod_ofFn_sum]
  change Matrix.trace
      (∑ σ : Fin N → α, ∑ τ : Fin N → α,
        (List.ofFn (fun k ↦ ((X k) (τ k) (σ k)) • W (σ k, τ k))).prod) = _
  rw [Finset.sum_comm]
  have hdistrib :
      Matrix.trace
          (∑ τ : Fin N → α, ∑ σ : Fin N → α,
            (List.ofFn (fun k ↦ ((X k) (τ k) (σ k)) • W (σ k, τ k))).prod) =
        ∑ τ : Fin N → α, ∑ σ : Fin N → α,
          (∏ k, (X k) (τ k) (σ k)) *
            Matrix.trace (List.ofFn (fun k ↦ W (σ k, τ k))).prod := by
    rw [Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [List.prod_ofFn_smul, Matrix.trace_smul]
    rfl
  rw [hdistrib]
  have hentry (σ τ : Fin N → α) :
      Matrix.trace (List.ofFn (fun k ↦ W (σ k, τ k))).prod =
        if σ = τ then 1 else 0 := by
    have h := congrArg (fun M ↦ M σ τ) hW
    simpa [mpo_apply, mpoMatrixEntry, evalWord_ofFn, Matrix.one_apply] using h
  simp_rw [hentry]
  simp only [mul_ite, mul_one, mul_zero]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag]
  exact (Fintype.prod_sum (fun k i ↦ (X k) i i)).symm

/-- The multilinear contraction identity for the double layer of an MPU. -/
theorem IsMPU.trace_prod_contractPhysical_doubleLayerTensor [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {N : ℕ} (hN : 1 < N)
    (X : Fin N → Matrix α α ℂ) :
    Matrix.trace
        (List.ofFn (fun k ↦ contractPhysical (doubleLayerTensor U) (X k))).prod =
      ∏ k, Matrix.trace (X k) := by
  apply trace_prod_contractPhysical_of_mpo_eq_one
  rw [mpo_doubleLayerTensor, hU.conjTranspose_mpo_mul_mpo hN]

/-- A family of physical contractions has zero closed virtual trace as soon as
one physical factor is traceless. -/
theorem IsMPU.trace_prod_contractPhysical_doubleLayerTensor_eq_zero_of_exists_trace_eq_zero
    [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 1 < N) (X : Fin N → Matrix α α ℂ)
    (hX : ∃ k, Matrix.trace (X k) = 0) :
    Matrix.trace
        (List.ofFn (fun k ↦ contractPhysical (doubleLayerTensor U) (X k))).prod = 0 := by
  rw [hU.trace_prod_contractPhysical_doubleLayerTensor hN]
  obtain ⟨k, hk⟩ := hX
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- Every closed word of residual slices has zero trace at lengths greater
than one. This is the direct closed-chain consequence of MPU unitarity.

**Scope restriction (N > 1):** The source states the assertion for every
positive length; this auxiliary theorem treats only `N > 1`. The one-letter case is
recovered below in `IsMPU.trace_residualSlice_doubleLayerTensor_eq_zero`, and
the full result is `IsMPU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero_of_pos`.
See `docs/paper-gaps/mpu_one_letter_mixed_residual_trace.tex`.

Source: arXiv:1703.09188, lines 405--410. -/
theorem IsMPU.trace_prod_residualSlice_doubleLayerTensor_eq_zero
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 1 < N) (X : Fin N → Matrix α α ℂ) :
    Matrix.trace
        (List.ofFn (fun k ↦ residualSlice (doubleLayerTensor U) (X k))).prod = 0 := by
  simp_rw [residualSlice_eq_contractPhysical_sub_trace]
  apply hU.trace_prod_contractPhysical_doubleLayerTensor_eq_zero_of_exists_trace_eq_zero hN
  let k : Fin N := ⟨0, by omega⟩
  refine ⟨k, ?_⟩
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α))]
  ring

/-- Every individual residual slice of the double layer of an MPU is traceless.
The proof recovers the missing one-letter moment from the moments at all lengths
greater than one by nilpotence.

**Local fix (shifted nilpotence):** The source asserts the one-letter trace as
part of its all-positive statement. Here it is proved after the `N > 1` auxiliary theorem
by shifted nilpotence, reversing the local proof order. See
`docs/paper-gaps/mpu_one_letter_mixed_residual_trace.tex`.

Source: arXiv:1703.09188, lines 405--410. -/
theorem IsMPU.trace_residualSlice_doubleLayerTensor_eq_zero
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (X : Matrix α α ℂ) :
    Matrix.trace (residualSlice (doubleLayerTensor U) X) = 0 := by
  classical
  let A := residualSlice (doubleLayerTensor U) X
  have hpow : ∀ N : ℕ, 1 < N → Matrix.trace (A ^ N) = 0 := by
    intro N hN
    have h := hU.trace_prod_residualSlice_doubleLayerTensor_eq_zero
      hN (fun _ : Fin N ↦ X)
    simpa [A, List.ofFn_const, List.prod_replicate] using h
  have hnil := Matrix.isNilpotent_of_forall_trace_pow_eq_zero_of_one_lt A hpow
  exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-- A site is either the normalized identity coefficient or a residual slice. -/
noncomputable def mixedResidualFactor [Fintype α] [DecidableEq α]
    (W : MPTensor (α × α) (Fin D))
    (isResidual : Bool) (X : Matrix α α ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  if isResidual then residualSlice W X else normalizedDiagonal W

/-- Every mixed closed word of length greater than one containing at least
one residual factor has zero trace. This is the direct closed-chain proof of the
basis-free residual-slice form of the mixed `S'_α` trace identity.

**Scope restriction (N > 1):** The source states the assertion for every
positive length; this auxiliary theorem treats only `N > 1`. The complete positive-length
statement is `IsMPU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero_of_pos`,
whose one-letter branch uses shifted nilpotence. See
`docs/paper-gaps/mpu_one_letter_mixed_residual_trace.tex`.

Source: arXiv:1703.09188, lines 405--410. -/
theorem IsMPU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 1 < N)
    (isResidual : Fin N → Bool)
    (X : Fin N → Matrix α α ℂ)
    (hmixed : ∃ k, isResidual k = true) :
    Matrix.trace
        (List.ofFn (fun k ↦ mixedResidualFactor (doubleLayerTensor U)
          (isResidual k) (X k))).prod = 0 := by
  let Y : Fin N → Matrix α α ℂ := fun k ↦
    if isResidual k then
      X k - (((Fintype.card α : ℂ)⁻¹ * Matrix.trace (X k)) • 1)
    else ((Fintype.card α : ℂ)⁻¹) • 1
  have hfactor (k : Fin N) :
      mixedResidualFactor (doubleLayerTensor U) (isResidual k) (X k) =
        contractPhysical (doubleLayerTensor U) (Y k) := by
    simp only [mixedResidualFactor, Y]
    by_cases hk : isResidual k = true
    · simp only [hk, ↓reduceIte, residualSlice_eq_contractPhysical_sub_trace]
    · have hk' : isResidual k = false := Bool.eq_false_of_not_eq_true hk
      simp only [hk', Bool.false_eq, normalizedDiagonal]
      change ((Fintype.card α : ℂ)⁻¹) • contractPhysical (doubleLayerTensor U) 1 =
        contractPhysicalLinear (doubleLayerTensor U) (((Fintype.card α : ℂ)⁻¹) • 1)
      rw [map_smul]
      rfl
  simp_rw [hfactor]
  apply hU.trace_prod_contractPhysical_doubleLayerTensor_eq_zero_of_exists_trace_eq_zero hN
  obtain ⟨k, hk⟩ := hmixed
  refine ⟨k, ?_⟩
  simp only [Y, hk, ↓reduceIte, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α))]
  ring

/-- Every positive-length mixed closed word containing at least one residual
factor has zero trace, including a single residual letter.

**Local fix (shifted nilpotence):** The proof first establishes the `N > 1`
auxiliary theorem and then recovers `N = 1` through the nilpotence of a residual slice,
reversing the source's local proof order. See
`docs/paper-gaps/mpu_one_letter_mixed_residual_trace.tex`.

Source: arXiv:1703.09188, lines 405--410. -/
theorem IsMPU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero_of_pos
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 0 < N)
    (isResidual : Fin N → Bool)
    (X : Fin N → Matrix α α ℂ)
    (hmixed : ∃ k, isResidual k = true) :
    Matrix.trace
        (List.ofFn (fun k ↦ mixedResidualFactor (doubleLayerTensor U)
          (isResidual k) (X k))).prod = 0 := by
  by_cases hN' : 1 < N
  · exact hU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero
      hN' isResidual X hmixed
  · have hN_one : N = 1 := by omega
    subst N
    obtain ⟨k, hk⟩ := hmixed
    have hk0 : isResidual 0 = true := by
      simpa only [Subsingleton.elim k 0] using hk
    simpa [List.ofFn_succ, mixedResidualFactor, hk0] using
      hU.trace_residualSlice_doubleLayerTensor_eq_zero (X 0)

/-- A nonempty residual word is annihilated when sandwiched by a rank-one
normalized diagonal. The trace premise is derived by adjoining the normalized
diagonal as one extra closed-chain factor.

Source: arXiv:1703.09188, equation `ESE=0`, lines 405--409. -/
theorem IsMPU.normalizedDiagonal_mul_prod_residualSlice_mul_normalizedDiagonal_eq_zero
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {m : ℕ} (hm : 0 < m) (X : Fin m → Matrix α α ℂ)
    (ρ Φ : Fin (D * D) → ℂ)
    (hE : normalizedDiagonal (doubleLayerTensor U) = Matrix.vecMulVec ρ Φ) :
    normalizedDiagonal (doubleLayerTensor U) *
        (List.ofFn (fun k ↦ residualSlice (doubleLayerTensor U) (X k))).prod *
      normalizedDiagonal (doubleLayerTensor U) = 0 := by
  let isResidual : Fin (m + 1) → Bool := Fin.cases false (fun _ ↦ true)
  let X' : Fin (m + 1) → Matrix α α ℂ := Fin.cases 0 X
  have hmixed : ∃ k, isResidual k = true := by
    let k : Fin m := ⟨0, hm⟩
    exact ⟨k.succ, rfl⟩
  have hclosed := hU.trace_prod_mixedResidualFactor_doubleLayerTensor_eq_zero
    (N := m + 1) (by omega) isResidual X' hmixed
  have htrace : Matrix.trace
      ((List.ofFn (fun k ↦ residualSlice (doubleLayerTensor U) (X k))).prod *
        normalizedDiagonal (doubleLayerTensor U)) = 0 := by
    rw [Matrix.trace_mul_comm]
    simpa [isResidual, X', mixedResidualFactor, List.ofFn_succ] using hclosed
  exact Matrix.rankOne_sandwich_eq_zero_of_trace _ _ ρ Φ hE htrace

/-- If a normalized transfer power is rank one, every nonempty residual word
of the corresponding operator-blocked double layer is annihilated by its normalized
diagonal.

Source: arXiv:1703.09188, equation `ESE=0`, lines 405--409. -/
theorem IsMPU.blockOp_normalizedDiagonal_sandwich_residual_prod_eq_zero
    [Fintype α] [DecidableEq α] [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (J : ℕ) (hJ : 0 < J) (ρ Φ : Fin D × Fin D → ℂ)
    (hpower : transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ J =
      Matrix.vecMulVec ρ Φ)
    {m : ℕ} (hm : 0 < m)
    (X : Fin m → Matrix (Fin J → α) (Fin J → α) ℂ) :
    let V := U.blockOp J
    normalizedDiagonal (doubleLayerTensor V) *
        (List.ofFn (fun k ↦ residualSlice (doubleLayerTensor V) (X k))).prod *
      normalizedDiagonal (doubleLayerTensor V) = 0 := by
  let V := U.blockOp J
  have hV : IsMPU V := hU.blockOp J hJ
  let ρ' : Fin (D * D) → ℂ := fun i ↦ ρ (finProdFinEquiv.symm i)
  let Φ' : Fin (D * D) → ℂ := fun i ↦ Φ (finProdFinEquiv.symm i)
  have hE : normalizedDiagonal (doubleLayerTensor V) = Matrix.vecMulVec ρ' Φ' := by
    change normalizedDiagonal (doubleLayerTensor (U.blockOp J)) = _
    rw [normalizedDiagonal_doubleLayerTensor_blockOp, hpower]
    rfl
  exact hV.normalizedDiagonal_mul_prod_residualSlice_mul_normalizedDiagonal_eq_zero
    hm X ρ' Φ' hE

/-- If a normalized transfer power is rank one, every nonempty residual word
of the corresponding blocked double layer is annihilated by its normalized
diagonal. This theorem performs the physical blocking, explicit product-index
reindexing, mixed-trace extraction, trace rotation, and rank-one sandwich.

Source: arXiv:1703.09188, equation `ESE=0`, lines 405--409. -/
theorem IsMPU.blocked_normalizedDiagonal_sandwich_residual_prod_eq_zero
    {d : ℕ} [NeZero d] {U : MPOTensor d D} (hU : IsMPU U)
    (J : ℕ) (hJ : 0 < J) (ρ Φ : Fin D × Fin D → ℂ)
    (hpower : transferMatrix (Kraus.transferMap (normalizedFlattening U)) ^ J =
      Matrix.vecMulVec ρ Φ)
    {m : ℕ} (hm : 0 < m)
    (X : Fin m → Matrix (Fin (Kraus.blockPhysDim d J))
      (Fin (Kraus.blockPhysDim d J)) ℂ) :
    let V := MPOTensor.blockTensor U J
    normalizedDiagonal (doubleLayerTensor V) *
        (List.ofFn (fun k ↦ residualSlice (doubleLayerTensor V) (X k))).prod *
      normalizedDiagonal (doubleLayerTensor V) = 0 := by
  dsimp only
  rw [MPOTensor.blockTensor, doubleLayerTensor_reindexPhysical_eq,
    normalizedDiagonal_reindexPhysical]
  simp_rw [residualSlice_reindexPhysical]
  exact hU.blockOp_normalizedDiagonal_sandwich_residual_prod_eq_zero J hJ ρ Φ hpower hm
    (fun k ↦ Matrix.reindex (Kraus.decodeBlockEquiv d J) (Kraus.decodeBlockEquiv d J) (X k))

end MPOTensor
