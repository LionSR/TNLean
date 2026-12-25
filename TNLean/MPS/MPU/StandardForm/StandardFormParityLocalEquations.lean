/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.CanonicalForm.StandardFormParityCounterexample
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import TNLean.MPS.Operator.Unitary.StaircaseGates
public import TNLean.MPS.Operator.Unitary.StandardForm
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse

/-!
# Local standard-form equations for the parity witness and the chiral witness

This file formalizes the remaining explicit witnesses documented in
`docs/paper-gaps/mpu_standard_form_parity_gap.tex` for the unblocked parity
reading of the Fundamental Theorem of matrix product unitaries
(arXiv:1703.09188, Theorem `FundamentalMPU`, lines 624--648) and the
even-length convention in the local chirality criterion
(arXiv:1703.09188, Proposition `PropChiral`, lines 1209--1252).

1. For `U = I` and `V = -I` on `ℂ²` (`StandardFormParityCounterexample.lean`),
   we prove `U^(N) = I` and `V^(N) = (-1)^N I` at all lengths `N`, construct
   the note's source factors `X'₁ = X'₂ = -I₂`, `Y'₁ = Y'₂ = Z'₁ = Z'₂ = I₂` and
   two-site standard-form data, and verify that `(x, y, z) = (-I₂, -I₂, 1)`
   satisfies both printed local equations `(SFuu)` and `(SFvv)` (in half-factor
   and contracted-gate form) while `mpo V N ≠ mpo U N` at every odd `N` (in
   particular `N = 3`). We also verify `(SFuu)` and contracted `(SFvv)` for the
   coinciding gates of `parityNegativeSourceFactors`.
2. For `PropChiral`, we define the 1D scalar tensor `𝒰 = e^{iπ/4}` (`d = 1`,
   `D = 1`), prove it is a simple canonical-form-II MPU with `ρ = 1`, build its
   source factors and two-site standard form `W = 𝒰₂` with `(u, v) = (i, 1)`,
   prove `W^(2n) = (-1)^n I` is self-adjoint while `W^(2n + 1)` is not (in
   particular `W^(1) = i ≠ -i = W^(1)†`), and verify the four-spin `PropChiral`
   relation with `σ = -1` (and impossibility of `σ = +1`).
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix

namespace MPOTensor

/-! ### All-length periodic operators for the parity witness -/

/-- On every periodic chain of length `N`, `parityIdentityTensor` generates the
identity operator (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
theorem mpo_parityIdentityTensor (N : ℕ) : mpo parityIdentityTensor N = 1 :=
  mpo_idTensor 2 N

/-- On every periodic chain of length `N`, `parityNegativeIdentityTensor`
generates `(-1)^N I` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`,
equation `eq:mpu_standard_form_parity_closed`). -/
theorem mpo_parityNegativeIdentityTensor (N : ℕ) :
    mpo parityNegativeIdentityTensor N = ((-1 : ℂ) ^ N) • 1 := by
  rw [parityNegativeIdentityTensor, mpo_smul, mpo_parityIdentityTensor]

/-- The periodic operators of `parityNegativeIdentityTensor` and
`parityIdentityTensor` agree at every even length
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
theorem mpo_parityNegativeIdentityTensor_eq_of_even {N : ℕ} (hN : Even N) :
    mpo parityNegativeIdentityTensor N = mpo parityIdentityTensor N := by
  rw [mpo_parityNegativeIdentityTensor, mpo_parityIdentityTensor, hN.neg_one_pow, one_smul]

/-- The periodic operators of `parityNegativeIdentityTensor` and
`parityIdentityTensor` disagree at every odd length
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
theorem mpo_parityNegativeIdentityTensor_ne_of_odd {N : ℕ} (hN : Odd N) :
    mpo parityNegativeIdentityTensor N ≠ mpo parityIdentityTensor N := by
  rw [mpo_parityNegativeIdentityTensor, mpo_parityIdentityTensor, hN.neg_one_pow]
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ ↦ M (fun _ ↦ 0) (fun _ ↦ 0)) h
  norm_num at h00

/-! ### Explicit note source factors and local `(SFuu)` and `(SFvv)` equations -/

/-- Identification of the left source-rank spaces of `parityIdentityTensor` and
`parityNegativeIdentityTensor`, both of dimension two. -/
noncomputable def parityLeftRankEquiv :
    Fin ℓ[parityIdentityTensor] ≃ Fin ℓ[parityNegativeIdentityTensor] :=
  finCongr (leftRank_parityIdentityTensor.trans leftRank_parityNegativeIdentityTensor.symm)

/-- Identification of the right source-rank spaces of `parityIdentityTensor` and
`parityNegativeIdentityTensor`, both of dimension two. -/
noncomputable def parityRightRankEquiv :
    Fin r[parityIdentityTensor] ≃ Fin r[parityNegativeIdentityTensor] :=
  finCongr (rightRank_parityIdentityTensor.trans rightRank_parityNegativeIdentityTensor.symm)

/-- Multiplication of two reindexed matrices across a shared equivalence. -/
private theorem reindex_mul_reindex_eq {l m n l' m' n' : Type*}
    [Fintype m] [Fintype m'] (el : l ≃ l') (em : m ≃ m') (en : n ≃ n')
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    Matrix.reindex el em A * Matrix.reindex em en B = Matrix.reindex el en (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ el em en A B

/-- The source factors of `parityNegativeIdentityTensor` from
`docs/paper-gaps/mpu_standard_form_parity_gap.tex` (equation
`eq:mpu_standard_form_parity_gap_3`): `X'₁ = X'₂ = -I₂` and
`Y'₁ = Y'₂ = Z'₁ = Z'₂ = I₂` for `ρ = 1` (arXiv:1703.09188, lines 479--506). -/
noncomputable def parityNegativeNoteSourceFactors :
    SourceFactors parityNegativeIdentityTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) where
  X₁ := -Matrix.reindex (Equiv.refl _) parityRightRankEquiv parityIdentitySourceFactors.X₁
  Y₁ := Matrix.reindex parityRightRankEquiv (Equiv.refl _) parityIdentitySourceFactors.Y₁
  Z₁ := Matrix.reindex (Equiv.refl _) parityRightRankEquiv parityIdentitySourceFactors.Z₁
  X₂ := -Matrix.reindex (Equiv.refl _) parityLeftRankEquiv parityIdentitySourceFactors.X₂
  Y₂ := Matrix.reindex parityLeftRankEquiv (Equiv.refl _) parityIdentitySourceFactors.Y₂
  Z₂ := Matrix.reindex (Equiv.refl _) parityLeftRankEquiv parityIdentitySourceFactors.Z₂
  sourceCutM₁_eq := by
    rw [Matrix.neg_mul, reindex_mul_reindex_eq, ← parityIdentitySourceFactors.sourceCutM₁_eq,
      sourceCutM₁_parityNegativeIdentityTensor, sourceCutM₁_parityIdentityTensor]
    ext ⟨i, β⟩ ⟨α, j⟩; rfl
  sourceCutM₂_eq := by
    rw [Matrix.neg_mul, reindex_mul_reindex_eq, ← parityIdentitySourceFactors.sourceCutM₂_eq,
      sourceCutM₂_parityNegativeIdentityTensor, sourceCutM₂_parityIdentityTensor]
    ext ⟨α, i⟩ ⟨j, β⟩; rfl
  X₁_weighted_isometry := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.conjTranspose_reindex,
      ← Matrix.reindex_refl_refl (sourceWeight (α := Fin 2) (1 : Matrix (Fin 1) (Fin 1) ℂ)),
      reindex_mul_reindex_eq, reindex_mul_reindex_eq,
      parityIdentitySourceFactors.X₁_weighted_isometry]
    simp
  X₂_isometry := by
    rw [Matrix.IsIsometry, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact Matrix.IsIsometry.reindex _ parityIdentitySourceFactors.X₂_isometry
      (Equiv.refl _) parityLeftRankEquiv
  Y₁_mul_Z₁ := by
    rw [reindex_mul_reindex_eq, parityIdentitySourceFactors.Y₁_mul_Z₁]; simp
  Y₂_mul_Z₂ := by
    rw [reindex_mul_reindex_eq, parityIdentitySourceFactors.Y₂_mul_Z₂]; simp

/-- Reindexed identification of `sourceU` for `parityNegativeNoteSourceFactors`. -/
private theorem sourceU_parityNegativeNote_eq_reindex :
    SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeNoteSourceFactors =
      Matrix.reindex (Equiv.prodCongr parityLeftRankEquiv parityRightRankEquiv) (Equiv.refl _)
        (SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors) := by
  ext ⟨l, r⟩ ⟨i₁, i₂⟩
  -- explicit proofs: the kernel would otherwise unfold the source ranks to compare casts
  simp -implicitDefEqProofs [SourceFactors.sourceU_apply, parityNegativeNoteSourceFactors]

/-- Reindexed identification of `sourceV` for `parityNegativeNoteSourceFactors`. -/
private theorem sourceV_parityNegativeNote_eq_reindex :
    SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeNoteSourceFactors =
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr parityRightRankEquiv parityLeftRankEquiv)
        (SourceFactors.sourceV parityIdentityTensor parityIdentitySourceFactors) := by
  ext ⟨j₁, j₂⟩ ⟨r, l⟩
  -- explicit proofs: the kernel would otherwise unfold the source ranks to compare casts
  simp -implicitDefEqProofs [SourceFactors.sourceV_apply, parityNegativeNoteSourceFactors]

/-- The gate `u = Y'₂ - Y'₁` of `parityNegativeNoteSourceFactors` is the identity
`δ_{l i₁} δ_{r i₂}` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`,
equation `eq:mpu_standard_form_parity_gates`). -/
theorem sourceU_parityNegativeNote_apply (l : Fin ℓ[parityNegativeIdentityTensor])
    (r : Fin r[parityNegativeIdentityTensor]) (i₁ i₂ : Fin 2) :
    SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeNoteSourceFactors
        (l, r) (i₁, i₂) =
      if (l : ℕ) = (i₁ : ℕ) ∧ (r : ℕ) = (i₂ : ℕ) then 1 else 0 := by
  rw [sourceU_parityNegativeNote_eq_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [sourceU_parityIdentity_apply]
  simp -implicitDefEqProofs [parityLeftRankEquiv, parityRightRankEquiv]

/-- The gate `v = X'₁ - X'₂` of `parityNegativeNoteSourceFactors` is the identity
`δ_{j₁ r} δ_{j₂ l}`: the minus signs on `X'₁` and `X'₂` cancel
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`,
equation `eq:mpu_standard_form_parity_gates`). -/
theorem sourceV_parityNegativeNote_apply (j₁ j₂ : Fin 2)
    (r : Fin r[parityNegativeIdentityTensor])
    (l : Fin ℓ[parityNegativeIdentityTensor]) :
    SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeNoteSourceFactors
        (j₁, j₂) (r, l) =
      if (j₁ : ℕ) = (r : ℕ) ∧ (j₂ : ℕ) = (l : ℕ) then 1 else 0 := by
  rw [sourceV_parityNegativeNote_eq_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [sourceV_parityIdentity_apply]
  simp -implicitDefEqProofs [parityLeftRankEquiv, parityRightRankEquiv]

/-- Both source gates of `parityIdentitySourceFactors` are unitary. -/
private theorem sourceUV_parityIdentity_isUnitaryBetween :
    (SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors).IsUnitaryBetween ∧
      (SourceFactors.sourceV parityIdentityTensor
        parityIdentitySourceFactors).IsUnitaryBetween := by
  refine ⟨?_, ?_⟩
  · have h : SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors =
        Matrix.reindex (Equiv.prodCongr (finCongr leftRank_parityIdentityTensor.symm)
          (finCongr rightRank_parityIdentityTensor.symm)) (Equiv.refl _)
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext ⟨l, r⟩ ⟨i₁, i₂⟩; rw [sourceU_parityIdentity_apply]
      simp [Matrix.one_apply, Prod.mk.injEq, Fin.ext_iff, eq_comm]
    rw [h]; exact Matrix.isUnitaryBetween_one.reindex _ _ _
  · have h : SourceFactors.sourceV parityIdentityTensor parityIdentitySourceFactors =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr
          (finCongr rightRank_parityIdentityTensor.symm)
          (finCongr leftRank_parityIdentityTensor.symm))
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext ⟨j₁, j₂⟩ ⟨r, l⟩; rw [sourceV_parityIdentity_apply]
      simp [Matrix.one_apply, Prod.mk.injEq, Fin.ext_iff]
    rw [h]; exact Matrix.isUnitaryBetween_one.reindex _ _ _

/-- Explicit two-site standard-form data for `parityIdentityTensor.blockOp 2`
from `parityIdentitySourceFactors` (arXiv:1703.09188, Definition `SF`,
lines 603--622; `docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
noncomputable def parityIdentityStandardFormData :
    TwoSiteStandardFormData (parityIdentityTensor.blockOp 2)
      (SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors)
      (SourceFactors.sourceV parityIdentityTensor parityIdentitySourceFactors) where
  phys_nonempty := inferInstance
  bond_pos := by decide
  left_pos := by rw [leftRank_parityIdentityTensor]; decide
  right_pos := by rw [rightRank_parityIdentityTensor]; decide
  X₁ := parityIdentitySourceFactors.X₁
  X₂ := parityIdentitySourceFactors.X₂
  u_unitary := by exact sourceUV_parityIdentity_isUnitaryBetween.1
  v_unitary := by exact sourceUV_parityIdentity_isUnitaryBetween.2
  v_apply _ _ _ _ := rfl
  W_apply i j a c := SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁
    parityIdentityTensor parityIdentitySourceFactors i j a c

/-- Explicit two-site standard-form data for `parityNegativeIdentityTensor.blockOp 2`
from `parityNegativeNoteSourceFactors` (arXiv:1703.09188, Definition `SF`,
lines 603--622; `docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
noncomputable def parityNegativeNoteStandardFormData :
    TwoSiteStandardFormData (parityNegativeIdentityTensor.blockOp 2)
      (SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeNoteSourceFactors)
      (SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeNoteSourceFactors) where
  phys_nonempty := inferInstance
  bond_pos := by decide
  left_pos := by rw [leftRank_parityNegativeIdentityTensor]; decide
  right_pos := by rw [rightRank_parityNegativeIdentityTensor]; decide
  X₁ := parityNegativeNoteSourceFactors.X₁
  X₂ := parityNegativeNoteSourceFactors.X₂
  u_unitary := by
    rw [sourceU_parityNegativeNote_eq_reindex]
    exact sourceUV_parityIdentity_isUnitaryBetween.1.reindex _ _ _
  v_unitary := by
    rw [sourceV_parityNegativeNote_eq_reindex]
    exact sourceUV_parityIdentity_isUnitaryBetween.2.reindex _ _ _
  v_apply _ _ _ _ := rfl
  W_apply i j a c := SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁
    parityNegativeIdentityTensor parityNegativeNoteSourceFactors i j a c

/-- Local left-leg gauge unitary `x = -I₂` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
noncomputable def parityGaugeX :
    Matrix.unitaryGroup (Fin ℓ[parityNegativeIdentityTensor]) ℂ :=
  ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

/-- Local right-leg gauge unitary `y = -I₂` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
noncomputable def parityGaugeY :
    Matrix.unitaryGroup (Fin r[parityNegativeIdentityTensor]) ℂ :=
  ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

/-- Local virtual-bond gauge unitary `z = 1`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
def parityGaugeZ : Matrix.unitaryGroup (Fin 1) ℂ := 1

/-- Adjoint of `parityGaugeX` is `-I₂`. -/
private theorem star_parityGaugeX : star parityGaugeX.val = -1 := by
  change star (-1 : Matrix _ _ ℂ) = -1; simp

/-- Adjoint of `parityGaugeY` is `-I₂`. -/
private theorem star_parityGaugeY : star parityGaugeY.val = -1 := by
  change star (-1 : Matrix _ _ ℂ) = -1; simp

/-- The Kronecker product `(-I) ⊗ (-I)` equals the identity matrix. -/
private theorem neg_one_kronecker_neg_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ((-1 : Matrix α α ℂ) ⊗ₖ (-1 : Matrix β β ℂ)) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]

/-- **Printed equation `(SFuu)` holds for `(U, V) = (I, -I)` with `x = y = -I₂`**:
`u_V = (x ⊗ y) u_U`. Source: arXiv:1703.09188, Theorem `FundamentalMPU`,
equation `SFuu`, lines 633--646; `docs/paper-gaps/mpu_standard_form_parity_gap.tex`. -/
theorem parity_local_SFuu :
    SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeNoteSourceFactors =
      (parityGaugeX.val ⊗ₖ parityGaugeY.val) *
        Matrix.reindex (Equiv.prodCongr parityLeftRankEquiv parityRightRankEquiv) (Equiv.refl _)
          (SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors) := by
  have hxy : parityGaugeX.val ⊗ₖ parityGaugeY.val = 1 := neg_one_kronecker_neg_one
  rw [hxy, Matrix.one_mul, sourceU_parityNegativeNote_eq_reindex]

/-- **Printed half-factor equation `(SFvv)` (left factor `X₂`) holds with
`(x, z) = (-I₂, 1)`**: `X'₂ = (z ⊗ I₂) X₂ x†`. Source: arXiv:1703.09188,
Theorem `FundamentalMPU`, equation `SFvv`, lines 633--646;
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`. -/
theorem parity_local_SFvv_X₂ :
    parityNegativeNoteSourceFactors.X₂ =
      Matrix.reindex (Equiv.refl _) parityLeftRankEquiv
        ((parityGaugeZ.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          parityIdentitySourceFactors.X₂) * star parityGaugeX.val := by
  rw [show parityGaugeZ.val = 1 from rfl, star_parityGaugeX,
    Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]; rfl

/-- **Printed half-factor equation `(SFvv)` (right factor `X₁`) holds with
`(y, z) = (-I₂, 1)`**: `X'₁ = (I₂ ⊗ conj z) X₁ y†`. Source: arXiv:1703.09188,
Theorem `FundamentalMPU`, equation `SFvv`, lines 633--646;
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`. -/
theorem parity_local_SFvv_X₁ :
    parityNegativeNoteSourceFactors.X₁ =
      Matrix.reindex (Equiv.refl _) parityRightRankEquiv
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (star parityGaugeZ.val).transpose) *
          parityIdentitySourceFactors.X₁) * star parityGaugeY.val := by
  have hz : (star parityGaugeZ.val).transpose = 1 := by
    change (star (1 : Matrix (Fin 1) (Fin 1) ℂ)).transpose = 1; simp
  rw [hz, star_parityGaugeY, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.mul_one]; rfl

/-- **Contracted shifted-gate equation `(SFvv)` holds for `(U, V) = (I, -I)` with
`x = y = -I₂`**: `v_V = v_U (y† ⊗ x†)`. Source: arXiv:1703.09188, Theorem
`FundamentalMPU`, equation `SFvv`, lines 633--646;
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`. -/
theorem parity_local_SFvv_gate :
    SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeNoteSourceFactors =
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr parityRightRankEquiv parityLeftRankEquiv)
        (SourceFactors.sourceV parityIdentityTensor parityIdentitySourceFactors) *
        (star parityGaugeY.val ⊗ₖ star parityGaugeX.val) := by
  rw [star_parityGaugeX, star_parityGaugeY, neg_one_kronecker_neg_one, Matrix.mul_one,
    sourceV_parityNegativeNote_eq_reindex]

/-- The coinciding gates `u, v` of `parityIdentitySourceFactors` and
`parityNegativeSourceFactors` (`StandardFormParityCounterexample.lean`)
likewise satisfy `(SFuu)` and contracted `(SFvv)` with `x = y = -I₂`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). -/
theorem parity_coinciding_gates_local_SFuu_SFvv :
    SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeSourceFactors =
        (parityGaugeX.val ⊗ₖ parityGaugeY.val) *
          Matrix.reindex (Equiv.prodCongr parityLeftRankEquiv parityRightRankEquiv) (Equiv.refl _)
            (SourceFactors.sourceU parityIdentityTensor parityIdentitySourceFactors) ∧
      SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeSourceFactors =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr parityRightRankEquiv parityLeftRankEquiv)
          (SourceFactors.sourceV parityIdentityTensor parityIdentitySourceFactors) *
          (star parityGaugeY.val ⊗ₖ star parityGaugeX.val) := by
  have hUeq :
      SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeSourceFactors =
        SourceFactors.sourceU parityNegativeIdentityTensor parityNegativeNoteSourceFactors := by
    ext ⟨l, r⟩ ⟨i₁, i₂⟩; rw [sourceU_parityNegative_apply, sourceU_parityNegativeNote_apply]
  have hVeq :
      SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeSourceFactors =
        SourceFactors.sourceV parityNegativeIdentityTensor parityNegativeNoteSourceFactors := by
    ext ⟨j₁, j₂⟩ ⟨r, l⟩; rw [sourceV_parityNegative_apply, sourceV_parityNegativeNote_apply]
  rw [hUeq, hVeq]; exact ⟨parity_local_SFuu, parity_local_SFvv_gate⟩

/-- **Refutation of the unblocked converse of `FundamentalMPU` with explicit
local equations `(SFuu)` and `(SFvv)`.** There exist simple canonical-form-II
MPUs `U, V : MPOTensor 2 1`, source factorizations with unitary two-site
standard-form gates, and unitaries `(x, y, z) = (-I₂, -I₂, 1)` satisfying
`(SFuu)`, both half-factor equations of `(SFvv)`, and the contracted gate
equation of `(SFvv)`, while `mpo U 3 ≠ mpo V 3` (and `mpo U N ≠ mpo V N` for
every odd `N`). Source: arXiv:1703.09188, Theorem `FundamentalMPU`, lines
624--648; `docs/paper-gaps/mpu_standard_form_parity_gap.tex`. -/
theorem exists_simple_canonicalFormII_SFuu_SFvv_mpo_three_ne :
    ∃ (U V : MPOTensor 2 1)
      (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
      (S : SourceFactors U hU.ρ) (T : SourceFactors V hV.ρ)
      (el : Fin ℓ[U] ≃ Fin ℓ[V]) (er : Fin r[U] ≃ Fin r[V])
      (x : Matrix.unitaryGroup (Fin ℓ[V]) ℂ)
      (y : Matrix.unitaryGroup (Fin r[V]) ℂ)
      (z : Matrix.unitaryGroup (Fin 1) ℂ),
      IsMPUSimple U ∧ IsMPUSimple V ∧
      Nonempty (TwoSiteStandardFormData (U.blockOp 2)
        (SourceFactors.sourceU U S) (SourceFactors.sourceV U S)) ∧
      Nonempty (TwoSiteStandardFormData (V.blockOp 2)
        (SourceFactors.sourceU V T) (SourceFactors.sourceV V T)) ∧
      SourceFactors.sourceU V T =
        (x.val ⊗ₖ y.val) *
          Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) (SourceFactors.sourceU U S) ∧
      T.X₂ = Matrix.reindex (Equiv.refl _) el
          ((z.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * S.X₂) * star x.val ∧
      T.X₁ = Matrix.reindex (Equiv.refl _) er
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (star z.val).transpose) * S.X₁) * star y.val ∧
      SourceFactors.sourceV V T =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) (SourceFactors.sourceV U S) *
          (star y.val ⊗ₖ star x.val) ∧
      mpo U 3 ≠ mpo V 3 ∧ (∀ N, Odd N → mpo U N ≠ mpo V N) := by
  obtain ⟨hU, hρU⟩ := parityIdentityTensor_exists_canonicalFormII
  obtain ⟨hV, hρV⟩ := parityNegativeIdentityTensor_exists_canonicalFormII
  refine ⟨parityIdentityTensor, parityNegativeIdentityTensor, hU, hV, ?_⟩
  revert hρU hρV; generalize hU.ρ = ρU; generalize hV.ρ = ρV; rintro rfl rfl
  exact ⟨parityIdentitySourceFactors, parityNegativeNoteSourceFactors,
    parityLeftRankEquiv, parityRightRankEquiv, parityGaugeX, parityGaugeY, parityGaugeZ,
    isMPUSimple_parityIdentityTensor, isMPUSimple_parityNegativeIdentityTensor,
    ⟨parityIdentityStandardFormData⟩, ⟨parityNegativeNoteStandardFormData⟩,
    parity_local_SFuu, parity_local_SFvv_X₂, parity_local_SFvv_X₁, parity_local_SFvv_gate,
    Ne.symm mpo_parityNegativeIdentityTensor_three_ne,
    fun N hN ↦ Ne.symm (mpo_parityNegativeIdentityTensor_ne_of_odd hN)⟩

/-! ### One-dimensional scalar witness for `PropChiral` -/

/-- The scalar phase `e^{iπ/4}` of the 1D `PropChiral` witness
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
noncomputable def chiralPhase : ℂ := Complex.exp (Complex.I * Real.pi / 4)

/-- Squaring `e^{iπ/4}` yields `i`. -/
theorem chiralPhase_sq : chiralPhase ^ 2 = Complex.I := by
  rw [chiralPhase, sq, ← Complex.exp_add,
    show (Complex.I * Real.pi / 4 : ℂ) + Complex.I * Real.pi / 4 = Real.pi / 2 * Complex.I by
      ring,
    Complex.exp_pi_div_two_mul_I]

/-- The scalar `e^{iπ/4}` has modulus one (`star c * c = 1`). -/
theorem star_chiralPhase_mul_self : star chiralPhase * chiralPhase = 1 := by
  rw [chiralPhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : starRingEnd ℂ (Complex.I * Real.pi / 4) + Complex.I * Real.pi / 4 = 0 := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [h, Complex.exp_zero]

/-- The scalar `e^{iπ/4}` is nonzero. -/
theorem chiralPhase_ne_zero : chiralPhase ≠ 0 := Complex.exp_ne_zero _

/-- The 1D (`d = 1`, `D = 1`) scalar MPU tensor `𝒰 = e^{iπ/4}` from
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4
(arXiv:1703.09188, Proposition `PropChiral`, lines 1209--1252). -/
noncomputable def chiralPhaseTensor : MPOTensor 1 1 := chiralPhase • idTensor 1

/-- The scalar tensor `𝒰 = e^{iπ/4}` is a simple matrix product unitary
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem isMPUSimple_chiralPhaseTensor : IsMPUSimple chiralPhaseTensor := by
  have hdouble := doubleLayerTensor_smul_of_star_mul_self chiralPhase (idTensor 1)
    star_chiralPhase_mul_self
  obtain ⟨a, b, h₁, h₂⟩ := isMPUSimple_idTensor 1
  exact ⟨a, b, by simpa only [chiralPhaseTensor, hdouble] using h₁,
    by simpa only [chiralPhaseTensor, hdouble] using h₂⟩

/-- The scalar tensor `𝒰 = e^{iπ/4}` is in canonical form II with `ρ = 1`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem chiralPhaseTensor_exists_canonicalFormII :
    ∃ h : IsMPUCanonicalFormII chiralPhaseTensor, h.ρ = 1 := by
  have hU := isMPUSimple_chiralPhaseTensor.isMPU
  refine hU.exists_canonicalFormII_of_supplied_transfer_power 1 Matrix.PosDef.one (by simp) 1 ?_
  rw [pow_one, hU.normalized_transfer_matrix_eq_one_fin_one]
  ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i; fin_cases j; fin_cases k; fin_cases l
  simp [Matrix.vecMulVec_apply]

/-- Both source cuts of `chiralPhaseTensor` equal `e^{iπ/4} · I₁`. -/
private theorem sourceCuts_chiralPhaseTensor :
    sourceCutM₁ chiralPhaseTensor =
        chiralPhase • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) ∧
      sourceCutM₂ chiralPhaseTensor =
        chiralPhase • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
  constructor <;>
  · ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a; fin_cases b; fin_cases c; fin_cases d
    simp [chiralPhaseTensor, idTensor]

/-- The right source rank of `chiralPhaseTensor` is one. -/
theorem rightRank_chiralPhaseTensor : r[chiralPhaseTensor] = 1 := by
  rw [rightRank, sourceCuts_chiralPhaseTensor.1,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero chiralPhase_ne_zero),
    Matrix.rank_one]; simp

/-- The left source rank of `chiralPhaseTensor` is one. -/
theorem leftRank_chiralPhaseTensor : ℓ[chiralPhaseTensor] = 1 := by
  rw [leftRank, sourceCuts_chiralPhaseTensor.2,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero chiralPhase_ne_zero),
    Matrix.rank_one]; simp

/-- Constant `1 × 1` matrix on subsingleton index types. -/
def chiralConst (α β : Type*) (c : ℂ) : Matrix α β ℂ := fun _ _ ↦ c

/-- Multiplication of `(1 × 1) × 1` by `1 × (1 × 1)` constant matrices. -/
private theorem chiralConst_mul_chiralConst (c₁ c₂ : ℂ) :
    chiralConst (Fin 1 × Fin 1) (Fin 1) c₁ * chiralConst (Fin 1) (Fin 1 × Fin 1) c₂ =
      (c₁ * c₂) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a; fin_cases b; fin_cases c; fin_cases d
  simp [chiralConst, Matrix.mul_apply]

/-- Multiplication of `1 × (1 × 1)` by `(1 × 1) × 1` constant matrices. -/
private theorem chiralConst_mul_chiralConst_scalar (c₁ c₂ : ℂ) :
    chiralConst (Fin 1) (Fin 1 × Fin 1) c₁ * chiralConst (Fin 1 × Fin 1) (Fin 1) c₂ =
      (c₁ * c₂) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b; fin_cases a; fin_cases b; simp [chiralConst, Matrix.mul_apply]

/-- Explicit source factors of `chiralPhaseTensor` for `ρ = 1`: `X₁ = X₂ = 1`,
`Y₁ = Y₂ = e^{iπ/4}`, `Z₁ = Z₂ = e^{-iπ/4}`, giving gates `u = i` and `v = 1`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
noncomputable def chiralPhaseSourceFactors :
    SourceFactors chiralPhaseTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) where
  X₁ := Matrix.reindex (Equiv.refl _) (finCongr rightRank_chiralPhaseTensor.symm)
    (chiralConst _ _ 1)
  Y₁ := Matrix.reindex (finCongr rightRank_chiralPhaseTensor.symm) (Equiv.refl _)
    (chiralConst _ _ chiralPhase)
  Z₁ := Matrix.reindex (Equiv.refl _) (finCongr rightRank_chiralPhaseTensor.symm)
    (chiralConst _ _ chiralPhase⁻¹)
  X₂ := Matrix.reindex (Equiv.refl _) (finCongr leftRank_chiralPhaseTensor.symm)
    (chiralConst _ _ 1)
  Y₂ := Matrix.reindex (finCongr leftRank_chiralPhaseTensor.symm) (Equiv.refl _)
    (chiralConst _ _ chiralPhase)
  Z₂ := Matrix.reindex (Equiv.refl _) (finCongr leftRank_chiralPhaseTensor.symm)
    (chiralConst _ _ chiralPhase⁻¹)
  sourceCutM₁_eq := by
    rw [sourceCuts_chiralPhaseTensor.1, reindex_mul_reindex_eq,
      chiralConst_mul_chiralConst, one_mul]; rfl
  sourceCutM₂_eq := by
    rw [sourceCuts_chiralPhaseTensor.2, reindex_mul_reindex_eq,
      chiralConst_mul_chiralConst, one_mul]; rfl
  X₁_weighted_isometry := by
    rw [Matrix.conjTranspose_reindex,
      ← Matrix.reindex_refl_refl (sourceWeight (α := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)),
      reindex_mul_reindex_eq, reindex_mul_reindex_eq,
      show sourceWeight (α := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 from
        Matrix.one_kronecker_one, Matrix.mul_one,
      show (chiralConst (Fin 1 × Fin 1) (Fin 1) 1)ᴴ = chiralConst _ _ 1 by
        ext a b; simp [chiralConst],
      chiralConst_mul_chiralConst_scalar, one_mul, one_smul]; simp
  X₂_isometry := by
    refine Matrix.IsIsometry.reindex _ ?_ (Equiv.refl _) (finCongr leftRank_chiralPhaseTensor.symm)
    change (chiralConst (Fin 1 × Fin 1) (Fin 1) 1)ᴴ * chiralConst _ _ 1 = 1
    rw [show (chiralConst (Fin 1 × Fin 1) (Fin 1) 1)ᴴ = chiralConst _ _ 1 by
      ext a b; simp [chiralConst], chiralConst_mul_chiralConst_scalar, one_mul, one_smul]
  Y₁_mul_Z₁ := by
    rw [reindex_mul_reindex_eq, chiralConst_mul_chiralConst_scalar,
      mul_inv_cancel₀ chiralPhase_ne_zero, one_smul]; simp
  Y₂_mul_Z₂ := by
    rw [reindex_mul_reindex_eq, chiralConst_mul_chiralConst_scalar,
      mul_inv_cancel₀ chiralPhase_ne_zero, one_smul]; simp

/-- The source gate `u` of `chiralPhaseSourceFactors` equals `i`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem sourceU_chiralPhase_apply (l : Fin ℓ[chiralPhaseTensor])
    (r : Fin r[chiralPhaseTensor]) (i₁ i₂ : Fin 1) :
    SourceFactors.sourceU chiralPhaseTensor chiralPhaseSourceFactors (l, r) (i₁, i₂) =
      Complex.I := by
  rw [SourceFactors.sourceU_apply, Fin.sum_univ_one]
  simpa [chiralPhaseSourceFactors, chiralConst, sq] using chiralPhase_sq

/-- The source gate `v` of `chiralPhaseSourceFactors` equals `1`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem sourceV_chiralPhase_apply (j₁ j₂ : Fin 1)
    (r : Fin r[chiralPhaseTensor]) (l : Fin ℓ[chiralPhaseTensor]) :
    SourceFactors.sourceV chiralPhaseTensor chiralPhaseSourceFactors (j₁, j₂) (r, l) = 1 := by
  simp [SourceFactors.sourceV_apply, chiralPhaseSourceFactors, chiralConst]

/-- The two-site blocked tensor `W = 𝒰₂` of `chiralPhaseTensor` is `i` times the
two-site block of `idTensor 1` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`,
Section 4). -/
theorem chiralPhaseBlockTwo_eq :
    chiralPhaseTensor.blockOp 2 = Complex.I • (idTensor 1).blockOp 2 := by
  rw [chiralPhaseTensor, MPTensor.blockOp_smul, chiralPhase_sq]

/-- The unshifted gate `u = i` of `W = 𝒰₂` in `Fin 1 × Fin 1` coordinates. -/
def chiralPhaseGateU : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ :=
  Complex.I • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)

/-- The shifted gate `v = 1` of `W = 𝒰₂` in `Fin 1 × Fin 1` coordinates. -/
def chiralPhaseGateV : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1

/-- Explicit two-site standard-form data for `W = chiralPhaseTensor.blockOp 2`
with unitary gates `u = i` and `v = 1`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
noncomputable def chiralPhaseStandardFormData :
    TwoSiteStandardFormData (chiralPhaseTensor.blockOp 2)
      chiralPhaseGateU chiralPhaseGateV where
  phys_nonempty := inferInstance
  bond_pos := by decide
  left_pos := by decide
  right_pos := by decide
  X₁ := fun _ _ ↦ 1
  X₂ := fun _ _ ↦ 1
  u_unitary :=
    ⟨by simp [Matrix.IsIsometry, chiralPhaseGateU, Matrix.conjTranspose_smul, smul_smul],
      by simp [Matrix.IsCoisometry, chiralPhaseGateU, Matrix.conjTranspose_smul, smul_smul]⟩
  v_unitary := Matrix.isUnitaryBetween_one
  v_apply i₁ i₂ s t := by
    fin_cases i₁; fin_cases i₂; fin_cases s; fin_cases t; simp [chiralPhaseGateV]
  W_apply i j a c := by
    rw [chiralPhaseBlockTwo_eq]
    change Complex.I * (idTensor 1).blockOp 2 (i, j) a c = _
    rw [MPTensor.blockOp_two_apply]
    simp [Subsingleton.elim (i 0) 0, Subsingleton.elim (i 1) 0, Subsingleton.elim (j 0) 0,
      Subsingleton.elim (j 1) 0, Subsingleton.elim a 0, Subsingleton.elim c 0,
      idTensor, chiralPhaseGateU]

/-- On a periodic chain of length `N`, `chiralPhaseTensor` generates `(e^{iπ/4})^N · I`. -/
theorem mpo_chiralPhaseTensor (N : ℕ) :
    mpo chiralPhaseTensor N = (chiralPhase ^ N) • 1 := by
  rw [chiralPhaseTensor, mpo_smul, mpo_idTensor]

/-- On a periodic chain of `N` two-site blocks, `W = 𝒰₂` generates `i^N · I`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseBlockTwo (N : ℕ) :
    mpo (chiralPhaseTensor.blockOp 2) N = (Complex.I ^ N) • 1 := by
  rw [chiralPhaseBlockTwo_eq, mpo_smul]; congr 1
  rw [mpo_blockOp, mpo_idTensor]; ext x y; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- At every even length `2 * n`, `W = 𝒰₂` generates `(-1)^n · I`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseBlockTwo_two_mul (n : ℕ) :
    mpo (chiralPhaseTensor.blockOp 2) (2 * n) = ((-1 : ℂ) ^ n) • 1 := by
  rw [mpo_chiralPhaseBlockTwo, pow_mul, Complex.I_sq]

/-- At every even length `2 * n`, `W^(2n)` is self-adjoint
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseBlockTwo_even_eq_conjTranspose (n : ℕ) :
    mpo (chiralPhaseTensor.blockOp 2) (2 * n) =
      (mpo (chiralPhaseTensor.blockOp 2) (2 * n))ᴴ := by
  rw [mpo_chiralPhaseBlockTwo_two_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1; simp

/-- Auxiliary fact `i ≠ -i`. -/
private theorem complex_I_ne_neg_I : Complex.I ≠ -Complex.I := fun h ↦
  mul_ne_zero (by norm_num) Complex.I_ne_zero (show (2 : ℂ) * Complex.I = 0 by linear_combination h)

/-- At every odd length `2 * n + 1`, `W^(2n + 1)` is not self-adjoint
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseBlockTwo_odd_ne_conjTranspose (n : ℕ) :
    mpo (chiralPhaseTensor.blockOp 2) (2 * n + 1) ≠
      (mpo (chiralPhaseTensor.blockOp 2) (2 * n + 1))ᴴ := by
  rw [mpo_chiralPhaseBlockTwo, pow_succ, pow_mul, Complex.I_sq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin (2 * n + 1) → Fin 2 → Fin 1)
        (Fin (2 * n + 1) → Fin 2 → Fin 1) ℂ ↦ M (fun _ _ ↦ 0) (fun _ _ ↦ 0)) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    star_mul', star_pow, star_neg, star_one, Complex.star_def, Complex.conj_I] at h00
  exact complex_I_ne_neg_I
    (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) h00)

/-- In particular, at length one `W^(1) = i ≠ -i = W^(1)†`
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseBlockTwo_one_ne_conjTranspose :
    mpo (chiralPhaseTensor.blockOp 2) 1 ≠ (mpo (chiralPhaseTensor.blockOp 2) 1)ᴴ :=
  mpo_chiralPhaseBlockTwo_odd_ne_conjTranspose 0

/-- At original chain lengths divisible by four, `𝒰^(4n)` is self-adjoint
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseTensor_four_mul_eq_conjTranspose (n : ℕ) :
    mpo chiralPhaseTensor (4 * n) = (mpo chiralPhaseTensor (4 * n))ᴴ := by
  have hpow : chiralPhase ^ (4 * n) = (-1 : ℂ) ^ n := by
    rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, chiralPhase_sq, pow_mul, Complex.I_sq]
  rw [mpo_chiralPhaseTensor, hpow, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1; simp

/-- At original chain length two, `𝒰^(2) = i` is not self-adjoint, separating
the `PropChiral` premise (`𝒰^(4n)` self-adjoint) from the strictly stronger
premise (`𝒰^(2n)` self-adjoint)
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem mpo_chiralPhaseTensor_two_ne_conjTranspose :
    mpo chiralPhaseTensor 2 ≠ (mpo chiralPhaseTensor 2)ᴴ := by
  rw [mpo_chiralPhaseTensor, chiralPhase_sq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ ↦ M (fun _ ↦ 0) (fun _ ↦ 0)) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.star_def, Complex.conj_I] at h00
  exact complex_I_ne_neg_I h00

/-- **Four-spin `PropChiral` relation with sign `σ = -1` for `(u, v) = (i, 1)`**:
`(1 ⊗ v₂₃ ⊗ 1)(u₁₂ ⊗ u₃₄) = - (x₁₂ ⊗ x₃₄†)(1 ⊗ v₂₃† ⊗ 1)` holds with `x = 1`
and `σ = -1`. Source: arXiv:1703.09188, Proposition `PropChiral`, equation
`UUdaggertrick`, lines 1214--1225;
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4. -/
theorem chiralPhase_fourSpin_relation :
    staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV *
        (chiralPhaseGateU ⊗ₖ chiralPhaseGateU) =
      (-1 : ℂ) •
        ((1 : Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ).val ⊗ₖ
          (1 : Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ).valᴴ) *
        (staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV)ᴴ := by
  simp only [chiralPhaseGateU, chiralPhaseGateV, staircaseMiddle_one, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Submonoid.coe_one, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Complex.I_mul_I, Matrix.one_kronecker_one]

/-- No unitary `x` satisfies the four-spin `PropChiral` relation for
`(u, v) = (i, 1)` with sign `σ = +1`: in dimension one `x ⊗ x† = 1` while
`v (u ⊗ u) = -1` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4). -/
theorem chiralPhase_fourSpin_no_pos_sign :
    ¬ ∃ x : Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ,
      staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV *
          (chiralPhaseGateU ⊗ₖ chiralPhaseGateU) =
        (1 : ℂ) • (x.val ⊗ₖ x.valᴴ) *
          (staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV)ᴴ := by
  rintro ⟨x, hx⟩
  simp only [chiralPhaseGateU, chiralPhaseGateV, staircaseMiddle_one, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Complex.I_mul_I, Matrix.one_kronecker_one, one_smul] at hx
  have hunit := congrArg (fun M : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ ↦ M (0, 0) (0, 0))
    (Matrix.mem_unitaryGroup_iff.mp x.property)
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hunit
  have h00 := congrArg
    (fun M : Matrix ((Fin 1 × Fin 1) × (Fin 1 × Fin 1))
        ((Fin 1 × Fin 1) × (Fin 1 × Fin 1)) ℂ ↦ M ((0, 0), (0, 0)) ((0, 0), (0, 0))) hx
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply] at h00
  rw [hunit] at h00; norm_num at h00

/-- **Packaged `PropChiral` even-length parity witness.** The simple canonical
1D scalar MPU `𝒰 = e^{iπ/4}` has two-site block `W = 𝒰₂` in standard form
with gates `u = i` and `v = 1`, satisfies the four-spin `PropChiral` equation
with `σ = -1`, is self-adjoint at every even standard-form length `2 * n`, and
is not self-adjoint at any odd standard-form length `2 * n + 1` (in particular
`N = 1`). Source: arXiv:1703.09188, Proposition `PropChiral`, lines 1209--1252;
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, Section 4. -/
theorem exists_chiralPhase_propChiral_witness :
    IsMPUSimple chiralPhaseTensor ∧
      (∃ h : IsMPUCanonicalFormII chiralPhaseTensor, h.ρ = 1) ∧
      Nonempty (TwoSiteStandardFormData (chiralPhaseTensor.blockOp 2)
        chiralPhaseGateU chiralPhaseGateV) ∧
      (∀ n : ℕ, mpo (chiralPhaseTensor.blockOp 2) (2 * n) =
        (mpo (chiralPhaseTensor.blockOp 2) (2 * n))ᴴ) ∧
      (∀ n : ℕ, mpo (chiralPhaseTensor.blockOp 2) (2 * n + 1) ≠
        (mpo (chiralPhaseTensor.blockOp 2) (2 * n + 1))ᴴ) ∧
      (∃ x : Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ,
        staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV *
            (chiralPhaseGateU ⊗ₖ chiralPhaseGateU) =
          (-1 : ℂ) • (x.val ⊗ₖ x.valᴴ) *
            (staircaseMiddle (A := Fin 1) (E := Fin 1) chiralPhaseGateV)ᴴ) :=
  ⟨isMPUSimple_chiralPhaseTensor, chiralPhaseTensor_exists_canonicalFormII,
    ⟨chiralPhaseStandardFormData⟩, mpo_chiralPhaseBlockTwo_even_eq_conjTranspose,
    mpo_chiralPhaseBlockTwo_odd_ne_conjTranspose, ⟨1, chiralPhase_fourSpin_relation⟩⟩

end MPOTensor
