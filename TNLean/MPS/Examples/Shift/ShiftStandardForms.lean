/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Shift.ShiftNormalizedSourceFactors
public import TNLean.MPS.Examples.Shift.ShiftTilde
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import TNLean.MPS.Examples.Shift.ShiftSwapMatrices
public import TNLean.MPS.Operator.Unitary.StandardForm
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Explicit two-site decompositions of the shift families

The supplied gates and half factors realize CPSV17, equations `eq:SF_u1_u3`,
`eq:uv2_U2`, and `eq:uv2_U3` (lines 2009–2034). The first two swap-transformed
families realize the gates in `SFu1u3` (lines 2090–2099).

The two blocked families use trace-normalized supplied source factors. The
unblocked third family uses reciprocal square-root scalings of its delta half
factors. Both normalization identities are proved below for these witnesses.

The Definition `SF` source-cut identifications for `U₁`, `U₂`, `U₃`,
`TildeU₁`, and `TildeU₂`, together with the `d > 1` one-site translation
obstruction for unblocked `U₃`, `TildeU₁`, and `TildeU₂` and two-block gate
matching, are proved in
`TNLean.MPS.Examples.Shift.ShiftSourceCutIdentification` (resolving
`docs/paper-gaps/mpu_shift_supplied_standard_forms.tex`).
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

/-- Identification of a pair of `d`-dimensional spins with the `d * d`-dimensional
one-site physical alphabet of the shift tensor products. -/
def shiftPairPhysicalEquiv (d : ℕ) : (Fin 2 → Fin d) ≃ Fin (d * d) :=
  (finTwoArrowEquiv (Fin d)).trans finProdFinEquiv

/-- The identity family has identity gates (CPSV17, `eq:SF_u1_u3`). -/
noncomputable def shiftExampleU₁StandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleU₁ d))
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) 1 := by
  classical
  refine {
    phys_nonempty := inferInstance
    bond_pos := by decide
    left_pos := NeZero.pos d
    right_pos := NeZero.pos d
    X₁ := fun i r => if i.1 = r then 1 else 0
    X₂ := fun i l => if i.2 = l then 1 else 0
    u_unitary := ⟨by simp [Matrix.IsIsometry], by simp [Matrix.IsCoisometry]⟩
    v_unitary := ⟨by simp [Matrix.IsIsometry], by simp [Matrix.IsCoisometry]⟩
    v_apply := ?_
    W_apply := ?_
  }
  · intro i₁ i₂ s t
    by_cases h₁ : i₁ = s <;> by_cases h₂ : i₂ = t <;> simp [Matrix.one_apply, h₁, h₂]
  · intro i j α γ
    have hαγ : α = γ := Subsingleton.elim _ _
    simp [reindexPhysical, shiftPairPhysicalEquiv, finTwoArrowEquiv, shiftExampleU₁,
      identityMPUTensor, tensorProduct, idTensor, Matrix.reindex_apply, Matrix.one_apply,
      Prod.mk.injEq, ite_and, apply_ite]
    split_ifs <;> simp_all

/-- The identity family has isometric half factors, with its scalar bond weight one.
Source: CPSV17, `Y1Y1X1X1` and `eq:SF_u1_u3`. -/
theorem shiftExampleU₁StandardForm_normalized (d : ℕ) [NeZero d] :
    (shiftExampleU₁StandardForm d).X₁.IsIsometry ∧
      (shiftExampleU₁StandardForm d).X₂.IsIsometry := by
  simp only [Matrix.IsIsometry]
  constructor <;> ext r t <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] <;>
    simp [shiftExampleU₁StandardForm, Matrix.one_apply, eq_comm] <;> split_ifs <;> simp

/-- The counterpropagating family has swap gates (CPSV17, `eq:SF_u1_u3`). -/
noncomputable def shiftExampleU₃StandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleU₃ d))
      (Matrix.swapMatrix d) (Matrix.swapMatrix d) := by
  classical
  let c : ℂ := Real.sqrt d
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  refine {
    phys_nonempty := inferInstance
    bond_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
    left_pos := NeZero.pos d
    right_pos := NeZero.pos d
    X₁ := fun i r => if i.2.divNat = r ∧ i.2.modNat = i.1 then c else 0
    X₂ := fun i l => if i.1.divNat = i.2 ∧ i.1.modNat = l then c⁻¹ else 0
    u_unitary := Matrix.swapMatrix_isUnitaryBetween d
    v_unitary := Matrix.swapMatrix_isUnitaryBetween d
    v_apply := ?_
    W_apply := ?_
  }
  · intro i₁ i₂ s t
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [Matrix.swapMatrix, Fintype.sum_prod_type, ite_and, eq_comm]
    split_ifs <;> simp_all
  · intro i j α γ
    simp [reindexPhysical, shiftPairPhysicalEquiv, finTwoArrowEquiv, shiftExampleU₃,
      tensorProduct, rightShiftTensor, leftShiftTensor, physicalAdjointTensor,
      Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.single, Matrix.swapMatrix,
      ite_and, eq_comm]
    split_ifs <;> simp_all


/-- The unblocked third family has normalized half factors with trace-one bond weight.
Source: CPSV17, `Y1Y1X1X1` and `eq:SF_u1_u3`. -/
theorem shiftExampleU₃StandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleU₃StandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin d) (shiftPaperWeightSquared d) * T.X₁ = 1 ∧
      T.X₂.IsIsometry := by
  have hw : sourceWeight (α := Fin d) (shiftPaperWeightSquared d) =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • (1 : Matrix (Fin d × Fin (d * d)) _ ℂ) := by
    simp [sourceWeight, shiftPaperWeightSquared, shiftPaperWeight, Matrix.kronecker_smul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    simpa [sq] using Complex.ofReal_sqrt_sq d (by positivity)
  constructor
  · rw [hw, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext r t
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv]
    simp [shiftExampleU₃StandardForm, Fintype.sum_prod_type, Matrix.one_apply,
      ite_and, mul_ite, eq_comm]
    split_ifs <;> simp_all [mul_assoc]
  · change (shiftExampleU₃StandardForm d).X₂ᴴ * (shiftExampleU₃StandardForm d).X₂ = 1
    ext r t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [shiftExampleU₃StandardForm, Fintype.sum_prod_type, Matrix.one_apply,
      ite_and, mul_ite, eq_comm]
    split_ifs <;> simp_all [Complex.ofReal_sqrt_inv_mul_self, Nat.cast_nonneg]

/-- The blocked standard form of the shift product obtained from its source factors and two unitary
gates. -/
noncomputable def blockedStandardFormOfSourceFactors {d D : ℕ} [NeZero d] (hD : 0 < D)
    {U : MPOTensor (d * d) D} {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (eL : Fin d × Fin d ≃ Fin ℓ[U]) (eR : Fin d × Fin d ≃ Fin r[U])
    (uM vM : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (huM : uM.IsUnitaryBetween) (hvM : vM.IsUnitaryBetween)
    (hu : ∀ a b c e i j k l, SourceFactors.sourceU U S (eL (a, b), eR (c, e))
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) = uM ((a, b), (c, e)) ((i, j), (k, l)))
    (hv : ∀ i j k l a b c e, SourceFactors.sourceV U S
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) (eR (a, b), eL (c, e)) =
        vM ((i, j), (k, l)) ((a, b), (c, e))) :
    TwoSiteStandardFormData (U.blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) uM)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) vM) := by
  classical
  let fL := finProdFinEquiv.symm.trans eL
  let fR := finProdFinEquiv.symm.trans eR
  have hdecode (x : Fin (d * d)) : finProdFinEquiv (x.divNat, x.modNat) = x :=
    finProdFinEquiv.apply_symm_apply x
  have hu' (l r i j : Fin (d * d)) :
      SourceFactors.sourceU U S (fL l, fR r) (i, j) =
        Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) uM
          (l, r) (i, j) := by
    simpa [fL, fR, shiftTwoSitePhysicalEquiv, Matrix.reindex_apply, hdecode] using
      hu l.divNat l.modNat r.divNat r.modNat i.divNat i.modNat j.divNat j.modNat
  have hv' (i j r l : Fin (d * d)) :
      Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) vM
          (i, j) (r, l) =
        SourceFactors.sourceV U S (i, j) (fR r, fL l) := by
    simpa [fL, fR, shiftTwoSitePhysicalEquiv, Matrix.reindex_apply, hdecode] using
      (hv i.divNat i.modNat j.divNat j.modNat r.divNat r.modNat l.divNat l.modNat).symm
  refine {
    phys_nonempty := inferInstance, bond_pos := hD,
    left_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d),
    right_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d),
    X₁ := fun i r ↦ S.X₁ i (fR r), X₂ := fun i l ↦ S.X₂ i (fL l),
    u_unitary := huM.reindex _ _ _, v_unitary := hvM.reindex _ _ _,
    v_apply := hv', W_apply := ?_ }
  intro i j α γ
  rw [SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U S, ← Equiv.sum_comp fL]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Equiv.sum_comp fR]
  simp only [hu']

/-- The standard form pulled back from source factors keeps their normalization identities. -/
theorem blockedStandardFormOfSourceFactors_normalized {d D : ℕ} [NeZero d] (hD : 0 < D)
    {U : MPOTensor (d * d) D} {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (eL : Fin d × Fin d ≃ Fin ℓ[U]) (eR : Fin d × Fin d ≃ Fin r[U])
    (uM vM : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (huM : uM.IsUnitaryBetween) (hvM : vM.IsUnitaryBetween) (hu hv) :
    let T := blockedStandardFormOfSourceFactors hD S eL eR uM vM huM hvM hu hv
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) ρ * T.X₁ = 1 ∧ T.X₂.IsIsometry := by
  let fR := finProdFinEquiv.symm.trans eR
  let fL := finProdFinEquiv.symm.trans eL
  constructor
  · ext r t
    change (S.X₁ᴴ * sourceWeight (α := Fin (d * d)) ρ * S.X₁) (fR r) (fR t) =
      (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) r t
    rw [S.X₁_weighted_isometry]; simp [Matrix.one_apply]
  · exact S.X₂_isometry.reindex S.X₂ (Equiv.refl _) fL.symm

/-- The first counterpropagating family after two-site blocking, with the
four-spin gates of CPSV17, equation `eq:uv2_U2`, lines 2021–2026. -/
noncomputable def shiftExampleU₂BlockedStandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData ((shiftExampleU₂ d).blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identitySwapIdentityMatrix d))
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (swapTensorSwapMatrix d * identitySwapIdentityMatrix d)) :=
  blockedStandardFormOfSourceFactors (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleU₂PaperSourceFactors d) (shiftExampleU₂LeftRankEquiv d)
    (shiftExampleU₂RightRankEquiv d) _ _
    (identitySwapIdentityMatrix_isUnitaryBetween d)
    (swapTensorSwapMatrix_mul_identitySwapIdentityMatrix_isUnitaryBetween d)
    (shiftExampleU₂Paper_sourceU_fourSpin_apply d)
    (shiftExampleU₂Paper_sourceV_fourSpin_apply d)

/-- The reversed family after two-site blocking, with the four-spin gates
of CPSV17, equation `eq:uv2_U3`, lines 2030–2034. -/
noncomputable def shiftExampleU₃BlockedStandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData ((shiftExampleU₃ d).blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identitySwapIdentityMatrix d * swapTensorSwapMatrix d))
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identitySwapIdentityMatrix d)) :=
  blockedStandardFormOfSourceFactors (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleU₃PaperSourceFactors d) (shiftExampleU₃LeftRankEquiv d)
    (shiftExampleU₃RightRankEquiv d) _ _
    (identitySwapIdentityMatrix_mul_swapTensorSwapMatrix_isUnitaryBetween d)
    (identitySwapIdentityMatrix_isUnitaryBetween d)
    (shiftExampleU₃Paper_sourceU_fourSpin_apply d)
    (shiftExampleU₃Paper_sourceV_fourSpin_apply d)

/-- The blocked standard form retains the trace-normalized source-factor identities.
Source: CPSV17, `Y1Y1X1X1` and `eq:uv2_U2`. -/
theorem shiftExampleU₂BlockedStandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleU₂BlockedStandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) (shiftPaperWeightSquared d) * T.X₁ = 1 ∧
      T.X₂.IsIsometry :=
  blockedStandardFormOfSourceFactors_normalized (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleU₂PaperSourceFactors d) (shiftExampleU₂LeftRankEquiv d)
    (shiftExampleU₂RightRankEquiv d) _ _ _ _ _ _

/-- The blocked standard form retains the trace-normalized source-factor identities.
Source: CPSV17, `Y1Y1X1X1` and `eq:uv2_U3`. -/
theorem shiftExampleU₃BlockedStandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleU₃BlockedStandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) (shiftPaperWeightSquared d) * T.X₁ = 1 ∧
      T.X₂.IsIsometry :=
  blockedStandardFormOfSourceFactors_normalized (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleU₃PaperSourceFactors d) (shiftExampleU₃LeftRankEquiv d)
    (shiftExampleU₃RightRankEquiv d) _ _ _ _ _ _

theorem ketLeftMul_shiftPhysicalSwap_apply {d D : ℕ}
    (U : MPOTensor (d * d) D) (i j : Fin (d * d)) (α β : Fin D) :
    ketLeftMul U (shiftPhysicalSwap d) (i, j) α β =
      U (finProdFinEquiv (i.modNat, i.divNat), j) α β := by
  simp [ketLeftMul, shiftPhysicalSwap, Equiv.Perm.permMatrix, PEquiv.toMatrix,
    bondPairSwapEquiv, bondPairSwap, Matrix.sum_apply, Matrix.ite_apply]

/-- The swap-transformed identity family has a swap gate followed by an
identity gate (CPSV17, `SFu1u3`, lines 2090–2099). -/
noncomputable def shiftExampleTildeU₁StandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d))
      (Matrix.swapMatrix d) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  classical
  let S := shiftExampleU₁StandardForm d
  refine {
    phys_nonempty := S.phys_nonempty
    bond_pos := S.bond_pos
    left_pos := S.left_pos
    right_pos := S.right_pos
    X₁ := S.X₁
    X₂ := S.X₂
    u_unitary := Matrix.swapMatrix_isUnitaryBetween d
    v_unitary := S.v_unitary
    v_apply := S.v_apply
    W_apply := ?_
  }
  intro i j α γ
  have hαγ : α = γ := Subsingleton.elim _ _
  simp only [reindexPhysical, shiftPairPhysicalEquiv, Equiv.trans_apply, finTwoArrowEquiv_apply]
  rw [shiftExampleTildeU₁, ketLeftMul_shiftPhysicalSwap_apply]
  simp [S, shiftExampleU₁StandardForm, shiftExampleU₁, identityMPUTensor,
    tensorProduct, idTensor, Matrix.reindex_apply,
    Matrix.swapMatrix, ite_and, apply_ite]
  split_ifs <;> simp_all

/-- The swap-transformed second family has an identity gate followed by a
swap gate (CPSV17, `SFu1u3`, lines 2090–2099). -/
noncomputable def shiftExampleTildeU₂StandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d))
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Matrix.swapMatrix d) := by
  classical
  let c : ℂ := Real.sqrt d
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  refine {
    phys_nonempty := inferInstance
    bond_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
    left_pos := NeZero.pos d
    right_pos := NeZero.pos d
    X₁ := fun i r => if i.2.divNat = i.1 ∧ i.2.modNat = r then c else 0
    X₂ := fun i l => if i.1.divNat = l ∧ i.1.modNat = i.2 then c⁻¹ else 0
    u_unitary := ⟨by simp [Matrix.IsIsometry], by simp [Matrix.IsCoisometry]⟩
    v_unitary := Matrix.swapMatrix_isUnitaryBetween d
    v_apply := ?_
    W_apply := ?_
  }
  · intro i₁ i₂ r l
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [Matrix.swapMatrix, Fintype.sum_prod_type, ite_and, eq_comm]
    split_ifs <;> simp_all
  · intro i j α γ
    simp only [reindexPhysical, shiftPairPhysicalEquiv, Equiv.trans_apply, finTwoArrowEquiv_apply]
    rw [shiftExampleTildeU₂, ketLeftMul_shiftPhysicalSwap_apply]
    simp [shiftExampleU₂, tensorProduct, rightShiftTensor, leftShiftTensor,
      physicalAdjointTensor, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      Matrix.single, Matrix.one_apply, Prod.mk.injEq, ite_and, eq_comm]
    split_ifs <;> simp_all

/-- The swap-transformed identity family retains the normalized half factors.
Source: CPSV17, `SFu1u3`, lines 2090–2099. -/
theorem shiftExampleTildeU₁StandardForm_normalized (d : ℕ) [NeZero d] :
    (shiftExampleTildeU₁StandardForm d).X₁.IsIsometry ∧
      (shiftExampleTildeU₁StandardForm d).X₂.IsIsometry :=
  shiftExampleU₁StandardForm_normalized d

/-- The swap-transformed second family has normalized half factors with trace-one bond weight.
Source: CPSV17, `Y1Y1X1X1` and `SFu1u3`, lines 2090–2099. -/
theorem shiftExampleTildeU₂StandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleTildeU₂StandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin d) (shiftPaperWeightSquared d) * T.X₁ = 1 ∧
      T.X₂.IsIsometry := by
  have hw : sourceWeight (α := Fin d) (shiftPaperWeightSquared d) =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • (1 : Matrix (Fin d × Fin (d * d)) _ ℂ) := by
    simp [sourceWeight, shiftPaperWeightSquared, shiftPaperWeight, Matrix.kronecker_smul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    simpa [sq] using Complex.ofReal_sqrt_sq d (by positivity)
  constructor
  · rw [hw, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext r t
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv]
    simp [shiftExampleTildeU₂StandardForm, Fintype.sum_prod_type, Matrix.one_apply,
      ite_and, mul_ite, eq_comm]
    split_ifs <;> simp_all [mul_assoc]
  · change (shiftExampleTildeU₂StandardForm d).X₂ᴴ * (shiftExampleTildeU₂StandardForm d).X₂ = 1
    ext r t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [shiftExampleTildeU₂StandardForm, Fintype.sum_prod_type, Matrix.one_apply,
      ite_and, mul_ite, eq_comm]
    split_ifs <;> simp_all [Complex.ofReal_sqrt_inv_mul_self, Nat.cast_nonneg]

end MPOTensor
