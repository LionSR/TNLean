/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.RescalingStableExplicitVerticalBNT
public import TNLean.MPS.Examples.Dimer.RescalingStableNPT
public import TNLean.MPS.MPDO.Vertical.OrthogonalVacuum
import TNLean.MPS.MPDO.Fusion.RFPCharacterization

/-!
# A unit-weight entangled RFP with length-dependent fusion

We place the four-dimensional dimer of
`RescalingStableLengthDependentRFP` next to a vacuum. This supplies a
unit-weight block on each axis without a global rescaling that would break
trace preservation. The vacuum and dimer MPOs multiply to zero in either
order. The dimer self-product still has the two distinct roots 1 and 7/25.

Theorem 4.14(ii) then gives the fixed-point channels, including all virtual
insertions. The negative partial transpose survives compression to the dimer.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608,
  Section 2.3, Definition 4.1, Proposition 4.13 and Theorem 4.14.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace MPOTensor.VacuumDimer

open RescalingStableLengthDependentRFP OrthogonalVacuum

/-- A vacuum and an entangled dimer in orthogonal physical and virtual sectors. -/
def tensor : MPOTensor 5 5 := withVacuum R

theorem isMPDO : IsMPDO tensor := isMPDO_withVacuum R_isMPDO

theorem trace_mpo {N : ℕ} (hN : 0 < N) : (mpo tensor N).trace = 2 := by
  rw [tensor, trace_mpo_withVacuum R hN, trace_mpo_eq_trace_physTraceTransfer_pow,
    IsIdempotentElem.pow_eq (isIdempotentElem_iff.mpr physTraceTransfer_R_idempotent) hN.ne']
  norm_num [Matrix.trace, Fin.sum_univ_four, physTraceTransfer_R_entry, A]

theorem weight_eq : R = (weight : ℂ) • retainedBlock :=
  funext R_eq_weight_smul_retainedBlock

/-- The two horizontal weights are one and the square root of 337/512. -/
def horizontal : tensor.CanonicalFormData :=
  canonical weight_eq (Complex.ofReal_ne_zero.mpr weight_ne) retainedBlock_isNormalTensor

theorem weightNormalized : horizontal.IsWeightNormalized := by
  apply canonical_weightNormalized
  rw [Complex.norm_real, Real.norm_of_nonneg weight_pos.le]
  nlinarith [weight_sq]

/-- Vacuum and dimer diagonal fusion spectra. Mixed products have empty support. -/
def chi : DiagonalChiFamily (Fin 2) where
  dim a b c := if a = b ∧ b = c then if a = 0 then 1 else 2 else 0
  entry _ _ _ i := if i.val = 0 then 1 else (lambda : ℂ)

theorem chi_pos : chi.PosEntries := by
  intro a b c i
  simp only [chi]
  split
  · exact zero_lt_one
  · exact_mod_cast (by norm_num [lambda] : 0 < lambda)

/-- The two-label coefficient table, including the mixed entries. -/
def coeffs := BNTLabelCoefficientFamily.ofChi chi

theorem coeffs_apply (L : ℕ) (a b c : Fin 2) :
    coeffs.coeff L a b c =
      if a = b ∧ b = c then if a = 0 then 1 else 1 + (lambda : ℂ) ^ L else 0 := by
  change (∑ i : Fin (chi.dim a b c), (if i.val = 0 then (1 : ℂ) else (lambda : ℂ)) ^ L) = _
  let t (n : ℕ) := ∑ i : Fin n, (if i.val = 0 then (1 : ℂ) else (lambda : ℂ)) ^ L
  change t (chi.dim a b c) = _
  simp only [chi]
  split
  · split
    · simp [t]
    · simp [t, Fin.sum_univ_two]
  · simp [t]

private theorem self_product {d D : ℕ} (A : MPOTensor d D) {L : ℕ} {z : ℂ}
    (h : mpo A L * mpo A L = z • mpo A L) (e : Fin d ↪ Fin 5) :
    mpo (extendPhysical e A) L * mpo (extendPhysical e A) L =
      z • mpo (extendPhysical e A) L := by
  rw [mpo_extendPhysical]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (coordinateInclusion _)ᴴ,
    coordinateInclusion_isometry, Matrix.mul_one]
  rw [Matrix.mul_assoc _ (mpo A L) (mpo A L), h, Matrix.mul_smul, Matrix.smul_mul]

private theorem mixed_product {d f D F : ℕ} (A : MPOTensor d D) (B : MPOTensor f F)
    {L : ℕ} (hL : 0 < L) (e : Fin d ↪ Fin 5) (u : Fin f ↪ Fin 5)
    (hd : ∀ i j, e i ≠ u j) :
    mpo (extendPhysical e A) L * mpo (extendPhysical u B) L = 0 := by
  have ho : (coordinateInclusion (configurationEmbedding e L))ᴴ *
      coordinateInclusion (configurationEmbedding u L) = 0 := by
    rw [conjTranspose_coordinateInclusion_mul]
    ext i j
    have h : configurationEmbedding e L i ≠ configurationEmbedding u L j :=
      fun he ↦ hd _ _ (congrFun he ⟨0, hL⟩)
    simp [coordinateInclusion, h]
  rw [mpo_extendPhysical, mpo_extendPhysical]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (coordinateInclusion _)ᴴ, ho,
    Matrix.mul_zero, Matrix.zero_mul]

theorem sameLengthProduct :
    (verticalBNTOperatorFamily (block verticalComponent)).HasSameLengthProductForm coeffs := by
  intro L hL a b
  simp only [verticalBNTOperatorFamily_operator, Fin.sum_univ_two, coeffs_apply]
  fin_cases a <;> fin_cases b <;>
    simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one, and_self, ↓reduceIte,
      one_smul, zero_ne_one, one_ne_zero, and_false, and_true, zero_smul, add_zero, zero_add]
  · exact self_product OrthogonalVacuum.unit (z := 1) (by rw [mpo_unit]; simp) (head 4) |>.trans
      (one_smul _ _)
  · exact mixed_product OrthogonalVacuum.unit verticalComponent hL (head 4) (Fin.succEmb 4)
      fun _ j ↦ j.succ_ne_zero.symm
  · exact mixed_product verticalComponent OrthogonalVacuum.unit hL (Fin.succEmb 4) (head 4)
      fun i _ ↦ i.succ_ne_zero
  · have h := R_oneLabelAlgebraClause.sameLengthProduct L hL 0 0
    simp only [verticalBNTOperatorFamily_operator, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, oneLabelCoeffs_coeff] at h
    exact self_product verticalComponent h (Fin.succEmb 4)

theorem idempotent :
    (verticalBNTTraceScalarFamily (fun i (_ : Fin 1) ↦ weights (25 / 32 : ℂ) i))
      |>.HasIdempotentCoefficientForm coeffs := by
  intro c
  have h1 : weights (25 / 32 : ℂ) 1 = 25 / 32 := rfl
  have h0 : weights (25 / 32 : ℂ) 0 = 1 := rfl
  fin_cases c <;> norm_num [coeffs_apply, h0, h1, Fin.sum_univ_two, lambda]

/-- The actual tensor-attached algebra clause of Theorem 4.14(ii), with vertical weights
one and 25/32. -/
def presentation : BNTAlgebraTensorClause tensor where
  __ := vertical verticalTensor_R_eq_smul_verticalComponent (by norm_num)
    verticalComponent_isNormalTensor (by decide)
  coeffs := coeffs
  algebraClause :=
    { positiveChi := PositiveBNTLabelChiTracePowerForm.ofChi chi chi_pos
      sameLengthProduct := sameLengthProduct
      idempotent := idempotent }

/-- The channels in Definition 4.1 work on every virtual insertion. -/
theorem isRFPViaTS : IsRFPViaTS tensor :=
  HasBNTAlgebraTensorClause.isRFPViaTS ⟨presentation⟩ horizontal.isCanonicalForm isMPDO

/-- The normalized proper pair has negative partial transpose at every size. -/
theorem not_isPPT {N : ℕ} (hN : 2 < N) :
    ¬ (pairBondMatrix (tensor.reducedBlockState N 2 hN.le)).IsPPT :=
  not_isPPT_reducedBlockState_of_dimer_submatrix isRFPViaTS Fin.succ one_ne_zero
    (fun i j k l ↦ (physClose2_withVacuum R i j k l).trans (one_mul _).symm) hN

end MPOTensor.VacuumDimer

end
