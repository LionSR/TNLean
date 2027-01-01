/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.SquareLattice.RadialPurity
public import TNLean.MPS.MPDO.Fusion.CopyFusion
public import TNLean.MPS.MPDO.Fusion.FlatInsertion
public import TNLean.MPS.MPDO.Fusion.InsertionPurity
import TNLean.MPS.MPDO.RFP.ConsecutiveRings
import TNLean.MPS.MPDO.RFP.RFPViaTSGlobal

/-!
# Fusion rigidity of PEPS Gram boundaries

Consider the one-row boundary of arXiv:1606.00608, Section 4.2. Assume
the horizontal PEPS equation with a normalized insert, together with
either exact radial invariance at widths one and two or the horizontal
canonical weight convention of Section 2.3. Every canonical MPDO
realization of the same states has copy fusion after one fixed sector
rescaling. Two consecutive normalized rings starting at width at least
two suffice for the comparison. No canonical form is required of the
native doubled PEPS tensor.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Section 4.2.
-/

@[expose] public section

open Matrix MPTensor MPOTensor
open scoped Matrix Kronecker ComplexOrder

namespace TNLean.PEPS.IsPEPSBoundaryRFP

variable {d Dh Dv : ℕ}
  {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
  {U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ}
  {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin Dv) (Fin Dv) ℂ}
  {D : ℕ} {M : MPOTensor Dv D} {m : ℕ}

/-- Agreement of consecutive normalized rings transfers the local
unitary insertion equation to the canonical MPDO. -/
theorem insertion_of_consecutive (h : IsPEPSBoundaryRFP A U V B)
    (hC : M.IsCanonicalForm) (hr : IsRFPViaTS M) (ht : (mpo M 1).trace ≠ 0)
    (hm : 0 < m)
    (h₁ : normalizedMPO M (m + 1) = normalizedMPO (localBoundaryMPOTensor A) (m + 1))
    (h₂ : normalizedMPO M (m + 2) = normalizedMPO (localBoundaryMPOTensor A) (m + 2)) :
    ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ (B * Bᴴ) := by
  have ha := localBoundaryMPOTensor_isRFPViaTS h
  have he := ha.normalizedMPO_eq_of_consecutive hr hC hm ht h₁ h₂
  refine insertion_of_proportional (z := (mpo M 1).trace /
    (mpo (localBoundaryMPOTensor A) 1).trace) hC (fun n hn ↦ ?_)
    (conj_physClose2_localBoundaryMPOTensor_eq_kronecker h.toIsPEPSHorizontalBlocking)
  have hh := he n hn
  rw [normalizedMPO, normalizedMPO, hr.trace_mpo_eq hn, ha.trace_mpo_eq hn] at hh
  rw [div_eq_mul_inv, mul_smul, ← hh, smul_inv_smul₀ ht]

/-- Either exact radial transfer at the first two widths or unit maximal
horizontal weight forces equality at all positive vertical heights. -/
theorem vertical_equality_of_consecutive (h : IsPEPSBoundaryRFP A U V B)
    (hC : M.IsCanonicalForm) (hr : IsRFPViaTS M) (ht : (mpo M 1).trace ≠ 0)
    (hm : 0 < m)
    (h₁ : normalizedMPO M (m + 1) = normalizedMPO (localBoundaryMPOTensor A) (m + 1))
    (h₂ : normalizedMPO M (m + 2) = normalizedMPO (localBoundaryMPOTensor A) (m + 2))
    (he : (A ≠ 0 ∧ IsRowTransferFixedPoint A 1 (mpo (localBoundaryMPOTensor A) 1) ∧
          IsRowTransferFixedPoint A 2 (mpo (localBoundaryMPOTensor A) 2)) ∨
        ∃ data : CanonicalFormData M, data.IsWeightNormalized) :
    SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M) := by
  have hi := h.insertion_of_consecutive hC hr ht hm h₁ h₂
  refine sameMPV₂Pos_verticalTensor_of_insertion h.unitary hi ?_ h.trace_insert
  rcases he with ⟨ha, hf, hg⟩ | ⟨data, hw⟩
  · exact h.insert_pure_of_fixed ha hf hg
  · refine insert_pure_of_weightNormalized hw ?_ h.unitary hi
      (Matrix.posSemidef_self_mul_conjTranspose B) h.trace_insert
    intro hz
    apply ht
    have hzero : mpo M 1 = 0 := by
      ext σ τ
      simp [mpoMatrixEntry, List.ofFn_succ, hz]
    rw [hzero, Matrix.trace_zero]

/-- Rigidity for every canonical algebra presentation of an exactly fixed
row boundary. The only representatives needed are the sector-trace ones. -/
theorem weighted_copy_of_fixed (h : IsPEPSBoundaryRFP A U V B) (ha : A ≠ 0)
    (hf : IsRowTransferFixedPoint A 1 (mpo (localBoundaryMPOTensor A) 1))
    (hg : IsRowTransferFixedPoint A 2 (mpo (localBoundaryMPOTensor A) 2))
    (K : BNTAlgebraTensorClause M) (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0) (hm : 0 < m)
    (h₁ : normalizedMPO M (m + 1) = normalizedMPO (localBoundaryMPOTensor A) (m + 1))
    (h₂ : normalizedMPO M (m + 2) = normalizedMPO (localBoundaryMPOTensor A) (m + 2))
    {L : ℕ} (hL : 0 < L) (a b c : Fin K.labelCount) :
    (K.coeffs.rescale K.sectorTrace).coeff L a b c = if a = c ∧ b = c then 1 else 0 := by
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨K⟩ hC hM
  have hs := h.vertical_equality_of_consecutive hC hr ht hm h₁ h₂ (.inl ⟨ha, hf, hg⟩)
  exact (K.copy_of_vertical_equality hC hM hs).2 L hL a b c

/-- A projective fixed point still has an integer rescaling whenever the
horizontal insert is normal or invertible. No simplicity assumption is needed. -/
theorem integer_rescale_of_projective (h : IsPEPSBoundaryRFP A U V B) (ha : A ≠ 0)
    {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hf : rowTransferOperator A 1 (mpo (localBoundaryMPOTensor A) 1) =
      r • mpo (localBoundaryMPOTensor A) 1)
    (hg : rowTransferOperator A 2 (mpo (localBoundaryMPOTensor A) 2) =
      s • mpo (localBoundaryMPOTensor A) 2)
    (hb : B * Bᴴ = Bᴴ * B ∨ IsUnit B)
    (K : BNTAlgebraTensorClause M) (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0) (hm : 0 < m)
    (h₁ : normalizedMPO M (m + 1) = normalizedMPO (localBoundaryMPOTensor A) (m + 1))
    (h₂ : normalizedMPO M (m + 2) = normalizedMPO (localBoundaryMPOTensor A) (m + 2)) :
    ∃ w : Fin K.labelCount → ℂ, (∀ a, w a ≠ 0) ∧
      ∀ a b c, ∃ k : ℕ, ∀ L, 0 < L → (K.coeffs.rescale w).coeff L a b c = k := by
  have hi := h.insertion_of_consecutive hC (HasBNTAlgebraTensorClause.isRFPViaTS
    ⟨K⟩ hC hM) ht hm h₁ h₂
  have hp := div_ne_zero hs hr
  apply K.integer_rescale_of_flat_insertion hC hM h.unitary hp
    (P := (s / r)⁻¹ • (B * Bᴴ))
  · rw [smul_mul_smul_comm, h.insert_square_of_normal_or_unit ha hr hf hg hb,
      smul_smul, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  · intro X
    rw [smul_inv_smul₀ hp, hi]

end TNLean.PEPS.IsPEPSBoundaryRFP
