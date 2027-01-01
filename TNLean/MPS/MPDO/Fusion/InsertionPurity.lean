/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.VerticalInsertion
public import TNLean.MPS.CanonicalForm.SimpleMPU.TransferMultiplicity
import QICLean.Analysis.TraceInequality.TracePurity
import QICLean.Kraus.Transfer

/-!
# Purity of a horizontal insertion and canonical weights

A local unitary which splits off an insertion in every two-site closure
controls the *whole* horizontal Kraus transfer, even on transients.
Its square is the transfer times the squared Hilbert-Schmidt norm of the
insertion. Each retained canonical weight has exactly this squared modulus.
This gives a second route to pure insertion under the weight convention
of arXiv:1606.00608, Section 2.3, line 246.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Theorem 4.14 and Appendix D.
-/

@[expose] public section

open Matrix MPTensor
open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}
  {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {P : Matrix (Fin d) (Fin d) ℂ}

private theorem transfer_entry {α : Type} [Fintype α]
    (T : MPTensor (α × α) (Fin D)) (i j k l : Fin D) :
    Kraus.mapLM T (Matrix.single i j 1) k l =
      (physClose1 T (Matrix.single i k 1) * (physClose1 T (Matrix.single j l 1))ᴴ).trace := by
  rw [Kraus.transferMap_apply, Fintype.sum_prod_type]
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.trace, physClose1,
    mul_ite, ite_and, ite_mul]

/-- The full Kraus transfer satisfies a scaled idempotence identity. -/
theorem transfer_square_of_insertion (hU : Uᴴ * U = 1)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P) :
    Kraus.mapLM M ^ 2 = (P * Pᴴ).trace • Kraus.mapLM M := by
  rw [← transferMap_blockOp]
  apply Matrix.ext_linearMap ℂ
  intro i j
  apply LinearMap.ext_ring
  ext k l
  simp only [LinearMap.comp_apply, singleLinearMap_apply, LinearMap.smul_apply,
    Matrix.smul_apply, smul_eq_mul, transfer_entry]
  let e := (finTwoArrowEquiv (Fin d)).symm
  rw [← trace_submatrix_equiv e, ← Matrix.submatrix_mul_equiv _ _ e e e,
    ← conjTranspose_submatrix]
  have he (X Y : Matrix (Fin D) (Fin D) ℂ) :
      (physClose2 M X * (physClose2 M Y)ᴴ).trace =
        (P * Pᴴ).trace * (physClose1 M X * (physClose1 M Y)ᴴ).trace := by
    have h := congrArg Matrix.trace (congrArg₂ (· * ·) (hi X)
      (congrArg Matrix.conjTranspose (hi Y)))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, trace_kronecker] at h
    simp only [Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc _ _ Uᴴ,
      ← Matrix.mul_assoc _ _ Uᴴ, trace_mul_cycle, hU, Matrix.one_mul, mul_comm] at h
    exact h
  have hr (X : Matrix (Fin D) (Fin D) ℂ) :
      (physClose1 (M.blockOp 2) X).submatrix e e = physClose2 M X :=
    physClose1_blockOp_two_reindex M X
  rw [hr, hr, he]

/-- All retained weights have the same modulus, determined by the insert. -/
theorem norm_weight_sq_of_insertion (data : CanonicalFormData M) (hU : Uᴴ * U = 1)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P) (k : Fin data.r) :
    ((‖data.weights k‖ ^ 2 : ℝ) : ℂ) = (P * Pᴴ).trace := by
  obtain ⟨X, hX⟩ := (data.hasEigenvalue_transferEigenvalue k).exists_hasEigenvector
  have h := LinearMap.congr_fun (transfer_square_of_insertion hU hi) X
  rw [sq, mul_apply_eq_comp, LinearMap.smul_apply, hX.apply_eq_smul, map_smul,
    hX.apply_eq_smul] at h
  have hn : data.transferEigenvalue k ≠ 0 := by
    simp [CanonicalFormData.transferEigenvalue, data.weights_ne_zero k]
  rw [Complex.sq_norm, ← Complex.mul_conj]
  exact smul_left_injective ℂ (smul_ne_zero hn hX.2) h

/-- A normalized horizontal canonical form forces every density insertion
to be pure. No radial equation is used. -/
theorem insert_pure_of_weightNormalized {data : CanonicalFormData M}
    (hw : data.IsWeightNormalized) (hn : M ≠ 0) (hU : Uᴴ * U = 1)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P)
    (hp : P.PosSemidef) (ht : P.trace = 1) : P * P = P := by
  obtain ⟨k, hk⟩ := hw.weight_unit_exists hn
  have h := (norm_weight_sq_of_insertion data hU hi k).symm
  rw [hp.isHermitian.eq, ← sq, hk, one_pow, Complex.ofReal_one] at h
  exact ((hp.trace_re_eq_one_iff_isRankOneOrthogonalProjection h).mp
    (by rw [ht, Complex.one_re])).1.2

end MPOTensor
