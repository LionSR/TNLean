/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.PeriodicTransfer
public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
public import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.CanonicalForm.VerticalForm.FirstSiteSlice

/-!
# Vertical trace powers of a horizontal insertion

The local PEPS blocking equation in arXiv:1606.00608, Section 4.2,
induces a similarity on each vertical letter. Contraction on a ring
of height `L` therefore contributes precisely the power sum of the insert.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Theorem 4.14 and Appendix D.
-/

@[expose] public section

open Matrix MPTensor
open scoped Matrix Kronecker

namespace MPOTensor

variable {d D E : ℕ} {M : MPOTensor d D} {N : MPOTensor d E}
  {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {P : Matrix (Fin d) (Fin d) ℂ}

/-- A local unitary insertion relation descends to a canonical tensor
with proportional positive-length operators. -/
theorem insertion_of_proportional {z : ℂ} (hN : N.IsCanonicalForm)
    (h : ∀ n, 0 < n → mpo N n = z • mpo M n)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P) (X) :
    U * physClose2 N X * Uᴴ = physClose1 N X ⊗ₖ P := by
  let F : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    { toFun := fun Y ↦ Y ⊗ₖ P
      map_add' := fun _ _ ↦ Matrix.add_kronecker _ _ _
      map_smul' := fun _ _ ↦ Matrix.smul_kronecker _ _ _ }
  exact (physClose_congr_of_proportional hN h (F := F) (G := compressLM U Uᴴ)
    (fun Y ↦ (hi Y).symm) X).symm

/-- Blocking two sites multiplies the vertical periodic vector at height `L`
by `Tr P^L`. At height zero the factor is the dimension. -/
theorem mpv_verticalTensor_blockOp_two_of_insertion (hU : Uᴴ * U = 1)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P)
    {L : ℕ} (σ : Fin L → Fin D × Fin D) :
    mpv (verticalTensor (M.blockOp 2)) σ = (P ^ L).trace * mpv (verticalTensor M) σ := by
  let e := (finTwoArrowEquiv (Fin d)).symm
  have h (v : Fin D × Fin D) :
      U * (verticalTensor (M.blockOp 2) v).submatrix e e * Uᴴ = verticalTensor M v ⊗ₖ P := by
    have hs {α : Type} [Fintype α] [DecidableEq α] (T : MPTensor (α × α) (Fin D)) :
        physClose1 T (Matrix.single v.2 v.1 1) = verticalTensor T v := by
      ext i j
      simp [physClose1, trace_mul_single]
    have H := hi (Matrix.single v.2 v.1 1)
    rw [← physClose1_blockOp_two_reindex, hs, hs] at H
    exact H
  have hw (w : List (Fin D × Fin D)) :
      U * (Kraus.evalWord (verticalTensor (M.blockOp 2)) w).submatrix e e * Uᴴ =
        Kraus.evalWord (verticalTensor M) w ⊗ₖ (P ^ w.length) := by
    induction w with
    | nil =>
      simp only [Kraus.evalWord_nil, submatrix_one_equiv, Matrix.mul_one,
        mul_eq_one_comm.mp hU, List.length_nil, pow_zero, Matrix.one_kronecker_one]
    | cons v w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, List.length_cons, pow_succ',
        ← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.mul_kronecker_mul, ← h, ← ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have ht := congrArg Matrix.trace (hw (List.ofFn σ))
  rw [trace_mul_cycle, hU, Matrix.one_mul, trace_submatrix_equiv, trace_kronecker,
    List.length_ofFn, mul_comm] at ht
  exact ht

/-- Only positive heights are preserved when the insertion is a pure state. -/
theorem sameMPV₂Pos_verticalTensor_of_insertion (hU : Uᴴ * U = 1)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ P)
    (hp : P * P = P) (ht : P.trace = 1) :
    SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M) := by
  intro L hL σ
  rw [mpv_verticalTensor_blockOp_two_of_insertion hU hi, IsIdempotentElem.pow_eq hp hL.ne',
    ht, one_mul]

end MPOTensor
