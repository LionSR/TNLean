/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.Purification.LocalPurificationRFP

/-!
# A locally purified product state with nonidempotent transfer

A transient nilpotent virtual block disappears from every periodic trace.
It can nevertheless change the transfer map of a local purification. This
separates the product density formula from physical-trace idempotence in
arXiv:1606.00608, Theorem 4.4.
-/

open Matrix MPTensor MPSTensor
open scoped Matrix Kronecker

namespace MPOTensor

private def transientBond : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 1; 0, 0, 0]

private theorem transientBond_sq :
    transientBond ^ 2 = Matrix.single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, transientBond, Matrix.mul_apply, Fin.sum_univ_three]

private theorem transientBond_mul_single :
    transientBond * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transientBond, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_transientBond_pow (N : ℕ) (hN : 0 < N) :
    (transientBond ^ N).trace = 1 := by
  have hp (n : ℕ) : transientBond ^ (n + 2) = Matrix.single 0 0 1 := by
    induction n with
    | zero => exact transientBond_sq
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ', ih, transientBond_mul_single]
  obtain _ | _ | n := N
  · omega
  · simp [transientBond, Matrix.trace, Fin.sum_univ_three]
  · rw [show n + 1 + 1 = n + 2 by omega, hp, Matrix.trace_single_eq_same]

private def transientPurifier : Fin 2 → Fin 1 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun i _ ↦ if i = 0 then transientBond else 0

private theorem transientPurifier_apply (i : Fin 2) (k : Fin 1) :
    purificationTensor transientPurifier (finProdFinEquiv (i, k)) =
      if i = 0 then transientBond else 0 := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  fin_cases i <;> rfl

private theorem mpv_transientPurifier {N : ℕ} (hN : 0 < N)
    (σ : Fin N → Fin 2) (κ : Fin N → Fin 1) :
    mpv (purificationTensor transientPurifier)
      (fun n ↦ finProdFinEquiv (σ n, κ n)) = if σ = 0 then 1 else 0 := by
  rw [mpv_eq, coeff_eq, evalWord_ofFn_eq_prod]
  simp only [transientPurifier_apply]
  by_cases h : σ = 0
  · subst σ
    simp only [Pi.zero_apply, ite_true]
    rw [List.ofFn_const, List.prod_replicate]
    exact trace_transientBond_pow N hN
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ 0 := by
      by_contra! hσ
      exact h (funext hσ)
    rw [ite_eq_right h, List.prod_eq_zero]
    · exact Matrix.trace_zero _ _
    · exact List.mem_ofFn.mpr ⟨i, ite_eq_right hi⟩

private theorem not_isTransferIdempotent_transientPurifier :
    ¬ IsTransferIdempotent (purificationTensor transientPurifier) := by
  let T := Kraus.transferMap (purificationTensor transientPurifier)
  have hT (X : Matrix (Fin 3) (Fin 3) ℂ) :
      T X = transientBond * X * transientBondᴴ := by
    change Kraus.transferMap (purificationTensor transientPurifier) X = _
    rw [Kraus.transferMap_apply]
    change (∑ p : Fin 2, purificationTensor transientPurifier p * X *
      (purificationTensor transientPurifier p)ᴴ) = _
    rw [Fin.sum_univ_two]
    have h0 : purificationTensor transientPurifier 0 = transientBond := rfl
    have h1 : purificationTensor transientPurifier 1 = 0 := rfl
    simp only [h0, h1, Matrix.zero_mul, add_zero]
  have h22 : T (Matrix.single 2 2 1) = Matrix.single 1 1 1 := by
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transientBond, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h11 : T (Matrix.single 1 1 1) = 0 := by
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transientBond, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  intro h
  have hsame : T (T (Matrix.single 2 2 1)) = T (Matrix.single 2 2 1) :=
    LinearMap.congr_fun h (Matrix.single 2 2 1)
  rw [h22, h11] at hsame
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hsame
  simp at he

/-- A locally purified tensor can generate the same nonzero product projector
at every positive length while its physical-trace transfer is nonidempotent.
This refutes the implication (iii) to (ii) in arXiv:1606.00608, Theorem 4.4,
lines 777–784, with (iii) read as the stated condition on the operators.
The product projector has one term in equation `PuriRFP`, with phase zero
and a channel that sends the scalar input to the one-spin projector.
See `docs/paper-gaps/cpsv16_purification_rfp_definition.tex`. -/
theorem exists_isLPDO_mpo_eq_productProjector_not_isPhysicalTraceIdempotent :
    ∃ M : MPOTensor 2 (3 * 3), IsLPDO M ∧
      (∀ N : ℕ, 0 < N → mpo M N = Matrix.single 0 0 1) ∧
      ¬ IsPhysicalTraceIdempotent M := by
  let e := (finProdFinEquiv (m := 3) (n := 3)).symm
  let M : MPOTensor 2 (3 * 3) := fun (i, j) ↦
    (∑ k : Fin 1, transientPurifier i k ⊗ₖ
      (transientPurifier j k).map (starRingEnd ℂ)).submatrix e e
  have hM (i j : Fin 2) : M (i, j) =
      (∑ k : Fin 1, transientPurifier i k ⊗ₖ
        (transientPurifier j k).map (starRingEnd ℂ)).submatrix e e := rfl
  refine ⟨M, ⟨1, 3, transientPurifier, e, hM⟩, ?_, ?_⟩
  · intro N hN
    rw [mpo_eq_purificationDensity transientPurifier e hM]
    ext σ τ
    simp only [purificationDensity, Matrix.of_apply, mpv_transientPurifier hN]
    by_cases hσ : σ = 0 <;> by_cases hτ : τ = 0 <;>
      simp [eq_comm (a := (0 : Fin N → Fin 2)), hσ, hτ]
  · intro h
    exact not_isTransferIdempotent_transientPurifier
      ((purificationTensor_isTransferIdempotent_iff_physTraceTransfer_sq
        transientPurifier e hM).mpr ((isPhysicalTraceIdempotent_iff M).mp h))

end MPOTensor
