/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# The period-two Néel tensor

The two letters exchange the virtual basis vectors in opposite directions.
The transfer map therefore interchanges the diagonal entries and kills the
off-diagonal entries. This realizes the antiferromagnetic example of
arXiv:1708.00029, Section 1, lines 174–177.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace MPSTensor

/-- The two matrix units for the period-two antiferromagnetic state in
arXiv:1708.00029, Section 1, lines 174–177. -/
def neelTensor : MPSTensor 2 2 := fun i ↦ Matrix.single i i.rev 1

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The Néel transfer map interchanges the diagonal entries. -/
private theorem neelTensor_transfer (X : Mat) :
    Kraus.mapLM neelTensor X = !![X 1 1, 0; 0, X 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Kraus.transferMap_apply, neelTensor, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Fin.rev]

private def neelDifference : Mat := !![1, 0; 0, -1]

private theorem neelTensor_transfer_difference :
    Kraus.mapLM neelTensor neelDifference = -neelDifference := by
  rw [neelTensor_transfer]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [neelDifference]

private theorem eq_smul_neelDifference_of_transfer_eq_neg (X : Mat)
    (h : Kraus.mapLM neelTensor X = -X) : X = X 0 0 • neelDifference := by
  rw [neelTensor_transfer] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neelDifference]
  · simpa using (congrFun (congrFun h 0) 1).symm
  · simpa using (congrFun (congrFun h 1) 0).symm
  · simpa using congrFun (congrFun h 0) 0

/-- The transfer map of the Néel tensor has no positive square root.
Its Hermitian eigenspace at (-1) is a real line. -/
theorem neelTensor_transfer_no_positive_squareRoot
    (F : Mat →ₗ[ℂ] Mat) (hF : IsPositiveMap F) :
    F ^ 2 ≠ Kraus.mapLM neelTensor := by
  intro hroot
  have hComm : Kraus.mapLM neelTensor * F = F * Kraus.mapLM neelTensor := by
    rw [← hroot, pow_two, mul_assoc]
  have hEigen : Kraus.mapLM neelTensor (F neelDifference) = -(F neelDifference) := calc
    _ = F (Kraus.mapLM neelTensor neelDifference) := LinearMap.congr_fun hComm _
    _ = _ := by rw [neelTensor_transfer_difference, map_neg]
  let c := F neelDifference 0 0
  have hc : F neelDifference = c • neelDifference :=
    eq_smul_neelDifference_of_transfer_eq_neg _ hEigen
  have hHerm : neelDifference.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [neelDifference]
  have hreal : c.im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint c).mpr ((hF.map_isHermitian hHerm).apply 0 0)
  have hsquare : (c * c) • neelDifference = -neelDifference := calc
    _ = F (c • neelDifference) := by rw [map_smul, hc, smul_smul]
    _ = F (F neelDifference) := congrArg F hc.symm
    _ = -neelDifference := by
      simpa only [pow_two, mul_apply_eq_comp, neelTensor_transfer_difference] using
        LinearMap.congr_fun hroot neelDifference
  have hre := congrArg (fun X : Mat ↦ (X 0 0).re) hsquare
  norm_num [neelDifference, Complex.mul_re, hreal] at hre
  nlinarith [sq_nonneg c.re]

private theorem neelTensor_transfer_cube :
    Kraus.mapLM neelTensor ^ 3 = Kraus.mapLM neelTensor := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  ext X i j
  simp only [mul_apply_eq_comp, neelTensor_transfer]
  fin_cases i <;> fin_cases j <;> rfl

/-- Every positive odd power of the Néel transfer map is the map itself. -/
theorem neelTensor_transfer_odd_pow (k : ℕ) :
    Kraus.mapLM neelTensor ^ (2 * k + 1) = Kraus.mapLM neelTensor := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih,
      ← pow_succ', neelTensor_transfer_cube]

private theorem neelTensor_isTP : Kraus.IsTP neelTensor := by
  change (∑ i : Fin 2, (neelTensor i)ᴴ * neelTensor i) = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [neelTensor, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, Fin.rev, Matrix.one_apply] <;> decide

/-- The two Néel letters give a trace-preserving completely positive map. -/
theorem neelTensor_transfer_isChannel : IsChannel (Kraus.mapLM neelTensor) :=
  Kraus.isChannel_mapLM _ neelTensor_isTP

private theorem neelTensor_transfer_one : Kraus.mapLM neelTensor 1 = 1 := by
  rw [neelTensor_transfer]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

private theorem neelTensor_irreducible : Kraus.IsIrreducibleFamily neelTensor := by
  apply Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM
  refine isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique
    (Kraus.mapLM neelTensor) neelTensor_transfer_isChannel.pos
    neelTensor_transfer_isChannel.tp 1 Matrix.PosDef.one neelTensor_transfer_one ?_
  intro X _ hX
  refine ⟨X 0 0, ?_⟩
  rw [neelTensor_transfer] at hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · simpa using (congrFun (congrFun hX 0) 1).symm
  · simpa using (congrFun (congrFun hX 1) 0).symm
  · simpa using congrFun (congrFun hX 0) 0

/-- The Néel tensor is irreducible of period two, as in the
antiferromagnetic example of arXiv:1708.00029, Section 1. -/
theorem neelTensor_isPeriodic : IsPeriodic 2 neelTensor where
  irreducible := neelTensor_irreducible
  leftCanonical := neelTensor_isTP
  period_pos := by decide
  peripheral_eq := by
    ext μ
    change (Module.End.HasEigenvalue (Kraus.mapLM neelTensor) μ ∧ ‖μ‖ = 1) ↔ μ ^ 2 = 1
    constructor
    · rintro ⟨hμ, hnorm⟩
      obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
      have hpow := hX.pow_apply 3
      rw [neelTensor_transfer_cube, hX.apply_eq_smul] at hpow
      have hdiff : (μ ^ 3 - μ) • X = 0 := by
        rw [sub_smul, ← hpow, sub_self]
      have hμpow := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hX.2)
      have hμzero : μ ≠ 0 := by
        intro h
        simp [h] at hnorm
      apply mul_right_cancel₀ hμzero
      rw [← pow_succ, one_mul, hμpow]
    · intro hμ
      refine ⟨?_, Complex.norm_eq_one_of_pow_eq_one hμ (by decide)⟩
      rcases sq_eq_one_iff.mp hμ with rfl | rfl
      · exact Module.End.hasEigenvalue_of_hasEigenvector
          (Module.End.hasEigenvector_iff.mpr
            ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using neelTensor_transfer_one),
              one_ne_zero⟩)
      · refine Module.End.hasEigenvalue_of_hasEigenvector
          ((Module.End.hasEigenvector_iff (x := neelDifference)).mpr ⟨?_, ?_⟩)
        · exact Module.End.mem_eigenspace_iff.mpr (by simpa using neelTensor_transfer_difference)
        · intro h
          have h00 := congrFun (congrFun h 0) 0
          norm_num [neelDifference] at h00

end MPSTensor
