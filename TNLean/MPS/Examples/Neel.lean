/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
public import QICLean.Algebra.SpinCover.Basic
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Tensors of period two

The two letters exchange the virtual basis vectors in opposite directions.
The transfer map therefore interchanges the diagonal entries and kills the
off-diagonal entries. This realizes the antiferromagnetic example of
arXiv:1708.00029, Section 1, lines 174–177.

A second tensor of period two has bond dimension three, so the period of an irreducible transfer
map need not divide the bond dimension, contrary to arXiv:2011.12127, line 1817.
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

private theorem neelTensor_transfer_difference :
    Kraus.mapLM neelTensor (SpinCover.pauli 2) = -(SpinCover.pauli 2) := by
  rw [neelTensor_transfer]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [SpinCover.pauli_two]

private theorem eq_smul_neelDifference_of_transfer_eq_neg (X : Mat)
    (h : Kraus.mapLM neelTensor X = -X) : X = X 0 0 • (SpinCover.pauli 2) := by
  rw [neelTensor_transfer] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_two]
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
  have hEigen : Kraus.mapLM neelTensor (F (SpinCover.pauli 2)) = -(F (SpinCover.pauli 2)) := calc
    _ = F (Kraus.mapLM neelTensor (SpinCover.pauli 2)) := LinearMap.congr_fun hComm _
    _ = _ := by rw [neelTensor_transfer_difference, map_neg]
  let c := F (SpinCover.pauli 2) 0 0
  have hc : F (SpinCover.pauli 2) = c • (SpinCover.pauli 2) :=
    eq_smul_neelDifference_of_transfer_eq_neg _ hEigen
  have hHerm : (SpinCover.pauli 2).IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [SpinCover.pauli_two]
  have hreal : c.im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint c).mpr ((hF.map_isHermitian hHerm).apply 0 0)
  have hsquare : (c * c) • (SpinCover.pauli 2) = -(SpinCover.pauli 2) := calc
    _ = F (c • (SpinCover.pauli 2)) := by rw [map_smul, hc, smul_smul]
    _ = F (F (SpinCover.pauli 2)) := congrArg F hc.symm
    _ = -(SpinCover.pauli 2) := by
      simpa only [pow_two, mul_apply_eq_comp, neelTensor_transfer_difference] using
        LinearMap.congr_fun hroot (SpinCover.pauli 2)
  have hre := congrArg (fun X : Mat ↦ (X 0 0).re) hsquare
  norm_num [SpinCover.pauli_two, Complex.mul_re, hreal] at hre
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

/-- An irreducible left-canonical tensor has period two when its transfer map `E` satisfies
`E ^ 3 = E` and has a nonzero fixed point and an eigenvector of eigenvalue `-1`. -/
private theorem isPeriodic_two_of_transfer_cube {α : Type*} [Fintype α] {D : ℕ}
    {A : MPTensor α (Fin D)} (hirr : Kraus.IsIrreducibleFamily A) (htp : Kraus.IsTP A)
    (hcube : Kraus.mapLM A ^ 3 = Kraus.mapLM A)
    {ρ Z : Matrix (Fin D) (Fin D) ℂ} (hρ0 : ρ ≠ 0) (hρ : Kraus.mapLM A ρ = ρ)
    (hZ0 : Z ≠ 0) (hZ : Kraus.mapLM A Z = -Z) : IsPeriodic 2 A where
  irreducible := hirr
  leftCanonical := htp
  period_pos := by decide
  peripheral_eq := by
    ext μ
    change (Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ = 1) ↔ μ ^ 2 = 1
    constructor
    · rintro ⟨hμ, hnorm⟩
      obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
      have hpow := hX.pow_apply 3
      rw [hcube, hX.apply_eq_smul] at hpow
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
          ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hρ), hρ0⟩
      · exact Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hZ), hZ0⟩

/-- The Néel tensor is irreducible of period two, as in the
antiferromagnetic example of arXiv:1708.00029, Section 1. -/
theorem neelTensor_isPeriodic : IsPeriodic 2 neelTensor :=
  isPeriodic_two_of_transfer_cube neelTensor_irreducible neelTensor_isTP neelTensor_transfer_cube
    one_ne_zero neelTensor_transfer_one
    (fun h ↦ by simpa [SpinCover.pauli_two] using congrFun (congrFun h 0) 0)
    neelTensor_transfer_difference

/-! ### The period need not divide the bond dimension -/

/-- The tensor of bond dimension three with letters `E₀₁`, `E₀₂`, `E₁₀/√2`, `E₂₀/√2`: the
Markov chain that alternates between the state `0` and one of the states `1`, `2`. -/
noncomputable def alternatingThreeTensor : MPSTensor 4 3 :=
  ![Matrix.single 0 1 1, Matrix.single 0 2 1, Matrix.single 1 0 ((√2 : ℝ) : ℂ)⁻¹,
    Matrix.single 2 0 ((√2 : ℝ) : ℂ)⁻¹]

private theorem alternatingThreeTensor_transfer (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Kraus.mapLM alternatingThreeTensor X =
      Matrix.diagonal ![X 1 1 + X 2 2, X 0 0 / 2, X 0 0 / 2] := by
  have h (x : ℂ) : ((√2 : ℝ) : ℂ)⁻¹ * x * ((√2 : ℝ) : ℂ)⁻¹ = x / 2 := by
    rw [mul_right_comm, (Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two)]
    ring
  rw [Kraus.transferMap_apply, Fin.sum_univ_four]
  simp only [alternatingThreeTensor, Matrix.cons_val, Matrix.conjTranspose_single,
    Matrix.single_mul_mul_single, star_one, one_mul, mul_one, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem alternatingThreeTensor_isTP : Kraus.IsTP alternatingThreeTensor := by
  change (∑ i : Fin 4, (alternatingThreeTensor i)ᴴ * alternatingThreeTensor i) = 1
  rw [Fin.sum_univ_four]
  simp only [alternatingThreeTensor, Matrix.cons_val, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same, star_one, one_mul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, (Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply]

/-- **The period of an irreducible transfer map need not divide the bond dimension.** The tensor
`alternatingThreeTensor` is irreducible and left-canonical with period two, and its bond dimension
is three. Hence the peripheral eigenvalues `exp(2πiq/p)` do not satisfy `p ∣ D`, as stated in
arXiv:2011.12127, §IV.A (`Papers/2011.12127/TN-Review-main.tex` line 1817); in general only
`p ≤ D` holds (`MPSTensor.IsPeriodic.period_le_bondDim`).
See `docs/paper-gaps/cpgsv21_period_divides_bond_dimension.tex`. -/
theorem alternatingThreeTensor_isPeriodic : IsPeriodic 2 alternatingThreeTensor := by
  have hch : IsChannel (Kraus.mapLM alternatingThreeTensor) :=
    Kraus.isChannel_mapLM _ alternatingThreeTensor_isTP
  have hρ : Kraus.mapLM alternatingThreeTensor (Matrix.diagonal ![2, 1, 1]) =
      Matrix.diagonal ![2, 1, 1] := by
    rw [alternatingThreeTensor_transfer]
    congr 1
    ext i
    fin_cases i <;> norm_num [Matrix.diagonal]
  have hirr : Kraus.IsIrreducibleFamily alternatingThreeTensor := by
    apply Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM
    refine isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique _ hch.pos hch.tp
      (Matrix.diagonal ![2, 1, 1]) (Matrix.PosDef.diagonal fun i ↦ by
        fin_cases i <;> norm_num) hρ fun X _ hX ↦ ⟨X 0 0 / 2, ?_⟩
    rw [alternatingThreeTensor_transfer] at hX
    have h0 : X 1 1 + X 2 2 = X 0 0 := by simpa using congrFun (congrFun hX 0) 0
    rw [h0] at hX
    conv_lhs => rw [← hX]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine isPeriodic_two_of_transfer_cube hirr alternatingThreeTensor_isTP ?_ ?_ hρ
    (Z := Matrix.diagonal ![2, -1, -1]) ?_ ?_
  · refine LinearMap.ext fun X ↦ ?_
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, alternatingThreeTensor_transfer]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.diagonal]
  · exact fun h ↦ by simpa using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa using congrFun (congrFun h 0) 0
  · rw [alternatingThreeTensor_transfer]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

end MPSTensor
