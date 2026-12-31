/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Coefficients.BNTAlgebraTensorClause
public import TNLean.MPS.Operator.DensityOperator.PureAreaLaw
public import TNLean.MPS.Examples.Dimer.RescalingStableChiUniformity
public import TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFPCanonicalForm
public import TNLean.Algebra.QubitBasics
import QICLean.Channel.Entanglement.Separable
import TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFPViaTS
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Kraus.Transfer
import TNLean.MPS.Tensor.Words.LetterSpan

/-!
# Explicit vertical BNT clause for the rescaling-stable example

The normalized vertical component is the doubled tensor of the four matrices
`A`.  It is not the original horizontal closed MPO.

## Main definitions

* `verticalComponent` is the normalized doubled vertical component.
* `R_verticalDecomposition` is the vertical canonical decomposition with this
  component as its only normal tensor.
* `R_oneLabelBNTAlgebraTensorClause` packages the explicit tensor-attached
  clause with multiplicity weight `25/32` and diagonal data `oneLabelChi`.

## Main results

* `verticalComponent_isNormalTensor` proves that the normalized component is a normal tensor.
* `mpo_verticalComponent` identifies the closed operators of the component with the
  pure-state density matrices of `A`.
* `mpvOverlap_A_eq_wMat_pow_trace` identifies the component square coefficient
  with the trace powers defining `oneLabelCoeffs`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.14(ii), lines 972--985, and Appendix C.4, lines 1929--1947 and
  2011--2029

## Length-dependent BNT coefficients for a renormalization fixed point

This file assembles the established properties of the dimer tensor `R` into
a normalization-free variant of the question after Theorem 4.14 of CPSV16.

### Main result

* `exists_isRFPViaTS_not_lengthIndependent_bntCoefficients_R` exhibits `R` in
  literal CPSV canonical form as an MPDO renormalization fixed point whose
  displayed tensor-attached BNT coefficient family depends on chain length.

### References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.14 and the question at lines 995--997.
-/

@[expose] public section

section

open scoped BigOperators ComplexOrder Matrix Kronecker

noncomputable section

namespace MPOTensor.RescalingStableLengthDependentRFP

/-- The normalized vertical component of `R`. -/
def verticalComponent : MPOTensor 4 4 :=
  doubledTensor A

/-- The vertical tensor of `R` is `25/32` times its normalized component. -/
theorem verticalTensor_R_eq_smul_verticalComponent :
    verticalTensor R = (25 / 32 : ℂ) • verticalComponent := by
  funext ab i j
  rw [verticalTensor_apply, R_apply]
  simp only [verticalComponent, doubledTensor,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Fin.twoProdEquiv,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    starRingEnd_apply]

/-- Each letter `A a` is its nonzero value times its supporting matrix unit. -/
theorem A_eq_smul_single (a : Fin 4) :
    A a = sVal a • Matrix.single (aRow a) (aCol a) 1 := by
  fin_cases a <;> simp [A, sVal, aRow, aCol]

/-- A doubled vertical letter is a scaled matrix unit in the reindexed bond basis. -/
theorem verticalComponent_apply_eq_submatrix (a b : Fin 4) :
    verticalComponent (a, b) =
      (A a ⊗ₖ A b).submatrix Fin.twoProdEquiv.symm Fin.twoProdEquiv.symm := by
  unfold verticalComponent
  simp only [doubledTensor, A_map_star, Fin.twoProdEquiv]

/-- A doubled vertical letter is a scaled matrix unit in the reindexed bond basis. -/
theorem verticalComponent_apply (a b : Fin 4) :
    verticalComponent (a, b) =
      (sVal a * sVal b) • Matrix.single
        (Fin.twoProdEquiv (aRow a, aRow b)) (Fin.twoProdEquiv (aCol a, aCol b)) 1 := by
  unfold verticalComponent
  simp only [doubledTensor]
  rw [A_map_star, A_eq_smul_single a, A_eq_smul_single b,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.single_kronecker_single]
  simp only [mul_one, Fin.twoProdEquiv]
  change (sVal a * sVal b) •
      (Matrix.single (aRow a, aRow b) (aCol a, aCol b) (1 : ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = _
  rw [Matrix.submatrix_single_equiv]
  simp only [Equiv.symm_symm]

private def aIndex : Fin 2 → Fin 2 → Fin 4
  | 0, 0 => 0
  | 1, 1 => 1
  | 0, 1 => 2
  | 1, 0 => 3

@[simp] private theorem aRow_aIndex (r c : Fin 2) : aRow (aIndex r c) = r := by
  fin_cases r <;> fin_cases c <;> rfl

@[simp] private theorem aCol_aIndex (r c : Fin 2) : aCol (aIndex r c) = c := by
  fin_cases r <;> fin_cases c <;> rfl

/-- Each matrix unit occurs as a nonzero scaled component letter. -/
theorem exists_verticalComponent_eq_smul_single (p q : Fin 4) :
    ∃ v : Fin 4 × Fin 4, ∃ c : ℂ, c ≠ 0 ∧
      verticalComponent v = c • Matrix.single p q 1 := by
  let pp := Fin.twoProdEquiv.symm p
  let qq := Fin.twoProdEquiv.symm q
  let a := aIndex pp.1 qq.1
  let b := aIndex pp.2 qq.2
  let c : ℂ := sVal a * sVal b
  refine ⟨(a, b), c,
    mul_ne_zero (sVal_ne_zero a) (sVal_ne_zero b), ?_⟩
  rw [verticalComponent_apply]
  change c • Matrix.single
      (Fin.twoProdEquiv (aRow a, aRow b)) (Fin.twoProdEquiv (aCol a, aCol b)) 1 = _
  simp only [a, b, aRow_aIndex, aCol_aIndex]
  simp only [pp, qq, Prod.eta, Equiv.apply_symm_apply]

/-- The normalized vertical component is injective at one site. -/
theorem verticalComponent_isInjective : Kraus.IsInjective verticalComponent :=
  MPSTensor.isInjective_of_letter_eq_smul_single exists_verticalComponent_eq_smul_single

/-- The four matrices `A` are left-canonical. -/
theorem A_isLeftCanonical : MPTensor.IsLeftCanonical A := by
  unfold MPTensor.IsLeftCanonical Kraus.IsTP
  have h₄ : star (4 / 5 : ℂ) * (4 / 5) = 16 / 25 := by simp; norm_num
  have h₃ : star (3 / 5 : ℂ) * (3 / 5) = 9 / 25 := by simp; norm_num
  rw [Fin.sum_univ_four]
  simp only [A, Matrix.smul_single, smul_eq_mul, mul_one, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same, h₄, h₃]
  rw [add_assoc, add_comm (Matrix.single 1 1 (9 / 25)), add_add_add_comm, ← Matrix.single_add,
    ← Matrix.single_add, ← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal,
    Fin.sum_univ_two]
  norm_num

/-- The normalized vertical component is left-canonical. -/
theorem verticalComponent_isLeftCanonical : verticalComponent.IsLeftCanonical := by
  unfold MPTensor.IsLeftCanonical Kraus.IsTP
  rw [Fintype.sum_prod_type]
  have hterm (a b : Fin 4) :
      (verticalComponent (a, b))ᴴ * verticalComponent (a, b) =
        (((A a)ᴴ * A a) ⊗ₖ ((A b)ᴴ * A b)).submatrix
          Fin.twoProdEquiv.symm Fin.twoProdEquiv.symm := by
    rw [verticalComponent_apply_eq_submatrix,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  change (∑ a : Fin 4, ∑ b : Fin 4,
      (((A a)ᴴ * A a) ⊗ₖ ((A b)ᴴ * A b))).submatrix
        Fin.twoProdEquiv.symm Fin.twoProdEquiv.symm = 1
  rw [← Matrix.sum_kronecker_sum, A_isLeftCanonical, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- Algebraic injectivity makes the normalized vertical component normal. -/
theorem verticalComponent_isNormal : Kraus.IsNormal verticalComponent :=
  verticalComponent_isInjective.isNormal

/-- The normalized vertical component is a CPSV normal tensor. -/
theorem verticalComponent_isNormalTensor : verticalComponent.IsNormalTensor :=
  MPSTensor.isNormalTensor_of_isNormal_leftCanonical verticalComponent
    verticalComponent_isNormal verticalComponent_isLeftCanonical

/-- The vertical tensor of `R` is `25/32` times the normalized vertical component, which gives its
vertical canonical decomposition with one label. -/
noncomputable def R_verticalDecomposition : CPSVVerticalDecomposition R :=
  .ofNormalTensor verticalComponent_isNormalTensor (ω := 25 / 32) (by norm_num) 1 (by simp)
    fun v ↦ by simp [verticalTensor_R_eq_smul_verticalComponent]

/-- The concrete vertical component operator is the pure-state density matrix of `A`. -/
theorem mpo_verticalComponent (L : ℕ) :
    mpo verticalComponent L = MPSTensor.pureState A L := by
  rw [verticalComponent, mpo_doubledTensor]

private theorem pureState_mul_self {d D : ℕ} (B : MPSTensor d D) (L : ℕ) :
    MPSTensor.pureState B L * MPSTensor.pureState B L =
      MPTensor.mpvOverlap B B L • MPSTensor.pureState B L := by
  ext σ τ
  simp only [MPSTensor.pureState, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.smul_apply, smul_eq_mul, MPTensor.mpvOverlap]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem transferMap_A_diagonal (x : Fin 2 → ℂ) :
    Kraus.mapLM A (Matrix.diagonal x) =
      Matrix.diagonal (wMat.mulVec x) := by
  rw [Kraus.transferMap_apply, Fin.sum_univ_four]
  simp only [A, Matrix.smul_single, smul_eq_mul, mul_one, Matrix.conjTranspose_single,
    Matrix.single_mul_mul_single, Matrix.diagonal_apply_eq]
  rw [add_assoc, add_add_add_comm, ← Matrix.single_add, ← Matrix.single_add,
    ← Matrix.sum_single_eq_diagonal, Fin.sum_univ_two]
  congr 2 <;> simp [wMat, dotProduct] <;> ring

private theorem transferMap_A_pow_single_diag (N : ℕ) (i : Fin 2) :
    (Kraus.mapLM A ^ N) (Matrix.single i i 1) =
      Matrix.diagonal (fun j ↦ (wMat ^ N) j i) := by
  induction N with
  | zero =>
      ext j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Matrix.single, Matrix.one_apply]
  | succ N ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, transferMap_A_diagonal]
      ext j k
      by_cases hjk : j = k
      · subst k
        simp only [Matrix.diagonal_apply_eq]
        rw [show wMat ^ (N + 1) = wMat * wMat ^ N by exact pow_succ' wMat N,
          Matrix.mul_apply]
        rfl
      · simp [Matrix.diagonal_apply_ne _ hjk]

private theorem transferMap_A_single_offdiag (i j : Fin 2) (hij : i ≠ j) :
    Kraus.mapLM A (Matrix.single i j 1) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact transferMap_A_single01
  · exact transferMap_A_single10
  · exact (hij rfl).elim

private theorem transferMap_A_pow_single_offdiag
    (L : ℕ) (hL : 0 < L) (i j : Fin 2) (hij : i ≠ j) :
    (Kraus.mapLM A ^ L) (Matrix.single i j 1) = 0 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [pow_succ, mul_apply_eq_comp, transferMap_A_single_offdiag i j hij, map_zero]

/-- The self-overlap of `A` is the trace of the explicit two-dimensional local factor. -/
theorem mpvOverlap_A_eq_wMat_pow_trace (L : ℕ) (hL : 0 < L) :
    MPTensor.mpvOverlap A A L = (wMat ^ L).trace := by
  rw [← MPSTensor.trace_mixedMapLM_pow_eq_mpvOverlap A A L,
    Kraus.mixedMapLM_self]
  rw [Matrix.linearMap_trace_eq_sum_apply_single]
  simp only [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j : Fin 2,
        ((Kraus.mapLM A ^ L) (Matrix.single i j 1)) i j) =
        ((Kraus.mapLM A ^ L) (Matrix.single i i 1)) i i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [transferMap_A_pow_single_offdiag L hL i j hji.symm]
        simp
      · simp
    _ = (wMat ^ L) i i := by
      rw [transferMap_A_pow_single_diag]
      simp

private theorem oneLabel_sameLengthProduct :
    (verticalBNTOperatorFamily fun _ : Fin 1 ↦ verticalComponent).HasSameLengthProductForm
      oneLabelCoeffs := by
  intro L hL α β
  fin_cases α
  fin_cases β
  simp only [verticalBNTOperatorFamily_operator,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [mpo_verticalComponent, pureState_mul_self,
    mpvOverlap_A_eq_wMat_pow_trace L hL,
    ← oneLabelCoeffs_coeff_eq_wMat_pow_trace L hL]
  congr 2

private theorem oneLabel_idempotent :
    (verticalBNTTraceScalarFamily fun _ (_ : Fin 1) ↦ (25 / 32 : ℂ)).HasIdempotentCoefficientForm
      oneLabelCoeffs := by
  intro γ
  fin_cases γ
  simp only [verticalBNTTraceScalarFamily_traceScalar,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change (25 / 32 : ℂ) = oneLabelCoeffs.coeff 1 0 0 0 *
    ((25 / 32 : ℂ) * (25 / 32 : ℂ))
  rw [oneLabelCoeffs_coeff]
  norm_num [lambda]

/-- The algebra clause of the one-label fusion data of the rescaling-stable tensor. -/
noncomputable def R_oneLabelAlgebraClause :
    BNTAlgebraClause oneLabelCoeffs
      (verticalBNTOperatorFamily fun _ : Fin 1 ↦ verticalComponent)
      (verticalBNTTraceScalarFamily fun _ (_ : Fin 1) ↦ (25 / 32 : ℂ)) where
  positiveChi := oneLabelChiTracePowerForm
  sameLengthProduct := by exact oneLabel_sameLengthProduct
  idempotent := by exact oneLabel_idempotent

/-- The complete explicit one-label BNT algebra tensor clause for `R`. -/
noncomputable def R_oneLabelBNTAlgebraTensorClause : BNTAlgebraTensorClause R where
  __ := R_verticalDecomposition
  coeffs := oneLabelCoeffs
  algebraClause := R_oneLabelAlgebraClause

end MPOTensor.RescalingStableLengthDependentRFP
end

end

section

open scoped ComplexOrder

noncomputable section

namespace MPOTensor.RescalingStableLengthDependentRFP

/-- The dimer tensor `R` is an MPDO renormalization fixed point in literal CPSV
canonical form, and its explicit one-label tensor-attached BNT presentation has
coefficients that depend on the positive chain length.

This proves a normalization-free variant of the question in
arXiv:1606.00608, lines 995--997, for the displayed vertical presentation. It
does not assert presentation independence.

**Scope restriction (unit-weight convention):** The source additionally assumes
that every canonical weight has modulus at most one and at least one has
modulus one; that normalization is not part of this statement. The resulting
fixed-representative scale tension is recorded in
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.pdf>. -/
theorem exists_isRFPViaTS_not_lengthIndependent_bntCoefficients_R :
    ∃ (M : MPOTensor 4 4) (H : BNTAlgebraTensorClause M),
      MPTensor.IsCanonicalForm M ∧
        IsMPDO M ∧ IsRFPViaTS M ∧ ¬ H.coeffs.LengthIndependent := by
  exact ⟨R, R_oneLabelBNTAlgebraTensorClause,
    R_isCanonicalForm, R_isMPDO, isRFPViaTS_R,
    oneLabelCoeffs_not_lengthIndependent⟩

end MPOTensor.RescalingStableLengthDependentRFP
end

end
