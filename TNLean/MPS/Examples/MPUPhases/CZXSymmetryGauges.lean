/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CZX.CZXReviewTensor
public import TNLean.MPS.Examples.MPUPhases.ConjugationPhaseRepresentatives
public import TNLean.MPS.Examples.MPUPhases.TimeReversalSecondSigns
public import TNLean.MPS.FundamentalTheorem.TimeReversalIndex
public import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
public import TNLean.MPS.Operator.Unitary.Identity
public import QICLean.Algebra.SpinCover.Basic
import TNLean.MPS.MPU.Index.IdentityIndex
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalMPSClass
import TNLean.MPS.Transfer.Scaling
import TNLean.MPS.MPU.StandardForm.ConjugationSymmetry
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationStrictEquivalence
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Kraus.Transfer

/-!
# Symmetry gauges and conjugation class of the CZX matrix product unitary

The remark after Example `example:czx` of arXiv:1703.09188 (lines 1932--1943) records two
further properties of the CZX matrix product unitary defined by `u = CZ (X ⊗ X)` and `v = CZ`:

1. Blocking two sites of the one-site tensor `A` (`CZXCompression.reviewCZXTensor`, with
   `A^{01} = [[1, 1], [0, 0]]` and `A^{10} = [[0, 0], [1, -1]]`) yields an injective tensor in
   standard form with gates `u, v`, and the virtual gauge transformation arising from time
   reversal is `G = σ_y`, giving the nontrivial phase `G conj(G) = -1` matching `σ⁽²⁾ = -1` by
   Proposition `prop:dagger-mps-class-and-mpu-class-equal` (lines 1933--1937).
2. Under conjugation symmetry and strict equivalence, the CZX standard form belongs to Case I
   of Proposition `corconj` with `det u = det v = -1` (Theorem `prop:conjsym-strict-equiv`).
   Under blocking, it falls into the trivial class of the identity MPU, which is also reflected
   directly in the blocked MPS representation by the trivial conjugation gauge `G = 1`
   (lines 1939--1943).

**Local fix (normalization):** arXiv:1703.09188, Example `example:czx`, line 1924, prints the
index formula `𝒰^{ud}_{ℓr} = (σ_x)_{ud} δ_{u,ℓ} H_{ℓ,r}` with the normalized Hadamard matrix
`H`, which makes the periodic operator sub-normalized (`2^{-N/2}` times unitary) and hence not
an MPU. This module uses `CZXCompression.reviewCZXTensor = √2 · printed2017Tensor`, which has
the unnormalized matrix `√2 H` and generates the exact CZX MPU. Documented in
`docs/paper-gaps/mpu_czx_tensor_normalization.tex`.

## Main results

* `MPOTensor.TimeReversalExamples.reviewCZXTensor_isMPUSimple`,
  `reviewCZXTensorCanonicalFormII`, `reviewCZXTensorCanonicalFormII_ρ`,
  `reviewCZXBlockTwo_isInjective`, `reviewCZXBlockTwoStandardForm`: the one-site CZX tensor is
  simple and in canonical form II with `ρ = (1/2) I_2`, and its two-site block is injective and
  in standard form with gates `u = CZ (X ⊗ X)` and `v = CZ`.
* `MPOTensor.TimeReversalExamples.blockOp_two_reviewCZXTensor_timeReversal_gauge`,
  `reviewCZXTensor_mps_timeReversal_sign_eq`,
  `intrinsicTimeReversalSign_blockOp_four_reviewCZXTensor`: virtual time-reversal gauge
  `G = σ_y` and `σ_y conj(σ_y) = -1 = σ⁽²⁾ · 1`.
* `MPOTensor.TimeReversalExamples.czx_gates_conjugation_caseI`,
  `reviewCZXBlockTwo_strictlyEquivalent_conjugation_of_signFlip`,
  `exists_strictlyEquivalent_conjugation_reviewCZXBlockTwo_signFlip`,
  `reviewCZXTensor_equivalentUnderSymmetry_conjugation_identity`,
  `blockOp_two_reviewCZXTensor_conjugation_gauge`: conjugation classification in Case I with
  `det u = det v = -1`, triviality after blocking, and blocked MPS conjugation gauge `G = 1`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace MPOTensor

namespace TimeReversalExamples

/-! ### Canonical form II, simplicity, and two-site standard form of CZX -/

/-- The unshifted CZX gate `u = CZ (X ⊗ X)`. -/
abbrev czxGateU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  controlledZ * ((SpinCover.pauli 0) ⊗ₖ (SpinCover.pauli 0))

/-- The shifted CZX gate `v = CZ`. -/
abbrev czxGateV : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  controlledZ

private theorem pauliX_apply (a b : Fin 2) :
    (SpinCover.pauli 0) a b = if a = b.rev then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero, Fin.rev]

private theorem czxGateV_apply (p q : Fin 2 × Fin 2) :
    czxGateV p q = if p = q then (-1 : ℂ) ^ (p.1.val * p.2.val) else 0 := by
  rw [czxGateV, controlledZ, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  · simp [h]

private theorem czxGateU_apply (p q : Fin 2 × Fin 2) :
    czxGateU p q =
      if p.1 = q.1.rev ∧ p.2 = q.2.rev then (-1 : ℂ) ^ (p.1.val * p.2.val) else 0 := by
  rw [czxGateU, controlledZ, Matrix.diagonal_mul, Matrix.kroneckerMap_apply,
    pauliX_apply, pauliX_apply]
  rcases p with ⟨a, b⟩
  by_cases h1 : a = q.1.rev <;> by_cases h2 : b = q.2.rev
  · simp only [h1, h2, ite_true, mul_one, and_self]
    rw [← h1, ← h2]
    fin_cases a <;> fin_cases b <;> simp
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- The one-site CZX tensor `CZXCompression.reviewCZXTensor` is simple in the sense of
arXiv:1703.09188, Definition III.2: its double-layer letters are diagonal and rank one,
with boundary vectors `a = |00⟩ + |11⟩` and `b = 1/2 (|00⟩ + |11⟩)`. -/
theorem reviewCZXTensor_isMPUSimple : IsMPUSimple CZXCompression.reviewCZXTensor := by
  let X : Fin 2 → Fin (2 * 2) → ℂ := fun i p ↦
    if finProdFinEquiv.symm p = (i.rev, i.rev) then 1 else 0
  let Y : Fin 2 → Fin (2 * 2) → ℂ := fun i q ↦
    (-1 : ℂ) ^ (i.rev.val * (finProdFinEquiv.symm q).1.val) *
      (-1 : ℂ) ^ (i.rev.val * (finProdFinEquiv.symm q).2.val)
  let a : Fin (2 * 2) → ℂ := fun p ↦
    if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 then 1 else 0
  let b : Fin (2 * 2) → ℂ := fun q ↦
    if (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q).2 then (2 : ℂ)⁻¹ else 0
  refine isMPUSimple_of_rankOne_diagonal X Y a b ?_ ?_ ?_
  · intro i k
    ext p q
    obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [doubleLayerTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, physicalAdjointTensor_apply,
      CZXCompression.reviewCZXTensor_apply]
    rw [Finset.sum_eq_single i.rev (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      simp only [X, Y, Matrix.vecMulVec_apply, Equiv.symm_apply_apply, Prod.mk.injEq, true_and,
        apply_ite (star : ℂ → ℂ), star_zero, star_pow, star_neg, star_one, ite_and, ite_mul,
        mul_ite, one_mul, zero_mul, mul_zero]
      split_ifs <;> rfl
    · simp [hik]
  · intro i k
    simp only [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      X, Y, a, b, Equiv.symm_apply_apply]
    fin_cases i <;> fin_cases k <;> norm_num [Fin.rev]
  · intro i
    simp only [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      X, Y, a, b, Equiv.symm_apply_apply]
    fin_cases i <;> norm_num [Fin.rev]

private theorem transferMap_normalized_reviewCZXTensor (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Kraus.mapLM (normalizedFlattening CZXCompression.reviewCZXTensor) X =
      Matrix.diagonal fun i ↦
        (2 : ℂ)⁻¹ * ∑ r₁ : Fin 2, ∑ r₂ : Fin 2,
          (-1 : ℂ) ^ (i.val * r₁.val) * X r₁ r₂ * (-1 : ℂ) ^ (i.val * r₂.val) := by
  have hflat : normalizedFlattening CZXCompression.reviewCZXTensor =
      fun ij ↦ (Real.sqrt (2 : ℕ) : ℂ)⁻¹ • CZXCompression.reviewCZXTensor ij := by
    funext ij
    simp [normalizedFlattening]
  rw [hflat, MPSTensor.transferMap_smul, Kraus.transferMap_apply]
  have hsqrt : (Real.sqrt (2 : ℕ) : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt (2 : ℕ) : ℂ)⁻¹ =
      (2 : ℂ)⁻¹ := by
    simp only [map_inv₀, Complex.conj_ofReal]
    simpa [Nat.cast_ofNat] using Complex.ofReal_sqrt_inv_mul_self (2 : ℝ) (by norm_num)
  rw [hsqrt]
  ext l r
  rw [Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single l,
    Finset.sum_eq_single l.rev]
  · by_cases h : l = r
    · subst h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CZXCompression.reviewCZXTensor_apply,
        Fin.rev_rev, and_self, ite_true, star_pow, star_neg, star_one, Matrix.diagonal_apply_eq,
        smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    · simp [Matrix.mul_apply, CZXCompression.reviewCZXTensor_apply, h, Ne.symm h]
  · intro j _ hj
    have hj' : l ≠ j.rev := fun h ↦ hj (by rw [h, Fin.rev_rev])
    simp [Matrix.mul_apply, CZXCompression.reviewCZXTensor_apply, hj']
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.mul_apply, CZXCompression.reviewCZXTensor_apply, hi.symm]
  · simp

private theorem transferMap_normalized_reviewCZXTensor_sq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Kraus.mapLM (normalizedFlattening CZXCompression.reviewCZXTensor)
      (Kraus.mapLM (normalizedFlattening CZXCompression.reviewCZXTensor) X) =
      X.trace • ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [transferMap_normalized_reviewCZXTensor, transferMap_normalized_reviewCZXTensor]
  rw [smul_smul, Matrix.smul_one_eq_diagonal]
  congr 1
  ext i
  fin_cases i <;>
    simp [Matrix.diagonal_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;>
    ring

private theorem transferMatrix_normalized_reviewCZXTensor_sq :
    transferMatrix (Kraus.mapLM (normalizedFlattening CZXCompression.reviewCZXTensor)) ^ 2 =
      Matrix.vecMulVec (((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vec)
        (1 : Matrix (Fin 2) (Fin 2) ℂ).vec := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [pow_two, ← transferMatrix_comp, transferMatrix_apply, LinearMap.comp_apply,
    transferMap_normalized_reviewCZXTensor_sq]
  simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace, Matrix.single,
    Matrix.smul_apply, Matrix.one_apply, ite_and, mul_comm, eq_comm]

/-- The one-site CZX tensor `CZXCompression.reviewCZXTensor` is in canonical form II with
ambient right fixed matrix `ρ = (1/2) I_2`.

Source: arXiv:1703.09188, equations `Erightleft` (lines 269--281) and `example:czx`
(lines 1914--1937). -/
def reviewCZXTensorCanonicalFormII :
    IsMPUCanonicalFormII CZXCompression.reviewCZXTensor :=
  (CZXCompression.reviewCZXTensor_isMPUPos.isMPU).canonicalFormIIOfSuppliedTransferPower
    ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (by
      have h : ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((2 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        simp [Complex.real_smul]
      rw [h]
      exact Matrix.PosDef.smul Matrix.PosDef.one (by positivity))
    (Matrix.isDiag_smul_one _ _) 2 (by exact transferMatrix_normalized_reviewCZXTensor_sq)

/-- The ambient right fixed matrix of `reviewCZXTensorCanonicalFormII` is `ρ = (1/2) I_2`. -/
theorem reviewCZXTensorCanonicalFormII_ρ :
    reviewCZXTensorCanonicalFormII.ρ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hfix := reviewCZXTensorCanonicalFormII.ρ_fixed
  have h2 := congrArg (Kraus.mapLM (normalizedFlattening CZXCompression.reviewCZXTensor)) hfix
  rw [transferMap_normalized_reviewCZXTensor_sq,
    reviewCZXTensorCanonicalFormII.ρ_trace, one_smul, hfix] at h2
  exact h2.symm

/-- Blocking two sites of `CZXCompression.reviewCZXTensor` produces an injective MPS tensor:
its four nonzero letters span `M₂(ℂ)`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1933--1935. -/
theorem reviewCZXBlockTwo_isInjective :
    Kraus.IsInjective (CZXCompression.reviewCZXTensor.blockOp 2) := by
  rw [Kraus.IsInjective, Submodule.eq_top_iff']
  intro M
  let w : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a b ↦
    CZXCompression.reviewCZXTensor.blockOp 2 (![a, b], ![a.rev, b.rev])
  have hw : ∀ a b, w a b ∈ Submodule.span ℂ
      (Set.range (CZXCompression.reviewCZXTensor.blockOp 2)) :=
    fun a b ↦ Submodule.subset_span ⟨(![a, b], ![a.rev, b.rev]), rfl⟩
  have hM : M =
      ((M 0 0 + M 0 1) / 2) • w 0 0 + ((M 0 0 - M 0 1) / 2) • w 0 1 +
      ((M 1 0 + M 1 1) / 2) • w 1 0 + ((M 1 1 - M 1 0) / 2) • w 1 1 := by
    ext l r
    fin_cases l <;> fin_cases r <;>
      simp [w, Matrix.mul_apply, CZXCompression.reviewCZXTensor_apply, Fin.rev] <;>
      ring
  rw [hM]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hw 0 0)) (Submodule.smul_mem _ _ (hw 0 1)))
    (Submodule.smul_mem _ _ (hw 1 0))) (Submodule.smul_mem _ _ (hw 1 1))

/-- The two-site block of `CZXCompression.reviewCZXTensor` is in standard form with the CZX
gates `u = CZ (X ⊗ X)` and `v = CZ`.

Source: arXiv:1703.09188, Example `example:czx` and remark after it, lines 1914--1935. -/
def reviewCZXBlockTwoStandardForm :
    TwoSiteStandardFormData (CZXCompression.reviewCZXTensor.blockOp 2) czxGateU czxGateV where
  phys_nonempty := inferInstance
  bond_pos := by decide
  left_pos := by decide
  right_pos := by decide
  X₁ p s := if p.1 = s then (-1 : ℂ) ^ (p.1.val * p.2.val) else 0
  X₂ p t := if p.1 = p.2 ∧ p.2 = t then 1 else 0
  u_unitary := isUnitaryBetween_czx
  v_unitary := isUnitaryBetween_controlledZ
  v_apply i₁ i₂ s t := by
    rw [czxGateV_apply, Finset.sum_eq_single i₂]
    · by_cases h1 : i₁ = s <;> by_cases h2 : i₂ = t <;> simp [h1, h2]
    · intro β _ hβ
      simp [hβ]
    · intro h
      exact (h (Finset.mem_univ i₂)).elim
  W_apply i j a c := by
    rw [MPTensor.blockOp_two_apply, Matrix.mul_apply]
    simp only [CZXCompression.reviewCZXTensor_apply, czxGateU_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, one_mul]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero]
    split_ifs with h₁ h₀ ha
    · rw [h₀]
    all_goals rfl

/-- At every positive length `N`, the two-site block of `CZXCompression.reviewCZXTensor`
generates the exact same periodic operator as the standard-form tensor built from `u` and `v`.

Source: arXiv:1703.09188, Example `example:czx`, lines 1914--1935. -/
theorem mpo_blockOp_two_reviewCZXTensor_eq_standardForm (N : ℕ) [NeZero N] :
    mpo (CZXCompression.reviewCZXTensor.blockOp 2) N =
      mpo (standardFormTensorOfGates czxGateU czxGateV) N := by
  apply (Matrix.reindex (twoSitePairConfigEquiv (Fin 2) N).symm
    (twoSitePairConfigEquiv (Fin 2) N).symm).injective
  rw [reviewCZXBlockTwoStandardForm.mpo_eq_shifted_mul_unshifted,
    mpo_standardFormTensorOfGates _ _ isUnitaryBetween_czx isUnitaryBetween_controlledZ]

/-- The periodic operators of the two-site-blocked CZX tensor are self-adjoint on every ring.

Source: arXiv:1703.09188, Example `example:czx`, lines 1914--1937. -/
theorem mpo_blockOp_two_reviewCZXTensor_eq_conjTranspose (N : ℕ) [NeZero N] :
    mpo (CZXCompression.reviewCZXTensor.blockOp 2) N =
      (mpo (CZXCompression.reviewCZXTensor.blockOp 2) N)ᴴ := by
  rw [mpo_blockOp_two_reviewCZXTensor_eq_standardForm]
  exact mpo_czx_eq_conjTranspose N

/-! ### Virtual time-reversal gauge `G = σ_y` -/

/-- The Pauli matrix `σ_y` is unitary. -/
theorem pauliY_mem_unitaryGroup : (SpinCover.pauli 1) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpinCover.pauli_one, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- One-site virtual time-reversal gauge relation for CZX: `conj(A^{ba}) = - σ_y† A^{ab} σ_y`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1933--1937. -/
theorem reviewCZXTensor_timeReversal_gauge (a b : Fin 2) :
    (CZXCompression.reviewCZXTensor (b, a)).map (starRingEnd ℂ) =
      (-1 : ℂ) • ((SpinCover.pauli 1)ᴴ * CZXCompression.reviewCZXTensor (a, b) *
        (SpinCover.pauli 1)) := by
  have hY : (SpinCover.pauli 1) = Complex.I • MPSTensor.complexOfInt !![0, -1; 1, 0] := by
    ext l r
    fin_cases l <;> fin_cases r <;> simp [SpinCover.pauli_one]
  have hstar (M : Matrix (Fin 2) (Fin 2) ℤ) :
      (MPSTensor.complexOfInt M)ᴴ = MPSTensor.complexOfInt Mᵀ := by
    ext l r
    simp
  have hmap (M : Matrix (Fin 2) (Fin 2) ℤ) :
      (MPSTensor.complexOfInt M).map (starRingEnd ℂ) = MPSTensor.complexOfInt M := by
    ext l r
    simp
  have hI : (-1 : ℂ) * star Complex.I * Complex.I = -1 := by simp
  have hint : ∀ a b : Fin 2, CZXCompression.reviewCZXIntTensor (b, a) =
      -((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        CZXCompression.reviewCZXIntTensor (a, b) * !![0, -1; 1, 0]) := by
    decide +kernel
  rw [CZXCompression.reviewCZXTensor, hmap, hint a b, MPSTensor.complexOfInt_neg,
    MPSTensor.complexOfInt_mul, MPSTensor.complexOfInt_mul, hY, conjTranspose_smul, hstar,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, hI, neg_one_smul]
  rfl

/-- Two-site blocked virtual time-reversal gauge relation for CZX:
`conj((A₂)^{ba}) = σ_y† (A₂)^{ab} σ_y`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1933--1937. -/
theorem blockOp_two_reviewCZXTensor_timeReversal_gauge (a b : Fin 2 → Fin 2) :
    (CZXCompression.reviewCZXTensor.blockOp 2 (b, a)).map (starRingEnd ℂ) =
      (1 : ℂ) • ((SpinCover.pauli 1)ᴴ * CZXCompression.reviewCZXTensor.blockOp 2 (a, b) *
        (SpinCover.pauli 1)) := by
  have hG : (SpinCover.pauli 1) * (SpinCover.pauli 1)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp pauliY_mem_unitaryGroup
  simpa using blockOp_two_timeReversal_gauge (SpinCover.pauli 1) hG (-1)
    reviewCZXTensor_timeReversal_gauge a b

/-- **CZX virtual time-reversal gauge and second sign.** Instantiating Proposition
`prop:dagger-mps-class-and-mpu-class-equal` (`mps_timeReversal_sign_eq_of_gauge`) on
`CZXCompression.reviewCZXTensor` with `G = σ_y` gives `σ_y conj(σ_y) = σ⁽²⁾ · 1`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1933--1937, citing
Proposition `prop:dagger-mps-class-and-mpu-class-equal`. -/
theorem reviewCZXTensor_mps_timeReversal_sign_eq :
    (SpinCover.pauli 1) * (SpinCover.pauli 1).map (starRingEnd ℂ) =
      intrinsicTimeReversalSign ((CZXCompression.reviewCZXTensor.blockOp 2).blockOp 2) • 1 :=
  reviewCZXTensorCanonicalFormII.mps_timeReversal_sign_eq_of_gauge
    reviewCZXTensor_isMPUSimple
    (fun N hN _ ↦ have : NeZero N := ⟨by omega⟩;
      mpo_blockOp_two_reviewCZXTensor_eq_conjTranspose N)
    ⟨(SpinCover.pauli 1), pauliY_mem_unitaryGroup⟩ 1
    blockOp_two_reviewCZXTensor_timeReversal_gauge

/-- The nontrivial phase `σ_y conj(σ_y) = -1` matches the second sign `σ⁽²⁾ = -1` of the CZX
standard form.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1932--1937. -/
theorem intrinsicTimeReversalSign_blockOp_four_reviewCZXTensor :
    intrinsicTimeReversalSign ((CZXCompression.reviewCZXTensor.blockOp 2).blockOp 2) = -1 := by
  have h := congrFun (congrFun (MPSTensor.pauliY_mul_map_star.symm.trans
    reviewCZXTensor_mps_timeReversal_sign_eq) 0) 0
  simpa using h.symm

/-! ### Conjugation symmetry: Case I with `det u = det v = -1`, trivial after blocking -/

/-- Both CZX gates `u = CZ (X ⊗ X)` and `v = CZ` are real. -/
theorem czx_gates_real :
    czxGateU.map (starRingEnd ℂ) = czxGateU ∧ czxGateV.map (starRingEnd ℂ) = czxGateV := by
  have hV : czxGateV.map (starRingEnd ℂ) = czxGateV := by
    ext p q
    simp only [czxGateV, controlledZ, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hX : (SpinCover.pauli 0).map (starRingEnd ℂ) = (SpinCover.pauli 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_zero]
  refine ⟨?_, hV⟩
  rw [czxGateU, Matrix.map_mul, Matrix.map_star_kronecker, hX]
  simpa [czxGateV] using congrArg (· * ((SpinCover.pauli 0) ⊗ₖ (SpinCover.pauli 0))) hV

/-- The determinant of `u = CZ (X ⊗ X)` is `-1`. -/
theorem det_czxGateU : czxGateU.det = -1 := by
  have hCZ : controlledZ.det = -1 := by
    rw [controlledZ, Matrix.det_diagonal]
    simp
  have hX : (SpinCover.pauli 0).det = -1 := by
    rw [SpinCover.pauli_zero, Matrix.det_fin_two]
    norm_num
  rw [czxGateU, Matrix.det_mul, Matrix.det_kronecker, hCZ, hX]
  norm_num

/-- The determinant of `v = CZ` is `-1`. -/
theorem det_czxGateV : czxGateV.det = -1 := by
  rw [czxGateV, controlledZ, Matrix.det_diagonal]
  simp

/-- **CZX conjugation-symmetry invariants.** The CZX gates `u = CZ (X ⊗ X)` and `v = CZ` belong
to Case I of Proposition `corconj` with `det u = det v = -1`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1939--1941. -/
theorem czx_gates_conjugation_caseI :
    IsConjugationCaseI czxGateU czxGateV ∧ czxGateU.det = -1 ∧ czxGateV.det = -1 := by
  refine ⟨⟨1, 1, one_mem _, one_mem _, transpose_one, transpose_one, ?_, ?_⟩,
    det_czxGateU, det_czxGateV⟩
  · simpa using czx_gates_real.1
  · simpa using czx_gates_real.2

/-- The one-site CZX tensor is real, hence fixed by conjugation with trivial virtual gauge `G = 1`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1939--1943. -/
theorem reviewCZXTensor_conjugation_gauge (a b : Fin 2) :
    (CZXCompression.reviewCZXTensor (a, b)).map (starRingEnd ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * CZXCompression.reviewCZXTensor (a, b) * 1 := by
  ext l r
  simp only [Matrix.map_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    CZXCompression.reviewCZXTensor_apply]
  split_ifs <;> simp

/-- On the injective two-site-blocked MPS representation of CZX, the virtual conjugation gauge is
`G = 1` (with trivial phase `1 * conj(1) = 1`).

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1942--1943. -/
theorem blockOp_two_reviewCZXTensor_conjugation_gauge (a b : Fin 2 → Fin 2) :
    (CZXCompression.reviewCZXTensor.blockOp 2 (a, b)).map (starRingEnd ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * CZXCompression.reviewCZXTensor.blockOp 2 (a, b) * 1 := by
  simp only [MPTensor.blockOp_two_apply, Matrix.map_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  have h1 := reviewCZXTensor_conjugation_gauge (a 0) (b 0)
  have h2 := reviewCZXTensor_conjugation_gauge (a 1) (b 1)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h1 h2
  rw [h1, h2]

/-- The periodic operators of the two-site-blocked CZX tensor are conjugation-invariant at every
length.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1939--1941. -/
theorem mpo_blockOp_two_reviewCZXTensor_map_star (N : ℕ) :
    (mpo (CZXCompression.reviewCZXTensor.blockOp 2) N).map (starRingEnd ℂ) =
      mpo (CZXCompression.reviewCZXTensor.blockOp 2) N := by
  rw [← mpo_map_star]
  congr 1
  funext ⟨a, b⟩
  simpa [mapStar] using blockOp_two_reviewCZXTensor_conjugation_gauge a b

/-- **CZX strict conjugation class before blocking.** By Theorem `prop:conjsym-strict-equiv`
("if" direction), the two-site-blocked CZX tensor is strictly equivalent under conjugation
symmetry to any canonical-form tensor with the bare square-matrix Case I gates
`u₋ = v₋ = diag(-1, 1, 1, 1)` on `Fin 2 × Fin 2` (which match `det u = det v = -1` directly,
without the extra `Equiv.prodComm` reindexing baked into `ConjugationExamples.gateV`, so the
swap sign `-1` cancels on both shifted gates in the even-rank criterion).

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1939--1941, citing
Theorem `prop:conjsym-strict-equiv`. -/
theorem reviewCZXBlockTwo_strictlyEquivalent_conjugation_of_signFlip {D : ℕ}
    {W : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D)}
    (hW : MPTensor.IsMPUCanonicalForm W)
    (SW : TwoSiteStandardFormData W (ConjugationExamples.signFlip (d := 2))
      (ConjugationExamples.signFlip (d := 2))) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
      (CZXCompression.reviewCZXTensor.blockOp 2) W (Equiv.refl _) := by
  have hflipReal : (ConjugationExamples.signFlip (d := 2)).map (starRingEnd ℂ) =
      ConjugationExamples.signFlip (d := 2) := by
    simpa [ConjugationExamples.signGate] using
      ConjugationExamples.map_star_signGate (d := 2) false
  have hflipDet : (ConjugationExamples.signFlip (d := 2)).det = -1 := by
    simpa [ConjugationExamples.signGate] using ConjugationExamples.det_signGate (d := 2) false
  have hsub : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M.submatrix id (Equiv.prodComm (Fin 2) (Fin 2)) =
        M * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix id
          (Equiv.prodComm (Fin 2) (Fin 2)) := by
    intro M
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply]
  refine strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
    (Equiv.refl (Fin 2 → Fin 2))
    (reviewCZXTensorCanonicalFormII.blockOp 2 (by decide)).isMPUCanonicalForm hW
    reviewCZXBlockTwoStandardForm SW even_two even_two
    (Or.inl ⟨czx_gates_real.1, czx_gates_real.2, hflipReal, hflipReal⟩)
    (Equiv.refl (Fin 2 × Fin 2)) ?_ ?_
  · simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
    rw [det_czxGateU, hflipDet]
  · simp only [Equiv.refl_symm, Equiv.refl_trans]
    rw [hsub czxGateV, hsub (ConjugationExamples.signFlip (d := 2)),
      Matrix.det_mul, Matrix.det_mul, det_czxGateV, hflipDet]

/-- The two-site-blocked CZX tensor is strictly equivalent under conjugation symmetry to a
canonical-form tensor realizing the bare square-matrix Case I `det u = det v = -1` gates
`diag(-1, 1, 1, 1)` on `Fin 2 × Fin 2`.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1939--1941. -/
theorem exists_strictlyEquivalent_conjugation_reviewCZXBlockTwo_signFlip :
    ∃ (K : ℕ) (W : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧
        Nonempty (TwoSiteStandardFormData W (ConjugationExamples.signFlip (d := 2))
          (ConjugationExamples.signFlip (d := 2))) ∧
        StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
          (CZXCompression.reviewCZXTensor.blockOp 2) W (Equiv.refl _) := by
  have hflipU : (ConjugationExamples.signFlip (d := 2)).IsUnitaryBetween :=
    (isUnitaryBetween_iff_mem_unitaryGroup _).mpr (by
      simpa [ConjugationExamples.signGate] using
        ConjugationExamples.signGate_mem_unitaryGroup (d := 2) false)
  obtain ⟨K, W, hcf, ⟨SW⟩, _⟩ :=
    exists_isMPUCanonicalForm_twoSiteStandardFormData _ _ hflipU hflipU
  exact ⟨K, W, hcf, ⟨SW⟩, reviewCZXBlockTwo_strictlyEquivalent_conjugation_of_signFlip hcf SW⟩

/-- The two-site block of `identityMPUTensor 2` has standard form with gates `u = v = 1`. -/
private def identityTwoBlockStandardForm :
    TwoSiteStandardFormData ((identityMPUTensor 2).blockOp 2)
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 1 where
  phys_nonempty := inferInstance
  bond_pos := by decide
  left_pos := by decide
  right_pos := by decide
  X₁ p s := if p.1 = s then 1 else 0
  X₂ p t := if p.2 = t then 1 else 0
  u_unitary := (isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)
  v_unitary := (isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)
  v_apply i₁ i₂ s t := by
    simp only [Matrix.one_apply, Prod.mk.injEq, Fin.sum_univ_one]
    by_cases h₁ : i₁ = s <;> by_cases h₂ : i₂ = t <;> simp [h₁, h₂]
  W_apply i j a c := by
    rw [MPTensor.blockOp_two_apply, Matrix.mul_apply]
    simp only [identityMPUTensor, idTensor, Matrix.one_apply, Prod.mk.injEq,
      mul_ite, mul_zero, mul_one, Subsingleton.elim a 0, Subsingleton.elim c 0,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    by_cases h0 : i 0 = j 0 <;> by_cases h1 : i 1 = j 1 <;>
      simp [h0, h1, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **CZX falls into the trivial conjugation class after blocking.** Since CZX and the identity
MPU both belong to Case I with even ranks `ℓ = r = 2`, Corollary `cor:equiv-under-conjugation`
places CZX in the trivial class under conjugation symmetry after blocking.

Source: arXiv:1703.09188, remark after Example `example:czx`, lines 1941--1943. -/
theorem reviewCZXTensor_equivalentUnderSymmetry_conjugation_identity :
    EquivalentUnderSymmetry conjugationSymmetryFamily.at
      CZXCompression.reviewCZXTensor (identityMPUTensor 2) := by
  have hone : IsConjugationCaseI (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 1 := by
    refine ⟨1, 1, one_mem _, one_mem _, transpose_one, transpose_one, ?_, ?_⟩ <;>
      simp [Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  exact equivalentUnderSymmetry_conjugation_of_same_case
    reviewCZXTensorCanonicalFormII (identityMPUTensorCanonicalFormII 2)
    reviewCZXBlockTwoStandardForm identityTwoBlockStandardForm even_two even_two
    (Or.inl ⟨czx_gates_conjugation_caseI.1, hone⟩)

end TimeReversalExamples

end MPOTensor
