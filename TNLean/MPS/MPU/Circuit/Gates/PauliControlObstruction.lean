/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.SpinCover.Basic
public import QICLean.Algebra.OperatorSchmidt.Basic
public import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TNLean.Algebra.QubitBasics

/-!
# A controlled Pauli unitary whose coefficient space contains no unitary

Let `nⱼ` be the eight rational unit vectors obtained by dividing the rows of
`coordinateInt` by fifteen. The operator `witness` acts on a target qubit and
three control qubits, with block `nⱼ · σ` at control label `j`. Each block is
Hermitian and squares to the identity, so the full operator is unitary.

The three right coefficients in `witness_eq_sum_pauli_kronecker` span the space
of diagonal matrices with entries `v · nⱼ`, where `v` ranges over `ℂ³`.
This space has dimension three and contains no unitary matrix. Indeed, unit
modulus of its first six entries would force the three coordinates of `v`
to be nonzero and pairwise orthogonal in the real plane `ℂ`, which is impossible.

This is the rational controlled Pauli construction in Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. The right Schmidt space at the first
cut contains no unitary, and an explicit open-boundary presentation has bond dimensions three, three
and two.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker
noncomputable section
namespace MPUPauliControl

/-- The eight rational Pauli axes, multiplied by fifteen. They are the three coordinate
axes and `(3/5, 4/5, 0)`, followed by their images under the reflection
`O = I - (2/3)J`. Source: Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
def coordinateInt : Fin 8 → Fin 3 → ℤ :=
  ![![15, 0, 0], ![0, 15, 0], ![0, 0, 15], ![9, 12, 0],
    ![5, -10, -10], ![-10, 5, -10], ![-10, -10, 5], ![-5, -2, -14]]

/-- The eight complex coordinates `v · nⱼ` of a linear combination of the right coefficients. -/
def controlLinearCombination (v : Fin 3 → ℂ) (j : Fin 8) : ℂ :=
  ∑ k, ((coordinateInt j k : ℂ) / 15) * v k

/-- The squared modulus of a coordinate is a quadratic form in the coefficients. -/
private theorem normSq_controlLinearCombination (v : Fin 3 → ℂ) (j : Fin 8) :
    225 * Complex.normSq (controlLinearCombination v j) =
      (coordinateInt j 0 : ℝ) ^ 2 * Complex.normSq (v 0) +
        (coordinateInt j 1 : ℝ) ^ 2 * Complex.normSq (v 1) +
        (coordinateInt j 2 : ℝ) ^ 2 * Complex.normSq (v 2) +
        2 * (coordinateInt j 0 * coordinateInt j 1 *
              ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
            coordinateInt j 0 * coordinateInt j 2 *
              ((v 0).re * (v 2).re + (v 0).im * (v 2).im) +
            coordinateInt j 1 * coordinateInt j 2 *
              ((v 1).re * (v 2).re + (v 1).im * (v 2).im)) := by
  have h : controlLinearCombination v j =
      (1 / 15 : ℝ) * ((coordinateInt j 0 : ℝ) * v 0 + (coordinateInt j 1 : ℝ) * v 1 +
        (coordinateInt j 2 : ℝ) * v 2) := by
    rw [controlLinearCombination, Fin.sum_univ_three]
    push_cast
    ring
  rw [h, Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

/-- No complex linear combination of the three coordinate functions has unit modulus
at every control label. Source: the rank-three obstruction in Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem not_forall_normSq_controlLinearCombination (v : Fin 3 → ℂ) :
    ¬ ∀ j, Complex.normSq (controlLinearCombination v j) = 1 := by
  intro hv
  have h (j : Fin 8) := normSq_controlLinearCombination v j
  simp only [hv, mul_one] at h
  have h₀ : Complex.normSq (v 0) = 1 := by
    have := h 0
    simp [coordinateInt] at this
    linarith only [this]
  have h₁ : Complex.normSq (v 1) = 1 := by
    have := h 1
    simp [coordinateInt] at this
    linarith only [this]
  have h₂ : Complex.normSq (v 2) = 1 := by
    have := h 2
    simp [coordinateInt] at this
    linarith only [this]
  have row (j : Fin 8) (a b c : ℤ) (ha : coordinateInt j 0 = a) (hb : coordinateInt j 1 = b)
      (hc : coordinateInt j 2 = c) := by simpa only [ha, hb, hc, h₀, h₁, h₂, mul_one] using h j
  have h₃ := row 3 9 12 0 rfl rfl rfl
  have h₄ := row 4 5 (-10) (-10) rfl rfl rfl
  have h₅ := row 5 (-10) 5 (-10) rfl rfl rfl
  norm_num at h₃ h₄ h₅
  have h₀₁ : (v 0).re * (v 1).re + (v 0).im * (v 1).im = 0 := by
    linarith only [h₃]
  have h₀₂ : (v 0).re * (v 2).re + (v 0).im * (v 2).im = 0 := by
    linarith only [h₄, h₅, h₀₁]
  have h₁₂ : (v 1).re * (v 2).re + (v 1).im * (v 2).im = 0 := by
    linarith only [h₄, h₅, h₀₁]
  clear h hv h₃ h₄ h₅
  have hz : ∀ i, v i ≠ 0 := fun i hi =>
    match i, hi with
    | 0, hi => by rw [hi, map_zero] at h₀; exact zero_ne_one h₀
    | 1, hi => by rw [hi, map_zero] at h₁; exact zero_ne_one h₁
    | 2, hi => by rw [hi, map_zero] at h₂; exact zero_ne_one h₂
  have hin (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have ho : Pairwise (fun i j : Fin 3 => inner ℝ (v i) (v j) = 0) := by
    intro i j hij
    rw [hin]
    match i, j, hij with
    | 0, 0, hij | 1, 1, hij | 2, 2, hij => exact absurd rfl hij
    | 0, 1, _ => exact h₀₁
    | 0, 2, _ => exact h₀₂
    | 1, 2, _ => exact h₁₂
    | 1, 0, _ => linarith only [h₀₁]
    | 2, 0, _ => linarith only [h₀₂]
    | 2, 1, _ => linarith only [h₁₂]
  have hdim :=
    (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) hz ho).fintype_card_le_finrank
  norm_num [Complex.finrank_real_complex] at hdim

/-- The diagonal operator whose entries are `v · nⱼ`. -/
def controlDiagonal (v : Fin 3 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (controlLinearCombination v)

/-- Every operator in this three-parameter diagonal family fails to be unitary. -/
theorem controlDiagonal_not_mem_unitaryGroup (v : Fin 3 → ℂ) :
    controlDiagonal v ∉ Matrix.unitaryGroup (Fin 8) ℂ := by
  intro hu
  apply not_forall_normSq_controlLinearCombination v
  intro j
  have h := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℂ => A j j) hu.2
  simp only [Matrix.star_eq_conjTranspose, controlDiagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
  change controlLinearCombination v j *
    (starRingEnd ℂ) (controlLinearCombination v j) = 1 at h
  rw [Complex.mul_conj] at h
  exact_mod_cast h

/-- The Pauli operator with a real coefficient vector. -/
def pauliCombination (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, (v k : ℂ) • SpinCover.pauli k

private theorem pauliCombination_eq (v : Fin 3 → ℝ) :
    pauliCombination v =
      !![(v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, -(v 2 : ℂ)] := by
  rw [pauliCombination, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- A real Pauli combination squares to its squared Euclidean length times the identity. -/
theorem pauliCombination_mul_self (v : Fin 3 → ℝ) :
    pauliCombination v * pauliCombination v =
      ((∑ k, v k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliCombination_eq, Matrix.mul_fin_two, Matrix.one_fin_two, Matrix.smul_of,
    Fin.sum_univ_three]
  simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_one, mul_zero]
  push_cast
  have h₀₀ : (v 2 * v 2 + (v 0 - v 1 * Complex.I) * (v 0 + v 1 * Complex.I) : ℂ) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by linear_combination -(v 1 : ℂ) ^ 2 * Complex.I_sq
  have h₀₁ : (v 2 * (v 0 - v 1 * Complex.I) + (v 0 - v 1 * Complex.I) * -v 2 : ℂ) = 0 := by ring
  have h₁₀ : ((v 0 + v 1 * Complex.I) * v 2 + -v 2 * (v 0 + v 1 * Complex.I) : ℂ) = 0 := by ring
  have h₁₁ : ((v 0 + v 1 * Complex.I) * (v 0 - v 1 * Complex.I) + -v 2 * -v 2 : ℂ) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by linear_combination -(v 1 : ℂ) ^ 2 * Complex.I_sq
  rw [h₀₀, h₀₁, h₁₀, h₁₁]

/-- Every real Pauli combination is Hermitian. -/
theorem pauliCombination_conjTranspose (v : Fin 3 → ℝ) :
    (pauliCombination v).conjTranspose = pauliCombination v := by
  rw [pauliCombination_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Each integer coordinate row has squared Euclidean length `15²`. -/
theorem coordinateInt_sum_sq (j : Fin 8) : ∑ k, coordinateInt j k ^ 2 = 225 := by
  revert j
  decide

/-- The one-qubit Hermitian block selected by a control label. -/
def oneSite (j : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliCombination (fun k => (coordinateInt j k : ℝ) / 15)

/-- Each of the eight selected Pauli blocks is unitary. -/
theorem oneSite_mem_unitaryGroup (j : Fin 8) :
    oneSite j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    oneSite, pauliCombination_conjTranspose, pauliCombination_mul_self]
  have h : ∑ k, (coordinateInt j k : ℝ) ^ 2 = 225 := by
    exact_mod_cast coordinateInt_sum_sq j
  have hn : ∑ k, ((coordinateInt j k : ℝ) / 15) ^ 2 = 1 := by
    rw [show (∑ k, ((coordinateInt j k : ℝ) / 15) ^ 2) =
      (∑ k, (coordinateInt j k : ℝ) ^ 2) / 15 ^ 2 by
      simp only [div_pow, Finset.sum_div]]
    rw [h]
    norm_num
  rw [hn]
  norm_num

/-- The controlled Pauli operator on one target qubit and three control qubits. -/
def witness : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ :=
  Matrix.blockDiagonal oneSite

/-- The sixteen-dimensional controlled Pauli witness is unitary. The proof uses its
eight two-dimensional blocks, without expanding the full matrix product. -/
theorem witness_mem_unitaryGroup : witness ∈ Matrix.unitaryGroup (Fin 2 × Fin 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, witness,
    Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have h : (fun j => oneSite j * (oneSite j).conjTranspose) = 1 := by
    funext j
    exact (oneSite_mem_unitaryGroup j).2
  rw [h, Matrix.blockDiagonal_one]

/-- The complex linear map from coefficient vectors to diagonal control operators. -/
def controlCoefficientMap : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ where
  toFun := controlDiagonal
  map_add' v w := by
    ext i j
    by_cases hij : i = j <;>
      simp [controlDiagonal, hij, controlLinearCombination,
        mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i j
    simp [controlDiagonal, Matrix.diagonal_apply, controlLinearCombination, Finset.mul_sum,
      mul_left_comm]

/-- The right coefficient space in the displayed Pauli tensor expansion. -/
def controlCoefficientSpace : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ) :=
  LinearMap.range controlCoefficientMap

/-- The right coefficient space contains no unitary operator. Source: the rank-three
obstruction in Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem controlCoefficientSpace_not_mem_unitaryGroup
    {A : Matrix (Fin 8) (Fin 8) ℂ} (hA : A ∈ controlCoefficientSpace) :
    A ∉ Matrix.unitaryGroup (Fin 8) ℂ := by
  obtain ⟨v, rfl⟩ := hA
  exact controlDiagonal_not_mem_unitaryGroup v

/-- The first three diagonal entries recover the three coefficient coordinates. -/
theorem controlCoefficientMap_injective : Function.Injective controlCoefficientMap := by
  intro v w hvw
  change controlDiagonal v = controlDiagonal w at hvw
  have h₀ := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℂ => A 0 0) hvw
  have h₁ := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℂ => A 1 1) hvw
  have h₂ := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℂ => A 2 2) hvw
  norm_num [controlDiagonal, controlLinearCombination, coordinateInt,
    Fin.sum_univ_three] at h₀ h₁ h₂
  funext i
  fin_cases i <;> assumption

/-- The right coefficient space has complex dimension three. -/
theorem finrank_controlCoefficientSpace : Module.finrank ℂ controlCoefficientSpace = 3 := by
  rw [controlCoefficientSpace, LinearMap.finrank_range_of_inj controlCoefficientMap_injective]
  simp

/-- The diagonal control coefficient paired with one Pauli matrix. -/
def coefficient (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (fun j => (coordinateInt j k : ℂ) / 15)

/-- The coefficient map is the linear combination of the three displayed diagonal coefficients. -/
theorem controlCoefficientMap_apply (v : Fin 3 → ℂ) :
    controlCoefficientMap v = ∑ k, v k • coefficient k := by
  ext i j
  by_cases hij : i = j <;>
    simp [controlCoefficientMap, controlDiagonal, coefficient, hij,
      controlLinearCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The controlled Pauli witness has a three-term tensor expansion. Source: the
first-cut expansion in Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem witness_eq_sum_pauli_kronecker :
    witness = ∑ k, SpinCover.pauli k ⊗ₖ coefficient k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hab : a = b
  · subst b
    simp [witness, Matrix.blockDiagonal_apply, oneSite, pauliCombination, coefficient,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      mul_comm]
  · simp [witness, Matrix.blockDiagonal_apply, hab, coefficient,
      Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- The three right coefficients in the Pauli expansion are linearly independent. -/
theorem coefficient_linearIndependent : LinearIndependent ℂ coefficient := by
  rw [Fintype.linearIndependent_iff]
  intro v hv k
  have h : controlCoefficientMap v = controlCoefficientMap 0 := by
    simpa only [controlCoefficientMap_apply, map_zero] using hv
  exact congrFun (controlCoefficientMap_injective h) k

/-- Each right coefficient belongs to the specified coefficient space. -/
theorem coefficient_mem_controlCoefficientSpace (k : Fin 3) :
    coefficient k ∈ controlCoefficientSpace := by
  refine ⟨Pi.single k 1, ?_⟩
  simp [controlCoefficientMap_apply]

/-- The specified coefficient space is exactly the span of the three right coefficients. -/
theorem controlCoefficientSpace_eq_span :
    controlCoefficientSpace = Submodule.span ℂ (Set.range coefficient) := by
  apply le_antisymm
  · rintro A ⟨v, rfl⟩
    rw [controlCoefficientMap_apply]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro A ⟨k, rfl⟩
    exact coefficient_mem_controlCoefficientSpace k

/-- The first-cut right Schmidt space of the controlled Pauli witness is
the three-dimensional control coefficient space. See Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem operatorBlockSpan_witness :
    Matrix.operatorBlockSpan witness = controlCoefficientSpace := by
  have hblock (i j : Fin 2) :
      Matrix.operatorBlock witness i j = ∑ k, SpinCover.pauli k i j • coefficient k := by
    ext a b
    simp [witness_eq_sum_pauli_kronecker, Matrix.operatorBlock, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change Matrix.operatorBlock witness i j ∈ controlCoefficientSpace
    rw [hblock]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (coefficient_mem_controlCoefficientSpace k)
  · rw [controlCoefficientSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hmem (i j : Fin 2) :
        Matrix.operatorBlock witness i j ∈ Matrix.operatorBlockSpan witness :=
      Submodule.subset_span ⟨(i, j), rfl⟩
    have h01 : Matrix.operatorBlock witness 0 1 =
        coefficient 0 + (-Complex.I) • coefficient 1 := by
      rw [hblock]
      simp [Fin.sum_univ_three]
    have h10 : Matrix.operatorBlock witness 1 0 =
        coefficient 0 + Complex.I • coefficient 1 := by
      rw [hblock]
      simp [Fin.sum_univ_three]
    fin_cases k
    · have h := Submodule.smul_mem (Matrix.operatorBlockSpan witness) (1 / 2 : ℂ)
        (Submodule.add_mem _ (hmem 0 1) (hmem 1 0))
      rw [h01, h10, add_add_add_comm, ← add_smul, neg_add_cancel, zero_smul, add_zero,
        ← two_smul ℂ, smul_smul] at h
      norm_num at h
      exact h
    · have h := Submodule.smul_mem (Matrix.operatorBlockSpan witness) (Complex.I / 2)
        (Submodule.sub_mem _ (hmem 0 1) (hmem 1 0))
      rw [h01, h10, add_sub_add_left_eq_sub, ← sub_smul, smul_smul] at h
      have hscalar : Complex.I / 2 * (-Complex.I - Complex.I) = 1 := by
        linear_combination -Complex.I_sq
      rwa [hscalar, one_smul] at h
    · simpa [hblock, Fin.sum_univ_three] using hmem 0 0

/-- The controlled Pauli witness has Schmidt rank three across its first cut. -/
theorem operatorSchmidtRank_witness : Matrix.operatorSchmidtRank witness = 3 := by
  rw [Matrix.operatorSchmidtRank_eq_finrank_operatorBlockSpan, operatorBlockSpan_witness,
    finrank_controlCoefficientSpace]

/-- The three control bits in most-significant-bit order. -/
def controlWordIndex (a b c : Fin 2) : Fin 8 :=
  ⟨4 * a.val + 2 * b.val + c.val, by omega⟩

private def twoBits (b c : Fin 2) : Fin 8 := controlWordIndex 0 b c

private def firstControl (a : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  if a = 0 then 1 else 1 - (2 / 3 : ℂ) • Matrix.of (fun _ _ ↦ 1)

private def preparation (b c : Fin 2) (k : Fin 3) : ℂ :=
  (coordinateInt (twoBits b c) k : ℂ) / 15

private theorem firstControl_mulVec (a b c : Fin 2) (k : Fin 3) :
    (firstControl a *ᵥ preparation b c) k =
      (coordinateInt (controlWordIndex a b c) k : ℂ) / 15 := by
  by_cases ha : a = 0
  · subst ha
    rw [firstControl, ite_eq_left rfl, Matrix.one_mulVec]
    rfl
  have ha₁ : a = 1 := Fin.eq_one_of_ne_zero a ha
  subst ha₁
  have h : (3 : ℂ) * coordinateInt (controlWordIndex 1 b c) k =
      3 * coordinateInt (twoBits b c) k - 2 * (coordinateInt (twoBits b c) 0 +
        coordinateInt (twoBits b c) 1 + coordinateInt (twoBits b c) 2) := by
    exact_mod_cast (show ∀ (b c : Fin 2) (k : Fin 3),
      3 * coordinateInt (controlWordIndex 1 b c) k =
        3 * coordinateInt (twoBits b c) k - 2 * (coordinateInt (twoBits b c) 0 +
          coordinateInt (twoBits b c) 1 + coordinateInt (twoBits b c) 2) by decide) b c k
  have hone : ((Matrix.of fun _ _ ↦ 1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ preparation b c) k =
      preparation b c 0 + preparation b c 1 + preparation b c 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [firstControl, ite_eq_right ha, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, hone, smul_eq_mul]
  simp only [preparation]
  linear_combination -h / 45

private def leftLetter (s : Fin 4) : Matrix (Fin 1) (Fin 3) ℂ :=
  fun _ k ↦ SpinCover.pauli k (Fin.twoProdEquiv.symm s).1 (Fin.twoProdEquiv.symm s).2

private def firstControlLetter (s : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  if (Fin.twoProdEquiv.symm s).1 = (Fin.twoProdEquiv.symm s).2 then firstControl
      (Fin.twoProdEquiv.symm s).1 else 0

private def secondControlLetter (s : Fin 4) : Matrix (Fin 3) (Fin 2) ℂ :=
  fun k c ↦
    if (Fin.twoProdEquiv.symm s).1 = (Fin.twoProdEquiv.symm s).2 then preparation
        (Fin.twoProdEquiv.symm s).1 c k else 0

private def lastControlLetter (s : Fin 4) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun c _ ↦ if (Fin.twoProdEquiv.symm s).1 = (Fin.twoProdEquiv.symm s).2 ∧ c =
      (Fin.twoProdEquiv.symm s).1 then 1 else 0

private def witnessOBC : OBCChainTensor 4 3 4 where
  bondDim := ![1, 3, 3, 2, 1]
  bondDim_le := by intro k; fin_cases k <;> decide
  left_dim := rfl
  right_dim := rfl
  tensor := Fin.cases leftLetter (Fin.cases firstControlLetter
    (Fin.cases secondControlLetter (Fin.cases lastControlLetter (fun k ↦ nomatch k))))

private theorem witnessOBC_coeff_eq_ordered_mul (s : Fin 4 → Fin 4) :
    witnessOBC.coeff s =
      (leftLetter (s 0) * firstControlLetter (s 1) *
        secondControlLetter (s 2) * lastControlLetter (s 3)) 0 0 := by
  simp only [OBCChainTensor.coeff, OBCChainTensor.eval,
    OBCChainTensor.siteTensor, Kraus.Chain.eval, witnessOBC, Matrix.mul_assoc]
  change (leftLetter (s 0) * (firstControlLetter (s 1) *
      (secondControlLetter (s 2) *
        (lastControlLetter (s 3) * (1 : Matrix (Fin 1) (Fin 1) ℂ))))) 0 0 = _
  rw [Matrix.mul_one]

private theorem controlWordIndex_eq_iff (a a' b b' c c' : Fin 2) :
    controlWordIndex a b c = controlWordIndex a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [controlWordIndex] at this
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem witnessOBC_coeff_eq_witness (x y : Fin 4 → Fin 2) :
    witnessOBC.coeff (fun i ↦ finProdFinEquiv (m := 2) (n := 2) (x i, y i)) =
      witness (x 0, controlWordIndex (x 1) (x 2) (x 3))
        (y 0, controlWordIndex (y 1) (y 2) (y 3)) := by
  rw [witnessOBC_coeff_eq_ordered_mul, witness_eq_sum_pauli_kronecker]
  by_cases h : x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3
  · rcases h with ⟨h₁, h₂, h₃⟩
    have htail :
        secondControlLetter (finProdFinEquiv (m := 2) (n := 2) (x 2, y 2)) *
          lastControlLetter (finProdFinEquiv (m := 2) (n := 2) (x 3, y 3)) =
        Matrix.of (fun k (_ : Fin 1) ↦ preparation (y 2) (y 3) k) := by
      ext k j
      simp [Matrix.mul_apply, secondControlLetter, lastControlLetter, Fin.twoProdEquiv.symm, h₂, h₃,
        mul_ite, mul_zero, mul_one]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, htail]
    simp only [leftLetter, firstControlLetter, Fin.twoProdEquiv.symm, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, coefficient,
      Matrix.diagonal_apply, h₁, h₂, h₃, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simpa [Matrix.mulVec, dotProduct] using firstControl_mulVec (y 1) (y 2) (y 3) k
  · have hctrl := mt (controlWordIndex_eq_iff _ _ _ _ _ _).mp h
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, coefficient, Matrix.diagonal_apply,
      hctrl, ite_false, mul_zero, Finset.sum_const_zero]
    rw [not_and_or] at h
    rcases h with h₁ | h₂₃
    · simp [firstControlLetter, Fin.twoProdEquiv.symm, h₁]
    · rw [not_and_or] at h₂₃
      rcases h₂₃ with h₂ | h₃
      · have hz : secondControlLetter (finProdFinEquiv (m := 2) (n := 2) (x 2, y 2)) = 0 := by
          ext k c
          simp [secondControlLetter, Fin.twoProdEquiv.symm, h₂]
        simp [hz]
      · have hz : lastControlLetter (finProdFinEquiv (m := 2) (n := 2) (x 3, y 3)) = 0 := by
          ext k c
          simp [lastControlLetter, Fin.twoProdEquiv.symm, h₃]
        simp [hz]


/-- The controlled Pauli witness has an open-boundary representation with
successive internal bond dimensions three, three and two. The factorization
of the control vectors is the one in Section 2 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem exists_witness_openBoundary :
    ∃ A : OBCChainTensor 4 3 4,
      A.bondDim 1 = 3 ∧ A.bondDim 2 = 3 ∧ A.bondDim 3 = 2 ∧
      ∀ x y : Fin 4 → Fin 2,
        A.coeff (fun i ↦ finProdFinEquiv (m := 2) (n := 2) (x i, y i)) =
          witness (x 0, controlWordIndex (x 1) (x 2) (x 3))
            (y 0, controlWordIndex (y 1) (y 2) (y 3)) :=
  ⟨witnessOBC, rfl, rfl, rfl, witnessOBC_coeff_eq_witness⟩

end MPUPauliControl
