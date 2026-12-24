/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.PhysicalSimilarity
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointRotatedMixedPath

/-!
# The mixed operator in the metric of the transfer fixed points

The mixed operator of two matrix product operators acts on the crossing sectors by contracting
the action maps of the two endpoints. Its physical adjoint contracts the conjugate transposes of
these maps, and these are not action maps in the standard inner product of the bond spaces. They
are action maps for the metrics of the transfer fixed points
(`MPSTensor.MPOSymmetry.SliceAction.metricAdjoint`). Hence, with

`S = 1 ⊕ (ρ₀ᵀ ⊗ Λ₁) ⊕ (ρ₁ᵀ ⊗ Λ₀) ⊕ 1`,

`S T♯ = T† S` for the mixed operator `T♯` of the adjoint endpoint operators. Crossing the two
sectors with `R = S^{1/2}` makes the physical adjoint of the mixed operator `R T R⁻¹` equal to
`R T♯ R⁻¹`, which is again a mixed operator acting exactly on the rotated path.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777. The
source crosses the sectors with the identity, for which the adjoint of the mixed operator need
not act on the path; see `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry

variable {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-! ### Block operators on the enlarged alphabet -/

/-- The operator that acts on the two crossing sectors block by block and is the identity on the
two endpoint alphabets. -/
def crossingBlocks
    (K₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ)
    (K₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ) :
    Matrix (JointMixedPhysical d₀ d₁ D₀ D₁) (JointMixedPhysical d₀ d₁ D₀ D₁) ℂ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' K₀₁) 0 0
    (Matrix.fromBlocks (Matrix.blockDiagonal' K₁₀) 0 0 1))

theorem crossingBlocks_mul
    (K₀₁ L₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ)
    (K₁₀ L₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ) :
    crossingBlocks (d₀ := d₀) (d₁ := d₁) K₀₁ K₁₀ * crossingBlocks L₀₁ L₁₀ =
      crossingBlocks (fun x ↦ K₀₁ x * L₀₁ x) (fun x ↦ K₁₀ x * L₁₀ x) := by
  simp only [crossingBlocks, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one, Matrix.blockDiagonal'_mul]

theorem crossingBlocks_conjTranspose
    (K₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ)
    (K₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ) :
    (crossingBlocks (d₀ := d₀) (d₁ := d₁) K₀₁ K₁₀)ᴴ =
      crossingBlocks (fun x ↦ (K₀₁ x)ᴴ) (fun x ↦ (K₁₀ x)ᴴ) := by
  simp only [crossingBlocks, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one, Matrix.blockDiagonal'_conjTranspose]

/-- The block operator in the finite coordinates of the enlarged alphabet. -/
noncomputable def crossingOperator
    (K₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ)
    (K₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ) :
    Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ :=
  (crossingBlocks K₀₁ K₁₀).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

theorem crossingOperator_mul
    (K₀₁ L₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ)
    (K₁₀ L₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ) :
    crossingOperator (d₀ := d₀) (d₁ := d₁) K₀₁ K₁₀ * crossingOperator L₀₁ L₁₀ =
      crossingOperator (fun x ↦ K₀₁ x * L₀₁ x) (fun x ↦ K₁₀ x * L₁₀ x) := by
  rw [crossingOperator, crossingOperator, Matrix.submatrix_mul_equiv, crossingBlocks_mul,
    crossingOperator]

theorem crossingOperator_one :
    crossingOperator (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  have h₁ : Matrix.blockDiagonal' (fun x ↦ (1 : Matrix (Fin (D₀ x) × Fin (D₁ x)) _ ℂ)) = 1 :=
    Matrix.blockDiagonal'_one
  have h₂ : Matrix.blockDiagonal' (fun x ↦ (1 : Matrix (Fin (D₁ x) × Fin (D₀ x)) _ ℂ)) = 1 :=
    Matrix.blockDiagonal'_one
  ext p q
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
  simp only [crossingOperator, crossingBlocks, h₁, h₂, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases p with p | p | p | p <;> rcases q with q | q | q | q <;> simp [Matrix.one_apply]

/-- Invertible blocks give a crossing metric. -/
theorem isCrossingMetric_crossingOperator
    {K₀₁ : ∀ x, Matrix (Fin (D₀ x) × Fin (D₁ x)) (Fin (D₀ x) × Fin (D₁ x)) ℂ}
    {K₁₀ : ∀ x, Matrix (Fin (D₁ x) × Fin (D₀ x)) (Fin (D₁ x) × Fin (D₀ x)) ℂ}
    (h₀₁ : ∀ x, IsUnit (K₀₁ x)) (h₁₀ : ∀ x, IsUnit (K₁₀ x)) :
    IsCrossingMetric (crossingOperator (d₀ := d₀) (d₁ := d₁) K₀₁ K₁₀) where
  isUnit := by
    choose u hu using h₀₁
    choose v hv using h₁₀
    refine IsUnit.of_mul_eq_one (b := crossingOperator
      (fun x ↦ ((u x)⁻¹ : (Matrix _ _ ℂ)ˣ)) (fun x ↦ ((v x)⁻¹ : (Matrix _ _ ℂ)ˣ))) ?_
    rw [crossingOperator_mul]
    simp only [← hu, ← hv, Units.mul_inv, crossingOperator_one]
  sector p q h := by
    obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
    obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
    simp only [physSector, Equiv.symm_apply_apply] at h
    simp only [crossingOperator, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases p with p | p | p | p <;> rcases q with q | q | q | q <;>
      first | rfl | exact (h rfl).elim
  endpoint b p q h := by
    obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
    obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
    simp only [physSector, Equiv.symm_apply_apply] at h
    simp only [crossingOperator, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases q with q | q | q | q <;> cases b <;>
      simp only [jointSector, JointSector.diag, reduceCtorEq] at h <;>
      rcases p with p | p | p | p <;>
      simp [crossingBlocks, Matrix.one_apply]

/-! ### The slices of the mixed operator -/

/-- The contraction of synthesis slices of one endpoint with analysis slices of the other. -/
def crossingSlice {E E' : Fin s → ℕ}
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (E x)) (Fin (E y)) ℂ)
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (E' y)) (Fin (E' x)) ℂ) :
    Matrix ((x : Fin s) × (Fin (E x) × Fin (E' x))) ((x : Fin s) × (Fin (E x) × Fin (E' x))) ℂ :=
  fun p q ↦ ∑ μ, ((W q.1 p.1 μ)ᵀ ⊗ₖ V q.1 p.1 μ) p.2 q.2

/-- **The metric identity on a crossing sector.** Contracting the metric adjoints of the slices
is the conjugate transpose of the contraction, conjugated by `ρᵀ ⊗ Λ`. -/
theorem blockDiagonal'_mul_crossingSlice {E E' : Fin s → ℕ}
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (E x)) (Fin (E y)) ℂ)
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (E' y)) (Fin (E' x)) ℂ)
    {ρ : ∀ x, Matrix (Fin (E x)) (Fin (E x)) ℂ} {Λ : ∀ x, Matrix (Fin (E' x)) (Fin (E' x)) ℂ}
    (hρ : ∀ x, (ρ x)⁻¹ * ρ x = 1) (hΛ : ∀ x, Λ x * (Λ x)⁻¹ = 1) :
    Matrix.blockDiagonal' (fun x ↦ (ρ x)ᵀ ⊗ₖ Λ x) *
        crossingSlice (M := fun y x ↦ M x y) (fun y x μ ↦ ρ y * (W x y μ)ᴴ * (ρ x)⁻¹)
          (fun y x μ ↦ (Λ x)⁻¹ * (V x y μ)ᴴ * Λ y) =
      (crossingSlice W V)ᴴ * Matrix.blockDiagonal' (fun x ↦ (ρ x)ᵀ ⊗ₖ Λ x) := by
  have hl (K : ∀ x, Matrix (Fin (E x) × Fin (E' x)) (Fin (E x) × Fin (E' x)) ℂ)
      (Z : Matrix ((x : Fin s) × (Fin (E x) × Fin (E' x)))
        ((x : Fin s) × (Fin (E x) × Fin (E' x))) ℂ) (y x : Fin s) (i j) :
      (Matrix.blockDiagonal' K * Z) ⟨y, i⟩ ⟨x, j⟩ =
        (K y * Z.submatrix (Sigma.mk y) (Sigma.mk x)) i j := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
      fun z _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hz.symm, zero_mul]]
    simp only [Matrix.blockDiagonal'_apply_eq]
    rfl
  have hr (K : ∀ x, Matrix (Fin (E x) × Fin (E' x)) (Fin (E x) × Fin (E' x)) ℂ)
      (Z : Matrix ((x : Fin s) × (Fin (E x) × Fin (E' x)))
        ((x : Fin s) × (Fin (E x) × Fin (E' x))) ℂ) (y x : Fin s) (i j) :
      (Z * Matrix.blockDiagonal' K) ⟨y, i⟩ ⟨x, j⟩ =
        (Z.submatrix (Sigma.mk y) (Sigma.mk x) * K x) i j := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      fun z _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hz, mul_zero]]
    simp only [Matrix.blockDiagonal'_apply_eq]
    rfl
  ext ⟨y, i⟩ ⟨x, j⟩
  rw [hl, hr]
  refine congrFun (congrFun ?_ i) j
  have h₁ : (crossingSlice (M := fun y x ↦ M x y) (fun y x μ ↦ ρ y * (W x y μ)ᴴ * (ρ x)⁻¹)
      (fun y x μ ↦ (Λ x)⁻¹ * (V x y μ)ᴴ * Λ y)).submatrix (Sigma.mk y) (Sigma.mk x) =
      ∑ μ, (ρ x * (W y x μ)ᴴ * (ρ y)⁻¹)ᵀ ⊗ₖ ((Λ y)⁻¹ * (V y x μ)ᴴ * Λ x) := by
    ext i j
    rw [Matrix.sum_apply]; rfl
  have h₂ : ((crossingSlice W V)ᴴ).submatrix (Sigma.mk y) (Sigma.mk x) =
      ∑ μ, ((W y x μ)ᴴ)ᵀ ⊗ₖ (V y x μ)ᴴ := by
    ext i j
    rw [Matrix.sum_apply]
    change star (∑ μ : Fin (M y x), ((W y x μ)ᵀ ⊗ₖ V y x μ) j i) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Matrix.kroneckerMap_apply]
  rw [h₁, h₂, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul,
    ← Matrix.transpose_mul, Matrix.mul_assoc (ρ x * _), hρ, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hΛ, Matrix.one_mul]

variable (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
  (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
  (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
  (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
  (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)

/-- The slice of the mixed operator at two values of the direct-sum operator bond. -/
def mixedSlice : Fin χ₀ ⊕ Fin χ₁ → Fin χ₀ ⊕ Fin χ₁ →
    Matrix (JointMixedPhysical d₀ d₁ D₀ D₁) (JointMixedPhysical d₀ d₁ D₀ D₁) ℂ
  | .inl β, .inl α => Matrix.fromBlocks (MPOTensor.physicalSlice T₀ β α) 0 0 0
  | .inl β, .inr α => Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks
      (crossingSlice (fun x y μ ↦ synthesisSlice W₀ x y μ β)
        (fun x y μ ↦ analysisSlice V₁ x y μ α)) 0 0 0)
  | .inr β, .inl α => Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks
      (crossingSlice (fun x y μ ↦ synthesisSlice W₁ x y μ β)
        (fun x y μ ↦ analysisSlice V₀ x y μ α)) 0 0 0))
  | .inr β, .inr α => Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 0
      (MPOTensor.physicalSlice T₁ β α)))

theorem physicalSlice_jointMixedMPO (β α : Fin (χ₀ + χ₁)) :
    MPOTensor.physicalSlice (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) β α =
      (mixedSlice T₀ T₁ V₀ V₁ W₀ W₁ (finSumFinEquiv.symm β) (finSumFinEquiv.symm α)).submatrix
        (Fintype.equivFin _).symm (Fintype.equivFin _).symm := by
  ext p q
  change jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ _ _ (finSumFinEquiv.symm β)
    (finSumFinEquiv.symm α) = mixedSlice T₀ T₁ V₀ V₁ W₀ W₁ _ _ _ _
  generalize (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm p = p
  generalize (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm q = q
  generalize finSumFinEquiv.symm β = β
  generalize finSumFinEquiv.symm α = α
  rcases α with α | α <;> rcases β with β | β <;> rcases p with p | p | p | p <;>
    rcases q with q | q | q | q <;> rfl

/-- **The metric identity for the mixed operator**: `S T♯ = T† S`, where `T♯` is the mixed operator
of the adjoint endpoint operators with the metric adjoint action maps and
`S = 1 ⊕ (ρ₀ᵀ ⊗ Λ₁) ⊕ (ρ₁ᵀ ⊗ Λ₀) ⊕ 1`. -/
theorem crossingOperator_mul_physicalSlice_metricAdjoint
    {ρ₀ Λ₀ : ∀ x, Matrix (Fin (D₀ x)) (Fin (D₀ x)) ℂ}
    {ρ₁ Λ₁ : ∀ x, Matrix (Fin (D₁ x)) (Fin (D₁ x)) ℂ}
    (hρ₀ : ∀ x, (ρ₀ x)⁻¹ * ρ₀ x = 1) (hΛ₀ : ∀ x, Λ₀ x * (Λ₀ x)⁻¹ = 1)
    (hρ₁ : ∀ x, (ρ₁ x)⁻¹ * ρ₁ x = 1) (hΛ₁ : ∀ x, Λ₁ x * (Λ₁ x)⁻¹ = 1) (β α : Fin (χ₀ + χ₁)) :
    crossingOperator (fun x ↦ (ρ₀ x)ᵀ ⊗ₖ Λ₁ x) (fun x ↦ (ρ₁ x)ᵀ ⊗ₖ Λ₀ x) *
        MPOTensor.physicalSlice (jointMixedMPO (M := fun y x ↦ M x y)
          (MPOTensor.physicalAdjointTensor T₀) (MPOTensor.physicalAdjointTensor T₁)
          (ofAnalysisSlice fun y x μ β ↦ (Λ₀ x)⁻¹ * (analysisSlice V₀ x y μ β)ᴴ * Λ₀ y)
          (ofAnalysisSlice fun y x μ β ↦ (Λ₁ x)⁻¹ * (analysisSlice V₁ x y μ β)ᴴ * Λ₁ y)
          (ofSynthesisSlice fun y x μ β ↦ ρ₀ y * (synthesisSlice W₀ x y μ β)ᴴ * (ρ₀ x)⁻¹)
          (ofSynthesisSlice fun y x μ β ↦ ρ₁ y * (synthesisSlice W₁ x y μ β)ᴴ * (ρ₁ x)⁻¹)) β α =
      (MPOTensor.physicalSlice (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) β α)ᴴ *
        crossingOperator (fun x ↦ (ρ₀ x)ᵀ ⊗ₖ Λ₁ x) (fun x ↦ (ρ₁ x)ᵀ ⊗ₖ Λ₀ x) := by
  rw [physicalSlice_jointMixedMPO, physicalSlice_jointMixedMPO, crossingOperator,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  generalize finSumFinEquiv.symm β = β
  generalize finSumFinEquiv.symm α = α
  rcases β with β | β <;> rcases α with α | α <;>
    simp only [mixedSlice, crossingBlocks, synthesisSlice_ofSynthesisSlice,
      analysisSlice_ofAnalysisSlice, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one,
      MPOTensor.physicalSlice_physicalAdjointTensor,
      blockDiagonal'_mul_crossingSlice _ _ hρ₀ hΛ₁, blockDiagonal'_mul_crossingSlice _ _ hρ₁ hΛ₀]

end MPSTensor.MPOSymmetry
