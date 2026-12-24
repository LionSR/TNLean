/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.TransferMetric
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedParentCommutation
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointRotatedMixedPathGap
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.MetricMixedMPO

/-!
# The symmetric gapped path between two block-injective tensors

Two block-injective tensors `A₀`, `A₁` with symmetry operators `O₀ a`, `O₁ a` of one fusion ring,
the same transitions and the same action associators are connected by a continuous path of two-site
parent interactions with a uniform gap, whose ground space is spanned by one matrix product state
per block, and which commutes with a common family of matrix product operators obeying the fusion
rules.

The enlarged tensor and the mixed operator are those of the source, except that the two crossing
sectors are multiplied by `R = S^{1/2}`, where `S = 1 ⊕ (ρ₀ᵀ ⊗ Λ₁) ⊕ (ρ₁ᵀ ⊗ Λ₀) ⊕ 1` is built from
the transfer eigenvectors of the endpoints. The proof has three steps.

* The multiplication by `R` acts on one site and is the identity on the endpoint alphabets, so
  action, fusion, spanning and gap are inherited from the path with `R = 1`.
* The physical adjoint of `R T R⁻¹` is `R T♯ R⁻¹`, where `T♯` is the mixed operator of the adjoint
  endpoint operators; hence it acts exactly on the same path.
* A two-site space that is invariant under an operator and its adjoint has a projection commuting
  with the operator, so the parent interaction commutes with every boundary operator.

**Local fix (crossing metric):** with `R = 1`, as printed, the parent interaction need not commute
with the mixed operator, already for unitary on-site endpoint symmetries. The counterexamples and
this correction are recorded in `docs/paper-gaps/glm23_mixed_path_parent_commutation.tex` and
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1240–1259 (symmetric
phases) and lines 1580–1777 (the path).
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

variable {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-! ### The square root of the crossing metric -/

/-- The crossing operator `1 ⊕ (√ρ₀ᵀ ⊗ √Λ₁) ⊕ (√ρ₁ᵀ ⊗ √Λ₀) ⊕ 1`. -/
noncomputable def crossingRoot (ρ₀ Λ₀ : ∀ x, Matrix (Fin (D₀ x)) (Fin (D₀ x)) ℂ)
    (ρ₁ Λ₁ : ∀ x, Matrix (Fin (D₁ x)) (Fin (D₁ x)) ℂ) :
    Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ :=
  crossingOperator (fun x ↦ (CFC.sqrt (ρ₀ x))ᵀ ⊗ₖ CFC.sqrt (Λ₁ x))
    (fun x ↦ (CFC.sqrt (ρ₁ x))ᵀ ⊗ₖ CFC.sqrt (Λ₀ x))

section Root

variable {ρ₀ Λ₀ : ∀ x, Matrix (Fin (D₀ x)) (Fin (D₀ x)) ℂ}
  {ρ₁ Λ₁ : ∀ x, Matrix (Fin (D₁ x)) (Fin (D₁ x)) ℂ}

theorem isHermitian_crossingRoot :
    (crossingRoot (d₀ := d₀) (d₁ := d₁) ρ₀ Λ₀ ρ₁ Λ₁).IsHermitian := by
  have h {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
      ((CFC.sqrt P)ᵀ ⊗ₖ CFC.sqrt Q)ᴴ = (CFC.sqrt P)ᵀ ⊗ₖ CFC.sqrt Q := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_cfc_sqrt,
      show ((CFC.sqrt P)ᵀ)ᴴ = ((CFC.sqrt P)ᴴ)ᵀ from rfl, Matrix.conjTranspose_cfc_sqrt]
  rw [Matrix.IsHermitian, crossingRoot, crossingOperator, Matrix.conjTranspose_submatrix,
    crossingBlocks_conjTranspose]
  simp only [h]

theorem isCrossingMetric_crossingRoot (hρ₀ : ∀ x, (ρ₀ x).PosDef) (hΛ₀ : ∀ x, (Λ₀ x).PosDef)
    (hρ₁ : ∀ x, (ρ₁ x).PosDef) (hΛ₁ : ∀ x, (Λ₁ x).PosDef) :
    IsCrossingMetric (crossingRoot (d₀ := d₀) (d₁ := d₁) ρ₀ Λ₀ ρ₁ Λ₁) := by
  have h {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
      (hP : P.PosDef) (hQ : Q.PosDef) : IsUnit ((CFC.sqrt P)ᵀ ⊗ₖ CFC.sqrt Q) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, Matrix.det_transpose]
    exact (hP.isUnit_det_cfc_sqrt.pow _).mul (hQ.isUnit_det_cfc_sqrt.pow _)
  exact isCrossingMetric_crossingOperator (fun x ↦ h (hρ₀ x) (hΛ₁ x)) fun x ↦ h (hρ₁ x) (hΛ₀ x)

theorem crossingRoot_mul_self (hρ₀ : ∀ x, (ρ₀ x).PosDef) (hΛ₀ : ∀ x, (Λ₀ x).PosDef)
    (hρ₁ : ∀ x, (ρ₁ x).PosDef) (hΛ₁ : ∀ x, (Λ₁ x).PosDef) :
    crossingRoot (d₀ := d₀) (d₁ := d₁) ρ₀ Λ₀ ρ₁ Λ₁ * crossingRoot ρ₀ Λ₀ ρ₁ Λ₁ =
      crossingOperator (fun x ↦ (ρ₀ x)ᵀ ⊗ₖ Λ₁ x) (fun x ↦ (ρ₁ x)ᵀ ⊗ₖ Λ₀ x) := by
  have h {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
      (hP : P.PosDef) (hQ : Q.PosDef) :
      ((CFC.sqrt P)ᵀ ⊗ₖ CFC.sqrt Q) * ((CFC.sqrt P)ᵀ ⊗ₖ CFC.sqrt Q) = Pᵀ ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  rw [crossingRoot, crossingOperator_mul]
  simp only [h (hρ₀ _) (hΛ₁ _), h (hρ₁ _) (hΛ₀ _)]

/-- The physical adjoint of the mixed operator in the crossing metric is the mixed operator of the
adjoint endpoint operators. Source context: arXiv:2203.12563, Section 5, lines 1600–1631. -/
theorem physicalAdjointTensor_similarPhysical_jointMixedMPO
    (hρ₀ : ∀ x, (ρ₀ x).PosDef) (hΛ₀ : ∀ x, (Λ₀ x).PosDef)
    (hρ₁ : ∀ x, (ρ₁ x).PosDef) (hΛ₁ : ∀ x, (Λ₁ x).PosDef)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ) :
    MPOTensor.physicalAdjointTensor (MPOTensor.similarPhysical (crossingRoot ρ₀ Λ₀ ρ₁ Λ₁)
        (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)) =
      MPOTensor.similarPhysical (crossingRoot ρ₀ Λ₀ ρ₁ Λ₁)
        (jointMixedMPO (M := fun y x ↦ M x y)
          (MPOTensor.physicalAdjointTensor T₀) (MPOTensor.physicalAdjointTensor T₁)
          (ofAnalysisSlice fun y x μ β ↦ (Λ₀ x)⁻¹ * (analysisSlice V₀ x y μ β)ᴴ * Λ₀ y)
          (ofAnalysisSlice fun y x μ β ↦ (Λ₁ x)⁻¹ * (analysisSlice V₁ x y μ β)ᴴ * Λ₁ y)
          (ofSynthesisSlice fun y x μ β ↦ ρ₀ y * (synthesisSlice W₀ x y μ β)ᴴ * (ρ₀ x)⁻¹)
          (ofSynthesisSlice fun y x μ β ↦ ρ₁ y * (synthesisSlice W₁ x y μ β)ᴴ * (ρ₁ x)⁻¹)) := by
  have hl {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hr {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  refine MPOTensor.physicalAdjointTensor_similarPhysical isHermitian_crossingRoot
    (isCrossingMetric_crossingRoot hρ₀ hΛ₀ hρ₁ hΛ₁).inv_mul fun β α ↦ ?_
  rw [crossingRoot_mul_self hρ₀ hΛ₀ hρ₁ hΛ₁]
  exact crossingOperator_mul_physicalSlice_metricAdjoint T₀ T₁ V₀ V₁ W₀ W₁ (fun x ↦ hl (hρ₀ x))
    (fun x ↦ hr (hΛ₀ x)) (fun x ↦ hl (hρ₁ x)) (fun x ↦ hr (hΛ₁ x)) β α

end Root

/-! ### Action and commutation -/

/-- A mixed operator conjugated by a crossing metric acts exactly on the rotated path.
Source: arXiv:2203.12563, Section 5, lines 1729–1771. -/
theorem isBiorthogonalDecomposition_similarPhysical_jointMixedMPO
    {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ} (hR : IsCrossingMetric R)
    {T₀ : MPOTensor d₀ χ₀} {T₁ : MPOTensor d₁ χ₁}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ} (x : Fin s)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ (A₀ x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A₀ q.1)
      (fun q ↦ V₀ x q.1 q.2) (fun q ↦ W₀ x q.1 q.2))
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ (A₁ x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A₁ q.1)
      (fun q ↦ V₁ x q.1 q.2) (fun q ↦ W₁ x q.1 q.2)) (γ : ℝ) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.similarPhysical R (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁))
        (rotatedJointMixedInterpolation R A₀ A₁ γ x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ rotatedJointMixedInterpolation R A₀ A₁ γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2)) :=
  (isBiorthogonalDecomposition_jointMixedMPO_action
    T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x h₀ h₁ γ).actTensor_similarPhysical hR.inv_mul

/-- If an operator tensor and its physical adjoint act exactly on the rotated path, the two-site
interaction commutes with every boundary operator of the tensor.
Source: arXiv:2203.12563, Section 5, lines 1276–1320 and 1690–1777. -/
theorem rotatedJointMixedInteraction_commute_mpoWithBoundary {χ : ℕ}
    {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ} (hR : IsCrossingMetric R)
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    (hs₀ : WordTupleSpanTop A₀ 1) (hs₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {T : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ}
    (hT : ∀ γ : ℝ, MPOTensor.IsBoundaryCompatible T
      (toTensorFromBlocks (μ := fun _ ↦ 1) (rotatedJointMixedInterpolation R A₀ A₁ γ)))
    (hT' : ∀ γ : ℝ, MPOTensor.IsBoundaryCompatible (MPOTensor.physicalAdjointTensor T)
      (toTensorFromBlocks (μ := fun _ ↦ 1) (rotatedJointMixedInterpolation R A₀ A₁ γ)))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin χ) (Fin χ) ℂ) :
    Commute (rotatedJointMixedInteraction R A₀ A₁ γ) (MPOTensor.mpoWithBoundary T X 2) := by
  have hf := continuous_rotatedJointMixedInteraction A₀ A₁ hR hs₀ hs₁ hD₀ hD₁
  have hclosed : IsClosed {t : ℝ | rotatedJointMixedInteraction R A₀ A₁ t *
      MPOTensor.mpoWithBoundary T X 2 =
        MPOTensor.mpoWithBoundary T X 2 * rotatedJointMixedInteraction R A₀ A₁ t} :=
    isClosed_eq (hf.matrix_mul continuous_const) (continuous_const.matrix_mul hf)
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
  refine closure_minimal (fun t ht ↦ ?_) hclosed hγ
  change _ = _
  rw [rotatedJointMixedInteraction_eq_toMatrix'_parentInteraction A₀ A₁ R ht]
  let F : Bool → MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ :=
    fun b ↦ if b then MPOTensor.physicalAdjointTensor T else T
  refine (MPOTensor.parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible
    (T := F) (fun b ↦ ?_) (by norm_num) (fun b X ↦ ⟨!b, X.map (starRingEnd ℂ), ?_⟩) false X).eq
  · cases b
    exacts [hT t, hT' t]
  · rw [MPOTensor.conjTranspose_mpoWithBoundary]
    cases b
    · rfl
    · simp only [F, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      congr 1
      funext ⟨i, j⟩
      ext β α
      simp [MPOTensor.physicalAdjointTensor]

end MPSTensor.MPOSymmetry
