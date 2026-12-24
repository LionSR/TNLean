/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.BlockBoundaryCompatibility
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.UnitalBlockGauge
public import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian

/-!
# Families of operators acting together with their physical adjoints

If a family of matrix product operators and its physical adjoints both act exactly on the blocks of
a block-injective tensor, with transposed multiplicities, then

* the canonical parent interaction commutes with every boundary operator of the family, because its
  local ground space is invariant under the operators and their adjoints;
* the blocks have unital representatives on which the family acts with the same multiplicities.

The operators of a fusion ring whose unit fixes every block have this property.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1236–1331.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d χ D L : ℕ} {T : MPOTensor d χ} {A : MPSTensor d D}

theorem physicalAdjointTensor_physicalAdjointTensor (T : MPOTensor d χ) :
    physicalAdjointTensor (physicalAdjointTensor T) = T := by
  funext ⟨i, j⟩
  ext β α
  simp [physicalAdjointTensor]

/-- If an operator tensor and its physical adjoint are boundary compatible with an MPS tensor, the
canonical parent interaction commutes with every boundary operator.
Source: arXiv:2203.12563, Section 5, lines 1276–1320. -/
theorem IsBoundaryCompatible.commute_parentInteraction_mpoWithBoundary
    (h : IsBoundaryCompatible T A) (h' : IsBoundaryCompatible (physicalAdjointTensor T) A)
    (hL : 0 < L) (X : Matrix (Fin χ) (Fin χ) ℂ) :
    Commute (LinearMap.toMatrix' (MPSTensor.parentInteraction A L)) (mpoWithBoundary T X L) := by
  let F : Bool → MPOTensor d χ := fun b ↦ if b then physicalAdjointTensor T else T
  refine parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible
    (T := F) (fun b ↦ ?_) hL (fun b X ↦ ⟨!b, X.map (starRingEnd ℂ), ?_⟩) false X
  · cases b
    exacts [h, h']
  · rw [conjTranspose_mpoWithBoundary]
    cases b
    · rfl
    · simp only [F, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
        physicalAdjointTensor_physicalAdjointTensor]

/-- A two-site interaction commuting with every boundary operator of a tensor has periodic
Hamiltonians commuting with the periodic operators of the tensor.
Source: arXiv:2203.12563, Section 5, lines 1276–1320. -/
theorem commute_hamiltonian_translationInvariant_mpo {h : ChainOperator d 2}
    (hc : ∀ X : Matrix (Fin χ) (Fin χ) ℂ, Commute h (mpoWithBoundary T X 2))
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Commute (translationInvariant N h).hamiltonian (mpo T N) := by
  rw [← mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  rw [translationInvariant_term_of_le _ hN i]
  exact placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _ hc (Subalgebra.one_mem _)

end MPOTensor

namespace MPSTensor.MPOSymmetry

variable {ι : Type*} {d s : ℕ} {χ : ι → ℕ} {D : Fin s → ℕ}
  {M : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)}
  {A : ∀ x : Fin s, MPSTensor d (D x)}

/-- The operators `T_a` act exactly on the blocks with multiplicities `M`, and their physical
adjoints with the transposed multiplicities.
Source context: arXiv:2203.12563, `fusiontensors2`, `eq:orthoV` and line 1236. -/
structure ActsWithAdjoint (T : ∀ a, MPOTensor d (χ a)) (M : ι → Fin s → Fin s → ℕ)
    (A : ∀ x : Fin s, MPSTensor d (D x)) : Prop where
  /-- The exact action. -/
  act : ∃ (V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
    ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2)
  /-- The exact action of the physical adjoints. -/
  adjoint : ∃ (V' : ∀ a x y, Fin (M a y x) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (W' : ∀ a x y, Fin (M a y x) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
    ∀ a x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M a y x) ↦ A q.1)
      (fun q ↦ V' a x q.1 q.2) (fun q ↦ W' a x q.1 q.2)

namespace ActsWithAdjoint

theorem isBoundaryCompatible (h : ActsWithAdjoint T M A) (a : ι) :
    MPOTensor.IsBoundaryCompatible (T a) (toTensorFromBlocks (μ := fun _ ↦ 1) A) := by
  obtain ⟨V, W, hA⟩ := h.act
  exact isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition _ _ _ _ (hA a)

theorem isBoundaryCompatible_adjoint (h : ActsWithAdjoint T M A) (a : ι) :
    MPOTensor.IsBoundaryCompatible (MPOTensor.physicalAdjointTensor (T a))
      (toTensorFromBlocks (μ := fun _ ↦ 1) A) := by
  obtain ⟨V, W, hA⟩ := h.adjoint
  exact isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
    (M := fun x y ↦ M a y x) _ _ _ _ (hA a)

/-- **The canonical parent is symmetric.** Source: arXiv:2203.12563, Section 5,
lines 1276–1320. -/
theorem commute_parentInteraction (h : ActsWithAdjoint T M A) (a : ι) {L : ℕ} (hL : 0 < L)
    (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) :
    Commute (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A) L))
      (MPOTensor.mpoWithBoundary (T a) X L) :=
  (h.isBoundaryCompatible a).commute_parentInteraction_mpoWithBoundary
    (h.isBoundaryCompatible_adjoint a) hL X

/-- The metric adjoints of given action maps are action maps of the physical adjoints. -/
theorem metricAdjoint (h : ActsWithAdjoint T M A) (hspan : WordTupleSpanTop A 1)
    (hD : ∀ x, 0 < D x) {r : Fin s → ℝ} {ρ Λ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ}
    (hm : TransferMetric A r ρ Λ)
    {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2)) (a : ι) (x : Fin s) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M a y x) ↦ A q.1)
      (fun q ↦ ofAnalysisSlice (M := fun y x ↦ M a x y)
        (fun y x μ β ↦ (Λ x)⁻¹ * (analysisSlice (V a) x y μ β)ᴴ * Λ y) x q.1 q.2)
      (fun q ↦ ofSynthesisSlice (M := fun y x ↦ M a x y)
        (fun y x μ β ↦ ρ y * (synthesisSlice (W a) x y μ β)ᴴ * (ρ x)⁻¹) x q.1 q.2) := by
  obtain ⟨V', W', hA'⟩ := h.adjoint
  have hr {a : ι} {x y : Fin s} (hxy : 0 < M a x y) : r x = r y :=
    hm.radius_eq (M' := fun a x y ↦ M a y x) hD hA hA' (fun _ _ ↦ Iff.rfl) hxy
  exact hm.isBiorthogonalDecomposition_physicalAdjoint (M' := fun a x y ↦ M a y x) hspan a (hA a)
    (hA' a) (fun _ _ ↦ hr) (fun _ _ hxy ↦ (hr hxy).symm) x

end ActsWithAdjoint

/-- **Operators of a fusion ring.** A periodic adjoint family of normal operator tensors with the
fusion rules of a fusion ring, whose unit fixes every block, acts together with its adjoints.
Source: arXiv:2203.12563, `eq:fusiontensors`, `fusiontensors2` and line 1236. -/
theorem actsWithAdjoint_of_isFusionRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)} {dual : ι → ι}
    {N : ι → ι → ι → ℕ} {e : ι} (hN : MPOTensor.IsFusionRing N e dual)
    (hM : MPOTensor.IsNIMRep N M) (hunit : ∀ x y, M e x y = if x = y then 1 else 0)
    (hper : MPOTensor.IsPeriodicAdjointFamily T dual)
    (hnormal : ∀ a, Kraus.IsNormal (T a)) (hχ : ∀ a, 0 < χ a)
    (hspan : WordTupleSpanTop A 1) (hD : ∀ x, 0 < D x)
    {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2)) : ActsWithAdjoint T M A := by
  obtain ⟨r, ρ, Λ, h⟩ := exists_transferMetric hspan hD
  choose V' W' hA' using
    exists_isBiorthogonalDecomposition_physicalAdjoint hN.dual_dual hper hnormal hχ hA
  have hr {a : ι} {x y : Fin s} (hxy : 0 < M a x y) : r x = r y :=
    h.radius_eq_of_isFusionRing hN hM hunit hper hnormal hχ hD hA hxy
  exact ⟨⟨V, W, hA⟩, _, _, fun a ↦ h.isBiorthogonalDecomposition_physicalAdjoint
    (M' := fun a ↦ M (dual a)) hspan a (hA a) (hA' a) (fun _ _ ↦ hr) (fun _ _ ↦ hr)⟩

end MPSTensor.MPOSymmetry
