/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceContinuity

/-!
# Continuity of ground spaces for several tensor blocks

For fixed block dimensions, the joint boundary map is
\(\Gamma_L((X_j)_j)=\sum_j\Gamma_L^{A_j}(X_j)\).
Its range is the sum of the block ground spaces. A full simultaneous word
span makes this map injective, so the inverse-Gram formula gives a continuous
orthogonal projector along a continuous family with one such window length.
The canonical local interactions and finite-volume open and periodic
Hamiltonians consequently vary continuously.

Nonzero block coefficients do not change these ground spaces. Their
continuity is therefore unnecessary for the statements below.

These are finite-window ingredients in arXiv:1010.3732, Appendix A,
lines 2499–2503 and 2575–2578. A gap uniform both in the parameter and
in chain length requires further spectral estimates.
-/

open MPTensor

open scoped Matrix Topology

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

/-- The diagonal virtual boundary space in finite Hilbert coordinates. The coordinate \( (j,b,a)
\) records the matrix entry \( (X_j)_{ab} \).
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
noncomputable def blockBoundaryEquiv :
    EuclideanSpace ℂ ((j : Fin r) × (Fin (dim j) × Fin (dim j))) ≃ₗ[ℂ]
      ((j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) where
  toFun x j a b := x ⟨j, (b, a)⟩
  invFun X := WithLp.toLp 2 fun ⟨j, b, a⟩ => X j a b
  left_inv x := by rfl
  right_inv X := by rfl
  map_add' x y := by rfl
  map_smul' c x := by rfl

/-- The joint boundary map \(\Gamma_L((X_j)_j)=\sum_j\Gamma_L^{A_j}(X_j)\).
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
noncomputable def blockGroundSpaceMap
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    ((j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) →ₗ[ℂ] NSiteSpace α L :=
  LinearMap.lsum ℂ (fun j => Matrix (Fin (dim j)) (Fin (dim j)) ℂ) ℂ
    (fun j => groundSpaceMap (A j) L)

omit [DecidableEq α] [Fintype α] in
/-- The joint boundary map is the sum of the individual block boundary maps.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
@[simp]
theorem blockGroundSpaceMap_apply
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
    blockGroundSpaceMap A L X = ∑ j, groundSpaceMap (A j) L (X j) := by
  simp [blockGroundSpaceMap, LinearMap.lsum_apply]

omit [DecidableEq α] [Fintype α] in
/-- The joint boundary map has the sum of the block ground spaces as its range.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem range_blockGroundSpaceMap [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    (blockGroundSpaceMap A L).range = ⨆ j, groundSpace (A j) L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply le_antisymm
  · rintro ψ ⟨X, rfl⟩
    rw [blockGroundSpaceMap_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨X j, rfl⟩
  · refine iSup_le fun j => ?_
    rintro ψ ⟨X, rfl⟩
    refine ⟨Pi.single j X, ?_⟩
    exact LinearMap.lsum_piSingle ℂ
      (fun j => Matrix (Fin (dim j)) (Fin (dim j)) ℂ) ℂ
      (fun j => groundSpaceMap (A j) L) j X

omit [DecidableEq α] [Fintype α] in
/-- A full simultaneous word span separates all diagonal virtual boundaries by trace pairing.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem blockGroundSpaceMap_injective_of_wordTupleSpanTop [Finite α]
    {A : (j : Fin r) → MPTensor α (Fin (dim j))} {L : ℕ}
    (hSpan : WordTupleSpanTop A L) : Function.Injective (blockGroundSpaceMap A L) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro Δ hΔ
  apply funext
  apply block_matrices_eq_zero_of_wordTupleSpanTop_trace A hSpan Δ
  intro w
  have hw := congrFun hΔ w
  simp only [blockGroundSpaceMap_apply, Finset.sum_apply, groundSpaceMap_apply,
    Pi.zero_apply] at hw
  simp_rw [Matrix.trace_mul_comm (Δ _) (Kraus.evalWord _ _)]
  exact hw

omit [DecidableEq α] in
/-- At a common simultaneous injectivity length, the projector onto the sum of the block ground
spaces is continuous.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem continuous_iSup_map_groundSpace_starProjection_of_injective_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) (L : ℕ)
    (hInj : ∀ x, Function.Injective (blockGroundSpaceMapES (A x) L)) :
    Continuous fun x => (⨆ j, ((groundSpace (A x j) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)).starProjection := by
  classical
  have hT := continuous_blockGroundSpaceMapES_family A hA L
  have hP := ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun x => blockGroundSpaceMapES (A x) L) hT hInj
  simpa only [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    range_blockGroundSpaceMapES] using hP

omit [DecidableEq α] in
/-- The ground-space projector of a weighted block sum is continuous when the block family is
continuous and simultaneously injective. Nonzero weights need not vary continuously.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem continuous_map_groundSpace_toTensorFromBlocks_starProjection_of_injective_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j)
    (μ : X → Fin r → ℂ) (hμ : ∀ x j, μ x j ≠ 0) (L : ℕ)
    (hInj : ∀ x, Function.Injective (blockGroundSpaceMapES (A x) L)) :
    Continuous fun x =>
      (((groundSpace (toTensorFromBlocks (μ := μ x) (A x)) L).map (WithLp.linearEquiv 2
          ℂ _).symm.toLinearMap)).starProjection := by
  classical
  simpa only [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (hμ _) L] using
    continuous_iSup_map_groundSpace_starProjection_of_injective_family A hA L hInj

/-- The matrix of the canonical parent interaction of a weighted block sum varies continuously at
a common simultaneous injectivity length.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem continuous_toMatrix'_parentInteraction_toTensorFromBlocks_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j)
    (μ : X → Fin r → ℂ) (hμ : ∀ x j, μ x j ≠ 0) (L : ℕ)
    (hInj : ∀ x, Function.Injective (blockGroundSpaceMapES (A x) L)) :
    Continuous fun x =>
      LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ x) (A x)) L) :=
  continuous_toMatrix'_parentInteraction_family_of_groundProjection _ L
    (continuous_map_groundSpace_toTensorFromBlocks_starProjection_of_injective_family
      A hA μ hμ L hInj)

/-- The Hamiltonian of the parent interaction on the open chain of a weighted block sum is
continuous at fixed range and volume.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem continuous_hamiltonian_parentChainInteraction_toTensorFromBlocks_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j)
    (μ : X → Fin r → ℂ) (hμ : ∀ x j, μ x j ≠ 0) {L N : ℕ}
    (hInj : ∀ x, Function.Injective (blockGroundSpaceMapES (A x) L)) :
    Continuous fun x =>
      (parentChainInteraction (toTensorFromBlocks (μ x) (A x)) L N).hamiltonian :=
  continuous_hamiltonian_parentChainInteraction_family_of_groundProjection _
    (continuous_map_groundSpace_toTensorFromBlocks_starProjection_of_injective_family
      A hA μ hμ L hInj)

/-- The Hamiltonian of the parent interaction on the ring of a weighted block sum is continuous at
fixed range and volume.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem continuous_hamiltonian_parentRingInteraction_toTensorFromBlocks_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j)
    (μ : X → Fin r → ℂ) (hμ : ∀ x j, μ x j ≠ 0) {L N : ℕ} [NeZero N]
    (hLN : L ≤ N) (hInj : ∀ x, Function.Injective (blockGroundSpaceMapES (A x) L)) :
    Continuous fun x =>
      (parentRingInteraction (toTensorFromBlocks (μ x) (A x)) L N).hamiltonian :=
  continuous_hamiltonian_parentRingInteraction_family_of_groundProjection _ hLN
    (continuous_map_groundSpace_toTensorFromBlocks_starProjection_of_injective_family
      A hA μ hμ L hInj)

omit [DecidableEq α] in
/-- Injectivity of the joint boundary map at a fixed length is an open condition on a continuous
block family.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem isOpen_setOf_blockGroundSpaceMapES_injective_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) (L : ℕ) :
    IsOpen {x | Function.Injective (blockGroundSpaceMapES (A x) L)} := by
  classical
  exact ContinuousLinearMap.isOpen_injective.preimage
      (continuous_blockGroundSpaceMapES_family A hA L)

omit [DecidableEq α] in
/-- Hilbert coordinates preserve injectivity of the joint boundary map.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem blockGroundSpaceMapES_injective_iff
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    Function.Injective (blockGroundSpaceMapES A L) ↔
      Function.Injective (blockGroundSpaceMap A L) := by
  classical
  have hEq (v) : blockGroundSpaceMapES A L v =
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
        (blockGroundSpaceMap A L (blockBoundaryEquiv v)) := by
    ext σ
    simp only [blockGroundSpaceMapES_apply, WithLp.coe_symm_linearEquiv,
      PiLp.toLp_apply, blockGroundSpaceMap_apply, Finset.sum_apply]
    rfl
  constructor
  · intro h X Y hXY
    apply blockBoundaryEquiv.symm.injective
    apply h
    rw [hEq, hEq]
    simp only [LinearEquiv.apply_symm_apply, hXY]
  · intro h x y hxy
    apply blockBoundaryEquiv.injective
    apply h
    apply (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective
    rw [hEq, hEq] at hxy
    exact hxy

end MPSTensor
