/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import QICLean.Analysis.Projection.InjectiveRangeProjector
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.Algebra.InstanceShortcuts

/-!
# Continuity of local ground spaces for several normal blocks

The joint boundary map \(\Gamma_L((X_j)_j)=\sum_j\Gamma_L^{A_j}(X_j)\) uses only
the diagonal virtual matrix blocks, and its range is the sum of the block ground
spaces. Nonzero block weights change none of these spaces, so their continuity is
not needed.
Simultaneous spanning by word evaluations makes this map injective, although
an assembled tensor with several blocks is never injective on the full
virtual matrix algebra. The inverse-Gram formula therefore gives continuity
of its local ground-space projection. This is the finite-window continuity
step in arXiv:1010.3732, Appendix A, lines 2575--2578.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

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

/-- The joint boundary map between Euclidean spaces.
Source: PGVWC07, Theorem 12, proof lines 1430--1434. -/
noncomputable def blockGroundSpaceMapES
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    EuclideanSpace ℂ ((j : Fin r) × (Fin (dim j) × Fin (dim j))) →L[ℂ]
      EuclideanSpace ℂ (Fin L → α) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap ∘ₗ
      blockGroundSpaceMap A L ∘ₗ blockBoundaryEquiv.toLinearMap

omit [DecidableEq α] in
@[simp]
theorem blockGroundSpaceMapES_apply
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ)
    (v : EuclideanSpace ℂ ((j : Fin r) × (Fin (dim j) × Fin (dim j))))
    (σ : (Fin L → α)) :
    blockGroundSpaceMapES A L v σ =
      ∑ j, (groundSpaceMap (A j) L (Matrix.of fun a b => v ⟨j, b, a⟩)) σ := by
  change (blockGroundSpaceMap A L (blockBoundaryEquiv v)) σ = _
  rw [blockGroundSpaceMap_apply, Finset.sum_apply]
  rfl

omit [DecidableEq α] in
/-- The diagonal-block boundary map depends continuously on the block tensors.
Source: arXiv:1010.3732, Appendix A, lines 2575--2578. -/
theorem continuous_blockGroundSpaceMapES_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) (L : ℕ) :
    Continuous fun x => blockGroundSpaceMapES (A x) L := by
  classical
  apply continuous_clm_apply.2
  refine fun v => (EuclideanSpace.equiv (Fin L → α) ℂ).symm.continuous.comp ?_
  change Continuous fun x => blockGroundSpaceMap (A x) L (blockBoundaryEquiv v)
  simp only [blockGroundSpaceMap_apply]
  apply continuous_finsetSum _ fun j _ => ?_
  exact continuous_pi fun σ => ((continuous_evalWord_family (fun x => A x j) (hA j)
    (List.ofFn σ)).matrix_mul continuous_const).matrix_trace

omit [DecidableEq α] in
/-- Simultaneous spanning by length-\(L\) words makes the diagonal-block
boundary map injective. Source: PGVWC07, Theorem 12, proof lines 1430--1434. -/
theorem blockGroundSpaceMapES_injective_of_wordTupleSpanTop
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) {L : ℕ}
    (hSpan : WordTupleSpanTop A L) :
    Function.Injective (blockGroundSpaceMapES A L) :=
  (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective.comp
    ((blockGroundSpaceMap_injective_of_wordTupleSpanTop hSpan).comp blockBoundaryEquiv.injective)

omit [DecidableEq α] in
/-- The range of the joint boundary map is the sum of the block local spaces.
Source: PGVWC07, Theorem 12, proof lines 1430--1434. -/
theorem range_blockGroundSpaceMapES
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    (blockGroundSpaceMapES A L).range = ⨆ j, ((groundSpace (A j) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) := by
  change ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap ∘ₗ
    blockGroundSpaceMap A L ∘ₗ blockBoundaryEquiv.toLinearMap).range = _
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ blockBoundaryEquiv.range,
    range_blockGroundSpaceMap, Submodule.map_iSup]

omit [DecidableEq α] in
/-- The orthogonal projection onto the sum of the block local spaces is
continuous when the simultaneous word span is full at that length.
Source: arXiv:1010.3732, Appendix A, lines 2575--2578. -/
theorem continuous_iSup_map_groundSpace_starProjection_family
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) (L : ℕ)
    (hSpan : ∀ x, WordTupleSpanTop (A x) L) :
    Continuous fun x => (⨆ j, ((groundSpace (A x j) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)).starProjection := by
  classical
  have hInj (x : X) := blockGroundSpaceMapES_injective_of_wordTupleSpanTop (A x) (hSpan x)
  have hProj := ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun x => blockGroundSpaceMapES (A x) L)
    (continuous_blockGroundSpaceMapES_family A hA L) hInj
  simpa only [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    range_blockGroundSpaceMapES] using hProj

omit [DecidableEq α] in
/-- Nonzero weights do not affect continuity of the local projection of a
block sum. Only the block tensors need to vary continuously.
Source: arXiv:1010.3732, Appendix A, lines 2575--2578. -/
theorem continuous_map_groundSpace_toTensorFromBlocks_starProjection_family
    {X : Type*} [TopologicalSpace X]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x => A x j)
    (L : ℕ) (hSpan : ∀ x, WordTupleSpanTop (A x) L) :
    Continuous fun x =>
      (((groundSpace (toTensorFromBlocks (μ := μ x) (A x)) L).map (WithLp.linearEquiv 2
          ℂ _).symm.toLinearMap)).starProjection := by
  classical
  have hEq (x : X) := map_groundSpace_toTensorFromBlocks_eq_iSup (μ x) (A x) (hμ x) L
  simpa only [hEq] using
    continuous_iSup_map_groundSpace_starProjection_family A hA L hSpan

end MPSTensor
