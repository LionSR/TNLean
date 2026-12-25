/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.PhysicalRotation
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.MPS.Tensor.Overlap
import QICLean.Analysis.Isometry.IsometricCompression
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Boundary spaces under rectangular physical embeddings

A rectangular physical map carries every boundary vector to its tensor
power applied to the original vector. For an isometry, the canonical
parent projection on the larger space also penalizes the orthogonal
complement of the included physical space. These are the endpoint
embeddings of arXiv:1010.3732, Section II.F.2, equation eq:1d-sym:jointsym.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor


/-- A rectangular physical map transports the local boundary map by its
tensor power. Source context: arXiv:1010.3732, Section II.F.2,
equation eq:1d-sym:jointsym, physical endpoint embeddings. -/
theorem groundSpaceMap_rotatePhysical_rectangular {α β : Type*} [Fintype α] {D : ℕ}
    (E : Matrix β α ℂ) (A : MPTensor α (Fin D)) (L : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    groundSpaceMap (rotatePhysical E A) L X =
      (Matrix.piKronecker fun _ : Fin L => E).mulVec (groundSpaceMap A L X) := by
  classical
  ext σ
  simp [groundSpaceMap_apply, evalWord_rotatePhysical_ofFn, Matrix.mulVec,
    dotProduct, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, Matrix.piKronecker_apply]

/-- The boundary space of a rectangularly rotated tensor is the image of
its original boundary space under the tensor power. Source context:
arXiv:1010.3732, Section II.F.2, equation eq:1d-sym:jointsym. -/
theorem groundSpace_rotatePhysical_rectangular {α β : Type*} [Fintype α] [DecidableEq α]
    [Finite β] {D : ℕ} (E : Matrix β α ℂ) (A : MPTensor α (Fin D)) (L : ℕ) :
    groundSpace (rotatePhysical E A) L =
      (groundSpace A L).map (Matrix.toLin' (Matrix.piKronecker fun _ : Fin L => E)) := by
  have : Fintype β := Fintype.ofFinite β
  have h : groundSpaceMap (rotatePhysical E A) L =
      (Matrix.toLin' (Matrix.piKronecker fun _ : Fin L => E)).comp (groundSpaceMap A L) :=
    LinearMap.ext (groundSpaceMap_rotatePhysical_rectangular E A L)
  rw [groundSpace, groundSpace, h, LinearMap.range_comp]

/-- Hilbert-space form of the boundary-space image identity for a
rectangular physical map. Source context: arXiv:1010.3732,
Section II.F.2, equation eq:1d-sym:jointsym. -/
theorem map_groundSpace_rotatePhysical_rectangular {α β : Type*} [Fintype α] [DecidableEq α]
    [Finite β] {D : ℕ} (E : Matrix β α ℂ) (A : MPTensor α (Fin D)) (L : ℕ) :
    ((groundSpace (rotatePhysical E A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map (Matrix.toEuclideanLin
        (Matrix.piKronecker fun _ : Fin L => E)) := by
  have : Fintype β := Fintype.ofFinite β
  rw [groundSpace_rotatePhysical_rectangular,
    ← Submodule.map_comp, ← Submodule.map_comp]
  rfl

/-- The canonical parent of a physically embedded tensor is the complement
of the isometric image of its boundary-space projection.
Source context: arXiv:1010.3732, Section II.F.2, equation eq:1d-sym:jointsym. -/
theorem toEuclideanLin_toMatrix'_parentInteraction_rotatePhysical_isometry {α : Type*} [Fintype α]
    [DecidableEq α] {m D : ℕ}
    (E : Matrix (Fin m) α ℂ) (hE : Eᴴ * E = 1)
    (A : MPTensor α (Fin D)) (L : ℕ) :
    let T := Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L => E)
    Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) L)) =
      1 - T ∘ₗ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection.toLinearMap ∘ₗ T.adjoint := by
  let T := Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L => E)
  have hT : T.adjoint ∘ₗ T = LinearMap.id := by
    simpa only [T, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using
      congrArg Matrix.toEuclideanLin (show (Matrix.piKronecker fun _ : Fin L => E)ᴴ *
        Matrix.piKronecker (fun _ : Fin L => E) = 1 from Matrix.IsIsometry.piKronecker fun _ ↦ hE)
  have hinner (x y : EuclideanSpace ℂ (Fin L → α)) :
      inner ℂ (T x) (T y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_right]
    rw [← LinearMap.comp_apply, hT, LinearMap.id_apply]
  let I := T.isometryOfInner hinner
  let : CompleteSpace (((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
      I.toLinearMap) :=
    FiniteDimensional.completeSpace ℂ _
  let : (((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
      I.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hproj := I.starProjection_map_eq_comp_adjoint ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap)
  have hmap : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap).map I.toLinearMap =
      ((groundSpace (rotatePhysical E A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    simpa only [I, LinearMap.isometryOfInner_toLinearMap] using
      (map_groundSpace_rotatePhysical_rectangular E A L).symm
  simp only [hmap] at hproj
  simp only [I, LinearMap.isometryOfInner_toLinearMap] at hproj
  rw [toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id, hproj]
  rfl

/-- **The embedded canonical parent** consists of the transported parent and the projection
onto unused physical states. Source context: arXiv:1010.3732, Section II.F.2,
equation eq:1d-sym:jointsym. -/
theorem parentInteraction_matrix_rotatePhysical_isometry {α : Type*} [Fintype α] [DecidableEq α]
    {m D : ℕ}
    (E : Matrix (Fin m) α ℂ) (hE : Eᴴ * E = 1)
    (A : MPTensor α (Fin D)) (L : ℕ) :
    let T := Matrix.piKronecker fun _ : Fin L => E
    LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) L) =
      T * LinearMap.toMatrix' (parentInteraction A L) * Tᴴ + (1 - T * Tᴴ) := by
  intro T
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_toMatrix'_parentInteraction_rotatePhysical_isometry E hE A L]
  have hP := toEuclideanLin_toMatrix'_parentInteraction A L
  simp only [T, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
    map_add, map_sub, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] at hP ⊢
  rw [hP, Submodule.starProjection_orthogonal]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id,
    LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.comp_assoc,
    Module.End.one_eq_id]
  abel

/-- The canonical parent acts as the identity on states orthogonal to
the embedded physical space. Source context: arXiv:1010.3732,
Section II.F.2, equation eq:1d-sym:jointsym. -/
theorem toEuclideanLin_toMatrix'_parentInteraction_rotatePhysical_isometry_apply_of_adjoint_eq_zero
    {α : Type*} [Fintype α] [DecidableEq α] {m D : ℕ} (E : Matrix (Fin m) α ℂ) (hE : Eᴴ * E = 1)
    (A : MPTensor α (Fin D)) (L : ℕ) (v : EuclideanSpace ℂ (Cfg m L))
    (hv : (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L => E)).adjoint v = 0) :
    Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) L)) v =
      v := by
  rw [toEuclideanLin_toMatrix'_parentInteraction_rotatePhysical_isometry E hE]
  simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply,
    hv, map_zero, sub_zero]

end MPSTensor
