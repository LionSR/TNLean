/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Projection.CoordinateRangeProjector

/-!
# Orthogonality and coordinate-map laws for coordinate range projectors

This module complements `QICLean.Analysis.Projection.CoordinateRangeProjector` with direct
self-adjointness, idempotence, Euclidean-action, orthogonal-annihilation, and coordinate-map
characterization laws for `Matrix.coordinateRangeProjector`.

## Main results

* `Matrix.coordinateRangeProjector_conjTranspose`, `Matrix.coordinateRangeProjector_mul_self` —
  Hermiticity and idempotence in matrix form.
* `Matrix.toEuclideanLin_coordinateRangeProjector` — identification of the Euclidean action with
  `Submodule.starProjection` on `Matrix.coordinateSubspaceES`.
* `Matrix.coordinateRangeProjector_mulVec_of_orthog`,
  `Matrix.coordinateRangeProjector_mul_eq_zero` — annihilation of orthogonal vectors and vanishing
  products for mutually orthogonal subspaces.
* `Matrix.coordinateRangeProjector_mulVecLin_eq_conj`,
  `Matrix.coordinateRangeProjector_mulVecLin_mul_self`,
  `Matrix.coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal`,
  `Matrix.eq_coordinateRangeProjector_mulVecLin_of_isSymmetricProjection` — coordinate-space
  linear-map conjugation, idempotence, orthogonal-complement decomposition, and uniqueness from
  Euclidean symmetry and range.
-/

open scoped Matrix InnerProductSpace

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The coordinate range projector of a subspace is Hermitian. -/
theorem coordinateRangeProjector_conjTranspose (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S)ᴴ = coordinateRangeProjector S :=
  (coordinateRangeProjector_isStarProjection S).isSelfAdjoint.star_eq

/-- The coordinate range projector of a subspace is idempotent. -/
theorem coordinateRangeProjector_mul_self (S : Submodule ℂ (ι → ℂ)) :
    coordinateRangeProjector S * coordinateRangeProjector S = coordinateRangeProjector S :=
  (coordinateRangeProjector_isStarProjection S).isIdempotentElem.eq

/-- In Euclidean coordinates, the coordinate range projector acts as the orthogonal projection
onto `coordinateSubspaceES S`. -/
theorem toEuclideanLin_coordinateRangeProjector [inst : DecidableEq ι]
    (S : Submodule ℂ (ι → ℂ)) :
    Matrix.toEuclideanLin (coordinateRangeProjector S) =
      (coordinateSubspaceES S).starProjection.toLinearMap := by
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  classical
  exact LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _

/-- The coordinate range projector annihilates every vector orthogonal to the subspace in the
standard inner product `⟨η, ξ⟩ = star η ⬝ᵥ ξ`. -/
theorem coordinateRangeProjector_mulVec_of_orthog {S : Submodule ℂ (ι → ℂ)} {ξ : ι → ℂ}
    (horth : ∀ η ∈ S, star η ⬝ᵥ ξ = 0) :
    coordinateRangeProjector S *ᵥ ξ = 0 := by
  classical
  have hmem : WithLp.toLp 2 ξ ∈ (coordinateSubspaceES S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rcases hu with ⟨η, hη, rfl⟩
    exact horth η hη
  rw [← Submodule.ker_starProjection (coordinateSubspaceES S)] at hmem
  have happly : Matrix.toEuclideanLin (coordinateRangeProjector S) (WithLp.toLp 2 ξ) = 0 := by
    rw [toEuclideanLin_coordinateRangeProjector]
    exact hmem
  exact congrArg WithLp.ofLp happly

/-- Coordinate range projectors onto mutually orthogonal subspaces have zero product. -/
theorem coordinateRangeProjector_mul_eq_zero {S₁ S₂ : Submodule ℂ (ι → ℂ)}
    (horth : ∀ η₁ ∈ S₁, ∀ η₂ ∈ S₂, star η₁ ⬝ᵥ η₂ = 0) :
    coordinateRangeProjector S₁ * coordinateRangeProjector S₂ = 0 := by
  apply Matrix.ext_iff_mulVec.2
  intro ξ
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have hmem₂ : coordinateRangeProjector S₂ *ᵥ ξ ∈ S₂ := by
    have h : coordinateRangeProjector S₂ *ᵥ ξ ∈
        (coordinateRangeProjector S₂).mulVecLin.range :=
      ⟨ξ, rfl⟩
    rwa [range_coordinateRangeProjector] at h
  exact coordinateRangeProjector_mulVec_of_orthog fun η₁ hη₁ ↦ horth η₁ hη₁ _ hmem₂

/-- As a linear endomorphism of `ι → ℂ`, the coordinate range projector is the conjugate of the
Euclidean orthogonal projection onto `coordinateSubspaceES S` by `WithLp.linearEquiv`. -/
theorem coordinateRangeProjector_mulVecLin_eq_conj (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin =
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap.comp
        ((coordinateSubspaceES S).starProjection.toLinearMap.comp
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap) := by
  classical
  apply LinearMap.ext
  intro v
  exact congrArg WithLp.ofLp
    (LinearMap.congr_fun (toEuclideanLin_coordinateRangeProjector S) (WithLp.toLp 2 v))

/-- The coordinate linear map of a coordinate range projector is idempotent. -/
theorem coordinateRangeProjector_mulVecLin_mul_self (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin * (coordinateRangeProjector S).mulVecLin =
      (coordinateRangeProjector S).mulVecLin := by
  rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, coordinateRangeProjector_mul_self]

/-- The coordinate linear map of a coordinate range projector is the complement of the conjugated
orthogonal projection onto `(coordinateSubspaceES S)ᗮ`. -/
theorem coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin =
      1 - (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap.comp
        ((coordinateSubspaceES S)ᗮ.starProjection.toLinearMap.comp
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap) := by
  rw [coordinateRangeProjector_mulVecLin_eq_conj]
  apply LinearMap.ext
  intro v
  change (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      ((coordinateSubspaceES S).starProjection ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm v)) =
    v - (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      ((coordinateSubspaceES S)ᗮ.starProjection ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm v))
  rw [Submodule.starProjection_orthogonal_val]
  simp

/-- A coordinate linear endomorphism whose Euclidean conjugate is a symmetric projection with range
`S` equals `(coordinateRangeProjector S).mulVecLin`. -/
theorem eq_coordinateRangeProjector_mulVecLin_of_isSymmetricProjection
    {T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {S : Submodule ℂ (ι → ℂ)}
    (hT : ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp
        (T.comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap)).IsSymmetricProjection)
    (hr : LinearMap.range T = S) :
    T = (coordinateRangeProjector S).mulVecLin := by
  classical
  let P : Matrix ι ι ℂ := LinearMap.toMatrix' T
  have hP_mulVecLin : P.mulVecLin = T := Matrix.toLin'_toMatrix' T
  have hP_euc : Matrix.toEuclideanLin P =
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp
        (T.comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap) := by
    ext v i
    exact congrFun (LinearMap.congr_fun hP_mulVecLin (WithLp.ofLp v)) i
  have hP_proj : IsStarProjection P :=
    Matrix.isSymmetricProjection_toEuclideanLin_iff.mp (hP_euc.symm ▸ hT)
  have hP_eq : P = coordinateRangeProjector S :=
    eq_coordinateRangeProjector_of_range hP_proj S (by rwa [hP_mulVecLin])
  rw [← hP_mulVecLin, hP_eq]

end Matrix
