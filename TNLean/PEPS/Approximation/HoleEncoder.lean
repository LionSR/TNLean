/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Cylinder.NestedCylinder
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Exact tags and zero resets for one hole

The orthogonalized inside spaces determine genuine orthonormal bases and a finite
tag space. Each tag branch extracts one basis coefficient, resets its own region
to a chosen computational configuration, and preserves the complementary raw
coordinates. Every raw register remains in the output.

This is the exact one-hole construction in the polynomial PEPS approximation
manuscript, `05-frames.tex`, lines 13–97 at revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Party layouts, products over frames,
and the approximation estimate are separate statements.
-/

@[expose] public section

open ManyBody (dependentRegionCylinder nestedCylinderInnovation
  nestedCylinderInnovation_projector_sum sum_finrank_nestedCylinderInnovation_le)
open Matrix (coordinateRangeProjector coordinateRangeProjector_isStarProjection
  coordinateRangeProjector_mulVec_eq_self_iff coordinateSubspaceES)

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace TNLean.PEPS

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Passing to the physical Euclidean inner product preserves the inside dimension. -/
theorem finrank_coordinateSubspaceES (S : Submodule ℂ (ι → ℂ)) :
    Module.finrank ℂ (coordinateSubspaceES S) = Module.finrank ℂ S :=
  (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.finrank_map_eq S

/-- The coordinate projector is the sum of rank-one matrices from any genuine
orthonormal basis of the physical subspace. -/
theorem coordinateRangeProjector_eq_sum_basis {κ : Type*} [Fintype κ]
    (S : Submodule ℂ (ι → ℂ)) (b : OrthonormalBasis κ ℂ (coordinateSubspaceES S)) :
    coordinateRangeProjector S =
      ∑ k, Matrix.vecMulVec (fun a => (b k).val a) (star (fun a => (b k).val a)) := by
  classical
  unfold coordinateRangeProjector
  rw [b.starProjection_eq_sum_rankOne]
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum,
    InnerProductSpace.symm_toEuclideanLin_rankOne]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Out : V → Type*} [∀ v, DecidableEq (Out v)] [∀ v, Fintype (Out v)] {n : ℕ}

/-- A genuine orthonormal basis of the projected-image inside innovation. -/
noncomputable def holeEncoderBasis (R : Fin n → Finset V) (hR : Monotone R)
    (S : (j : Fin n) → Submodule ℂ (((w : {w : V // w ∈ R j}) → Out w.val) → ℂ))
    (j : Fin n) :
    OrthonormalBasis (Fin (Module.finrank ℂ (coordinateSubspaceES
      (nestedCylinderInnovation R hR S j)))) ℂ
      (coordinateSubspaceES (nestedCylinderInnovation R hR S j)) :=
  stdOrthonormalBasis ℂ _

end TNLean.PEPS
