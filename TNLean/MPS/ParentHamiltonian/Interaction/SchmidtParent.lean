/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.ManyBody.Dynamics.InteractionOperations

/-!
# The parent interaction determined by a single state

For each region project onto the orthogonal complement of the Schmidt
support there. The common kernel consists of exactly the vectors whose
Schmidt supports are contained in those of the reference vector. It is
the smallest common kernel among all interactions on these regions
annihilating the reference vector term by term. No tensor-network
representation, positivity of the competing interaction or geometry of
the regions is needed.

This is the finite-state support construction behind the parent interactions
of the RMP review, arXiv:2011.12127, lines 2003–2011.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace ManyBody

/-- Local projector onto the orthogonal complement of a space of amplitudes. -/
def parentPenalty {n : Type*} [Fintype n] [DecidableEq n] (W : Submodule ℂ (n → ℂ)) :
    Matrix n n ℂ :=
  (W.map (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap)ᗮ.starProjectionMatrix

/-- This penalty is an orthogonal projection. -/
theorem isStarProjection_parentPenalty {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℂ (n → ℂ)) : IsStarProjection (parentPenalty W) :=
  Submodule.isStarProjection_starProjectionMatrix _

/-- The penalty annihilates precisely the chosen local space. -/
theorem ker_parentPenalty {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℂ (n → ℂ)) : (parentPenalty W).mulVecLin.ker = W := by
  ext ψ
  change parentPenalty W *ᵥ ψ = 0 ↔ _
  rw [← WithLp.toLp_eq_zero (p := 2)]
  change toEuclideanLin (parentPenalty W) (WithLp.toLp 2 ψ) = 0 ↔ _
  rw [parentPenalty, Submodule.toEuclideanLin_starProjectionMatrix]
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  simp

variable {V ι : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- A placed matrix kills a vector if and only if it kills every column
of the cut matrix. -/
theorem place_mulVec_eq_zero_iff_forall_col (D : Finset V)
    (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (ψ : Config X → ℂ) :
    place D K *ᵥ ψ = 0 ↔ ∀ τ, K *ᵥ (cutMatrix D ψ).col τ = 0 := by
  rw [← cutMatrix_eq_zero_iff (D := D), cutMatrix_place_mulVec]
  exact ⟨fun h τ ↦ funext fun σ ↦ congrFun (congrFun h σ) τ,
    fun h ↦ Matrix.ext fun σ τ ↦ congrFun (h τ) σ⟩

/-- A local annihilation constraint depends only on the Schmidt support. -/
theorem place_mulVec_eq_zero_iff_span_col_le_ker (D : Finset V)
    (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (ψ : Config X → ℂ) :
    place D K *ᵥ ψ = 0 ↔
      Submodule.span ℂ (Set.range (cutMatrix D ψ).col) ≤ K.mulVecLin.ker := by
  rw [place_mulVec_eq_zero_iff_forall_col, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- A supported operator annihilating one vector also annihilates every
vector with smaller Schmidt support on the same region. -/
theorem mulVec_eq_zero_of_span_cutMatrix_col_le {D : Finset V}
    {H : Matrix (Config X) (Config X) ℂ} (hH : H ∈ supportedOperators X D)
    {ψ φ : Config X → ℂ} (hψ : H *ᵥ ψ = 0)
    (hle : Submodule.span ℂ (Set.range (cutMatrix D φ).col) ≤
      Submodule.span ℂ (Set.range (cutMatrix D ψ).col)) :
    H *ᵥ φ = 0 := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hH
  rw [place_mulVec_eq_zero_iff_span_col_le_ker] at hψ ⊢
  exact hle.trans hψ

namespace Interaction

variable (T : ι → Finset V) (ψ : Config X → ℂ)

/-- The canonical frustration-free constraints for a prescribed vector
on any family of regions. -/
def schmidtParent : Interaction X T :=
  ofPlace T fun i ↦ parentPenalty (Submodule.span ℂ (Set.range (cutMatrix (T i) ψ).col))

/-- Each parent term is an orthogonal projector on the full space. -/
theorem isStarProjection_schmidtParent_term (i : ι) :
    IsStarProjection ((schmidtParent T ψ).term i) :=
  (isStarProjection_parentPenalty _).map (placeHom (T i))

/-- Membership is equivalent to containment of the local supports,
separately on every region. -/
theorem mem_zeroSpace_schmidtParent_iff (φ : EuclideanSpace ℂ (Config X)) :
    φ ∈ (schmidtParent T ψ).zeroSpace ↔ ∀ i,
      Submodule.span ℂ (Set.range (cutMatrix (T i) φ).col) ≤
        Submodule.span ℂ (Set.range (cutMatrix (T i) ψ).col) := by
  rw [mem_zeroSpace_iff]
  refine forall_congr' fun i ↦ ?_
  rw [schmidtParent, ofPlace_term, place_mulVec_eq_zero_iff_span_col_le_ker, ker_parentPenalty]

/-- The prescribed vector satisfies all its parent constraints. -/
theorem mem_zeroSpace_schmidtParent :
    WithLp.toLp 2 ψ ∈ (schmidtParent T ψ).zeroSpace :=
  (mem_zeroSpace_schmidtParent_iff T ψ _).mpr fun _ ↦ le_rfl

/-- Even an arbitrary interaction killing the reference state term by term
has a common kernel at least as large as the Schmidt parent's. -/
theorem zeroSpace_schmidtParent_le (Φ : Interaction X T)
    (hψ : WithLp.toLp 2 ψ ∈ Φ.zeroSpace) :
    (schmidtParent T ψ).zeroSpace ≤ Φ.zeroSpace := by
  intro φ hφ
  exact mem_zeroSpace_iff.mpr fun i ↦ mulVec_eq_zero_of_span_cutMatrix_col_le (Φ.mem i)
    (mem_zeroSpace_iff.mp hψ i) ((mem_zeroSpace_schmidtParent_iff T ψ φ).mp hφ i)

end Interaction

end ManyBody
