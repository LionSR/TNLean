/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ProjectedSchrodinger
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Tensor.TangentSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The time-dependent variational principle for uniform matrix product states

The time-dependent variational principle on a ring of `N` sites replaces the Schrödinger equation
by `i ψ' = P H ψ` for `ψ (t)` the state of a tensor `A (t)`, where `P` is the orthogonal projection
onto the tangent space of the matrix product states at `A (t)`. The energy, the norm and every
symmetry represented within the tangent space are conserved. No injectivity is needed: the tangent
space contains the state, because the tensor itself is a tangent direction.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III, line 677]
-/

@[expose] public section

open scoped InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

/-- The tangent space of the periodic states at the tensor `A`, as a space of state vectors. -/
noncomputable def tangentSpace (A : MPSTensor d D) (N : ℕ) : Submodule ℂ (MPVSpace (Fin d) N) :=
  (LinearMap.range (tangentMap A N)).map
    (EuclideanSpace.equiv (Fin N → Fin d) ℂ).symm.toLinearEquiv.toLinearMap

theorem mpvState_mem_tangentSpace (A : MPSTensor d D) {N : ℕ} (hN : N ≠ 0) :
    mpvState A N ∈ tangentSpace A N := by
  refine ⟨_, ⟨(N : ℂ)⁻¹ • A, rfl⟩, ?_⟩
  rw [map_smul, tangentMap_self, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]
  rfl

/-- The curve `A` of tensors satisfies the time-dependent variational principle for `H` on `N`
sites: `i ψ' = P H ψ` for the state `ψ` of `A`, with the orthogonal projection `P` onto the tangent
space.
Source: CPGSV21, line 677. -/
def IsVariationalEvolution {N : ℕ} (H : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N)
    (A : ℝ → MPSTensor d D) : Prop :=
  ∀ t, HasDerivAt (fun s ↦ mpvState (A s) N)
    (-Complex.I • (tangentSpace (A t) N).starProjection (H (mpvState (A t) N))) t

namespace IsVariationalEvolution

variable {N : ℕ} {H : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N} {A : ℝ → MPSTensor d D}

theorem isSolution (h : IsVariationalEvolution H A) :
    ProjectedSchrodinger.IsSolution H (fun t ↦ (tangentSpace (A t) N).starProjection)
      fun t ↦ mpvState (A t) N where
  symmetric _ := Submodule.starProjection_isSymmetric _
  hasDerivAt := h

/-- **The variational evolution conserves the energy.** Source: CPGSV21, line 677. -/
theorem energy_eq (h : IsVariationalEvolution H A) (hH : H.IsSymmetric) (s t : ℝ) :
    ⟪mpvState (A s) N, H (mpvState (A s) N)⟫_ℂ = ⟪mpvState (A t) N, H (mpvState (A t) N)⟫_ℂ :=
  h.isSolution.energy_eq hH s t

/-- The variational evolution conserves every symmetry that is represented within the tangent space:
`K` commutes with `H` and maps the state to a tangent vector. Source: CPGSV21, line 677. -/
theorem expectation_eq (h : IsVariationalEvolution H A) (hH : H.IsSymmetric)
    {K : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N} (hK : K.IsSymmetric) (hKH : Commute K H)
    (hT : ∀ t, K (mpvState (A t) N) ∈ tangentSpace (A t) N) (s t : ℝ) :
    ⟪mpvState (A s) N, K (mpvState (A s) N)⟫_ℂ = ⟪mpvState (A t) N, K (mpvState (A t) N)⟫_ℂ :=
  h.isSolution.expectation_eq hH hK hKH
    (fun t ↦ Submodule.starProjection_eq_self_iff.mpr (hT t)) s t

/-- The variational evolution conserves the norm. -/
theorem norm_eq (h : IsVariationalEvolution H A) (hH : H.IsSymmetric) (hN : N ≠ 0) (s t : ℝ) :
    ‖mpvState (A s) N‖ = ‖mpvState (A t) N‖ :=
  h.isSolution.norm_eq hH (fun t ↦ Submodule.starProjection_eq_self_iff.mpr
    (mpvState_mem_tangentSpace (A t) hN)) s t

end IsVariationalEvolution

end MPSTensor
