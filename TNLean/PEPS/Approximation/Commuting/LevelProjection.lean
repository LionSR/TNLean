/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Projection.ContinuousSpectralProjection
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The projector of a specified local energy

Use the characteristic function of a single spectral value. The value need not
be the bottom of the local spectrum. This distinction matters for frustrated
commuting Hamiltonians. The functional calculus commutes with placing a matrix
on labelled sites.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.CommutingTorus

variable {I : Type*} [Fintype I] [DecidableEq I] {H K : Matrix I I ℂ}

/-- The orthogonal projection at energy `a`, including the zero projection
when that level is absent. -/
noncomputable def levelProjection (a : ℝ) (H : Matrix I I ℂ) : Matrix I I ℂ :=
  cfc (fun t : ℝ ↦ if t = a then (1 : ℝ) else 0) H

theorem levelProjection_isStar (a : ℝ) (H : Matrix I I ℂ) :
    IsStarProjection (levelProjection a H) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  unfold IsIdempotentElem levelProjection
  rw [← cfc_mul _ _ _ (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = a <;> simp [hx]

theorem levelProjection_commute (a b : ℝ) (h : Commute H K) :
    Commute (levelProjection a H) (levelProjection b K) :=
  ((h.cfc_real _).symm.cfc_real _).symm

theorem levelProjection_mulVec (h : H.IsHermitian) (a : ℝ) {u : I → ℂ} :
    levelProjection a H *ᵥ u = u ↔ H *ᵥ u = (a : ℂ) • u := by
  constructor
  · intro hu
    have he : H * levelProjection a H = (a : ℂ) • levelProjection a H := by
      apply h.ext_of_mulVec_eigenvector
      intro x v _ hv
      rw [← mulVec_mulVec, smul_mulVec, levelProjection, cfc_mulVec_of_mulVec_eq_smul h _ hv]
      by_cases hx : x = a
      · subst x
        simpa using hv
      · simp [hx]
    rw [← hu, mulVec_mulVec, he, smul_mulVec]
  · intro hu
    rw [levelProjection, cfc_mulVec_of_mulVec_eq_smul h _ hu]
    simp

/-- The allowed levels form a fixed finite set even though the volume varies. -/
theorem mem_spectrum_of_levelProjection_ne_zero (a : ℝ) (h : levelProjection a H ≠ 0) :
    a ∈ spectrum ℝ H := by
  by_contra ha
  apply h
  rw [levelProjection, cfc_congr (g := fun _ ↦ 0) (by
    intro x hx
    by_cases he : x = a
    · exact (ha (he ▸ hx)).elim
    · simp [he])]
  exact cfc_zero ℝ H

variable {V W α : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype α] [DecidableEq α]

/-- Spectral selection before or after placing the local Hamiltonian gives
the same test. -/
theorem place_levelProjection (e : W ↪ V) {A : Matrix (W → α) (W → α) ℂ}
    (hA : A.IsHermitian) (a : ℝ) :
    placeAlong (X := fun _ ↦ α) e (levelProjection a A) =
      levelProjection a (placeAlong (X := fun _ ↦ α) e A) := by
  let φ := placeAlongHom (X := fun _ ↦ α) e
  exact φ.map_cfc _ A (A.finite_real_spectrum.continuousOn _)
    φ.toLinearMap.continuous_of_finiteDimensional hA.isSelfAdjoint (hA.isSelfAdjoint.map φ)

end TNLean.PEPS.CommutingTorus
