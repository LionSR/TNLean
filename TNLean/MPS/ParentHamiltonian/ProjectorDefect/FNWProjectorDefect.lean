/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ProjectorDefect.FNWLowerBoundary
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
import TNLean.MPS.Transfer.Primitivity.Definitions
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.OverlappingWindows
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The FNW 1992 projector estimate

Fannes--Nachtergaele--Werner, *Communications in Mathematical Physics* 144 (1992), Lemma 6.2,
bounds the projection defect of two overlapping intervals by \(a(m)(1+a(m))/a_-(m)\), where
\(a(m)\) is the mixing quantity and \(a_-(m)\) the lower boundary constant of the overlap.
Equation (5.9) says that the boundary map of the overlap is isometric up to the relative error
\(a(m)\) for the \(\rho\)-weighted inner product, so the estimate for overlapping intervals applies
with one sector. It gives the smaller coefficient \(a(m)/a_-(m)\), from which the published one
follows.
-/

@[expose] public section

open MPTensor

open scoped BigOperators ComplexOrder Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- FNW 1992, Lemma 6.2, with the coefficient \(a(m)/a_-(m)\) in place of
\(a(m)(1+a(m))/a_-(m)\). The outer lengths are arbitrary. -/
theorem wholeIncrement_groundProjection_defect_le_mixing_div_lower [NeZero D]
    (ρ : Mat) (hρ : ρ.PosDef) (htr : Matrix.trace ρ = 1)
    (A : MPTensor α (Fin D)) (hρfix : Kraus.mapLM A ρ = ρ) {L m : ℕ}
    (hInj : Kraus.IsNBlkInjective A L) (hLm : L ≤ m) (r ℓ : ℕ) :
    ‖(reassocTailBoundaryMapES A r m ℓ).range.starProjection ∘L
          (leftBoundaryMapES A (r + m) ℓ).range.starProjection -
        ((groundSpace A (r + m + ℓ)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection‖ ≤
      fnwMixingQuantity ρ hρ A m / fnwLowerBoundaryConstant ρ hρ A m := by
  classical
  weighted_matrix_instances (Fin D) ρ hρ
  have hF (X : Mat) : fnwBoundaryMapCLM ρ hρ A m X =
      physicalSiteReverseES m (WithLp.toLp 2 (groundSpaceMap A m X)) := by
    rw [fnwBoundaryMapCLM_eq_physicalSiteReverseES_comp]
    rfl
  refine norm_overlapping_groundProjection_defect_le A r m ℓ (ι := Unit) (dim := fun _ ↦ D)
    (fun _ ↦ 1) (by simp) (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ hρ)
    (fun _ u ↦ Kraus.evalWord A (List.ofFn u)) (by simp) (LinearMap.id : Mat →ₗ[ℂ] Mat) ?_
    (fnwMixingQuantity_nonneg ρ hρ A m)
    (fnwLowerBoundaryConstant_pos_of_isNBlkInjective_of_le ρ hρ A hρfix hInj hLm) ?_ ?_
  · intro X Y
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
    rfl
  · intro X Y
    have h := norm_inner_fnwBoundaryMapCLM_sub_rhoWeighted_le_fnwMixingQuantity ρ hρ htr A m X Y
    rwa [hF, hF, LinearIsometryEquiv.inner_map_map] at h
  · intro X
    have h := fnwLowerBoundaryConstant_mul_norm_sq_le ρ hρ A m X
    rwa [hF, LinearIsometryEquiv.norm_map] at h

/-- Fixed-length FNW Lemma 6.2 in whole-increment coordinates. The prefix length
is unrestricted: the Hilbert-space estimate holds at the zero endpoint, so
imposing the source's positivity there would only weaken the statement. The
positivity hypothesis on the spectator length retains the source statement. The
right-hand side displays the separate linear and quadratic source terms. -/
theorem wholeIncrement_groundProjection_defect_le_fnw [NeZero D]
    (ρ : Mat) (hρ : ρ.PosDef) (htr : Matrix.trace ρ = 1)
    (A : MPTensor α (Fin D)) (hρfix : Kraus.mapLM A ρ = ρ) {L m : ℕ}
    (hInj : Kraus.IsNBlkInjective A L) (hLm : L ≤ m)
    (r ℓ : ℕ) :
    ‖(reassocTailBoundaryMapES A r m ℓ).range.starProjection ∘L
          (leftBoundaryMapES A (r + m) ℓ).range.starProjection -
        ((groundSpace A (r + m + ℓ)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection‖ ≤
      fnwMixingQuantity ρ hρ A m /
          fnwLowerBoundaryConstant ρ hρ A m +
        fnwMixingQuantity ρ hρ A m ^ 2 /
          fnwLowerBoundaryConstant ρ hρ A m := by
  refine (wholeIncrement_groundProjection_defect_le_mixing_div_lower
    ρ hρ htr A hρfix hInj hLm r ℓ).trans (le_add_of_nonneg_right ?_)
  have := fnwLowerBoundaryConstant_pos_of_isNBlkInjective_of_le ρ hρ A hρfix hInj hLm
  positivity

/-- The factored coefficient in FNW 1992, Lemma 6.2. -/
theorem wholeIncrement_groundProjection_defect_le_fnw_factored [NeZero D]
    (ρ : Mat) (hρ : ρ.PosDef) (htr : Matrix.trace ρ = 1)
    (A : MPTensor α (Fin D)) (hρfix : Kraus.mapLM A ρ = ρ) {L m : ℕ}
    (hInj : Kraus.IsNBlkInjective A L) (hLm : L ≤ m)
    (r ℓ : ℕ) :
    ‖(reassocTailBoundaryMapES A r m ℓ).range.starProjection ∘L
          (leftBoundaryMapES A (r + m) ℓ).range.starProjection -
        ((groundSpace A (r + m + ℓ)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection‖ ≤
      fnwMixingQuantity ρ hρ A m *
          (1 + fnwMixingQuantity ρ hρ A m) /
        fnwLowerBoundaryConstant ρ hρ A m := by
  rw [show fnwMixingQuantity ρ hρ A m *
      (1 + fnwMixingQuantity ρ hρ A m) /
        fnwLowerBoundaryConstant ρ hρ A m =
      fnwMixingQuantity ρ hρ A m /
          fnwLowerBoundaryConstant ρ hρ A m +
        fnwMixingQuantity ρ hρ A m ^ 2 /
          fnwLowerBoundaryConstant ρ hρ A m by ring]
  exact wholeIncrement_groundProjection_defect_le_fnw
    ρ hρ htr A hρfix hInj hLm r ℓ

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A primitive MPS admits a positive interaction length after which the
fixed-length FNW Lemma 6.2 estimate holds for every prefix length and every
positive spectator length. -/
theorem exists_wholeIncrement_groundProjection_defect_le_fnw
    [NeZero D] {ρ : Mat} {A : MPTensor α (Fin D)} (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (hρ : ρ.PosDef) (htr : Matrix.trace ρ = 1) :
    ∃ L : ℕ, 0 < L ∧ Kraus.IsNBlkInjective A L ∧
      ∀ m : ℕ, L ≤ m → ∀ r ℓ : ℕ, 0 < ℓ →
      ‖(reassocTailBoundaryMapES A r m ℓ).range.starProjection ∘L
            (leftBoundaryMapES A (r + m) ℓ).range.starProjection -
          ((groundSpace A (r + m + ℓ)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection‖ ≤
        fnwMixingQuantity ρ hρ A m /
            fnwLowerBoundaryConstant ρ hρ A m +
          fnwMixingQuantity ρ hρ A m ^ 2 /
            fnwLowerBoundaryConstant ρ hρ A m := by
  obtain ⟨L, hL, hInj⟩ := isNormal_of_hasComplementaryFixedPointGap_with_posDef hP hρ
  refine ⟨L, hL, hInj, fun m hLm r ℓ hℓ ↦ ?_⟩
  exact wholeIncrement_groundProjection_defect_le_fnw
    ρ hρ htr A hP.fixedPoint_is_fixed hInj hLm r ℓ

end Kraus.HasComplementaryFixedPointGap
