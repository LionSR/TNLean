/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.InteractionPicture
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# An adjoint estimate at a stationary projection

The general conversion from a boundary contraction to its absolute square
loses a square root of the error. In Hastings' construction the projection
is stationary under the full Hamiltonian. Reverse the interaction picture
on this projection and use the small generator on the cutoff subspace.
This gives a linear error for the adjoint and for the absolute square.
Project result for arXiv:0705.2024v4, eq. `last` and the note added,
lines 878–897 and 912–943.
-/

@[expose] public section

open GaussianFilter
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Gaussian average changes a matrix by at most the mean time bound
times the norm of the generator applied to it. -/
theorem norm_gaussianAverage_mul_sub_le (η : ℝ≥0)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (X : Matrix ι ι ℂ) :
    ‖gaussianIntertwiner η A 0 1 * X - X‖ ≤ Real.sqrt (η : ℝ) * ‖A * X‖ := by
  have he : interactionAverage η (-A) A = gaussianIntertwiner η A 0 1 := by
    simp [interactionAverage, gaussianIntertwiner, hermitianUnitaryPath]
  have h₀ : gaussianIntertwiner η (0 : Matrix ι ι ℂ) 0 1 = 1 := by
    simp [gaussianIntertwiner, hermitianUnitaryPath]
  have h := norm_interactionAverage_mul_sub_le η hA.neg hA X X
  rwa [he, neg_add_cancel, h₀, one_mul, sub_self, norm_zero, zero_add, neg_mul, norm_neg] at h

/-- If `G X` approximates a projection `P` and `X` is itself an orthogonal
projection, then `X P` approximates `P` with the same accuracy. -/
theorem norm_mul_projection_sub_le {X P : Matrix ι ι ℂ} (hX : IsStarProjection X)
    (hP : IsStarProjection P) (G : Matrix ι ι ℂ) :
    ‖X * P - P‖ ≤ ‖G * X - P‖ := by
  have he : (G * X - P) * (1 - X) = P * X - P := by
    rw [sub_mul, mul_sub, mul_one, mul_assoc G, hX.isIdempotentElem.eq, sub_self,
      mul_sub, mul_one]
    abel
  have hx : Xᴴ = X := hX.isSelfAdjoint
  have hp : Pᴴ = P := hP.isSelfAdjoint
  rw [← norm_star (X * P - P), star_eq_conjTranspose, conjTranspose_sub, conjTranspose_mul,
    hp, hx, ← he]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hX.one_sub.norm_le)

/-- Reverse the Gaussian intertwiner on a stationary range, then use
a cutoff projection on which the other generator is small. -/
theorem norm_interactionAverage_adjoint_le (η : ℝ≥0)
    {A B P X : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hP : IsStarProjection P) (hX : IsStarProjection X) (hstat : (A + B) * P = 0) :
    ‖(interactionAverage η A B)ᴴ * P - P‖ ≤
      2 * ‖gaussianIntertwiner η (A + B) 0 1 * X - P‖ + Real.sqrt (η : ℝ) * ‖A * X‖ := by
  let F := gaussianIntertwiner η A 0 1
  have he : (interactionAverage η A B)ᴴ = interactionAverage η (A + B) (-B) := by
    rw [interactionAverage, gaussianIntertwiner_conjTranspose η (hA.add hB) hA,
      conjTranspose_one, interactionAverage, add_neg_cancel_right]
  have hrev := norm_interactionAverage_mul_sub_le η (hA.add hB) hB.neg P P
  rw [he]
  rw [add_neg_cancel_right, hstat, norm_zero, mul_zero, add_zero] at hrev
  refine hrev.trans ?_
  have hF : ‖F‖ ≤ 1 := (norm_gaussianIntertwiner_le η hA isHermitian_zero 1).trans
    (IsStarProjection.one _).norm_le
  have h₁ : ‖F * (P - X * P)‖ ≤ ‖X * P - P‖ := by
    rw [norm_sub_rev (X * P)]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  have h₂ : ‖(F * X - X) * P‖ ≤ Real.sqrt (η : ℝ) * ‖A * X‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP.norm_le).trans
      (norm_gaussianAverage_mul_sub_le η hA X))
  have hs : F * P - P = F * (P - X * P) + (F * X - X) * P + (X * P - P) := by
    rw [mul_sub, sub_mul, mul_assoc]
    abel
  change ‖F * P - P‖ ≤ _
  rw [hs]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have h₃ := norm_mul_projection_sub_le hX hP (gaussianIntertwiner η (A + B) 0 1)
  linarith only [h₁, h₂, h₃]

/-- If a contraction and its adjoint approximate the projector on the
required inputs, the absolute square costs at most the sum of the errors. -/
theorem norm_conjTranspose_mul_self_factor_le {U : Matrix ι ι ℂ} (hU : ‖U‖ ≤ 1)
    (P X : Matrix ι ι ℂ) :
    ‖Uᴴ * U * X - P‖ ≤ ‖U * X - P‖ + ‖Uᴴ * P - P‖ := by
  have h : Uᴴ * U * X - P = Uᴴ * (U * X - P) + (Uᴴ * P - P) := by
    rw [mul_sub, mul_assoc]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by rw [← star_eq_conjTranspose, norm_star]; exact hU))

/-- The adjoint of a localized interaction-picture average is controlled
on any stationary projector, with linear dependence on the forward errors. -/
theorem norm_local_interactionAverage_adjoint_le (η : ℝ≥0)
    {A B P X U : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hP : IsStarProjection P) (hX : IsStarProjection X) (hstat : (A + B) * P = 0)
    {ε θ δ : ℝ} (hε : ‖gaussianIntertwiner η (A + B) 0 1 * X - P‖ ≤ ε)
    (hθ : ‖A * X‖ ≤ θ) (hδ : ‖interactionAverage η A B - U‖ ≤ δ) :
    ‖Uᴴ * P - P‖ ≤ 2 * (ε + Real.sqrt (η : ℝ) * θ + δ) := by
  let V := interactionAverage η A B
  have he : Uᴴ * P - P = (U - V)ᴴ * P + (Vᴴ * P - P) := by
    rw [conjTranspose_sub, sub_mul]
    abel
  have h₁ : ‖(U - V)ᴴ * P‖ ≤ δ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP.norm_le).trans ?_)
    rw [← star_eq_conjTranspose, norm_star, norm_sub_rev]
    exact hδ
  have h₂ : ‖Vᴴ * P - P‖ ≤ 2 * ε + Real.sqrt (η : ℝ) * θ :=
    (norm_interactionAverage_adjoint_le η hA hB hP hX hstat).trans (by gcongr)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hd := (norm_nonneg _).trans hδ
  have ht := (norm_nonneg _).trans hθ
  linarith only [hd, mul_nonneg (Real.sqrt_nonneg (η : ℝ)) ht]

end Matrix
