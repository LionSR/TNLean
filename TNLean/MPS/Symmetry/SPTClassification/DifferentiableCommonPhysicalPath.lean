/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.DifferentiablePath
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalFixedPointPath
import TNLean.MPS.ParentHamiltonian.BoundaryMap.SmoothParentInteraction
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalEndpointPaths
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A differentiable path between two injective tensors with the same factor system

The symmetric gapped path of arXiv:1010.3732, Section II.F.2, between the parent interactions of two
injective tensors whose virtual representations have the same factor system consists of five pieces:
the two polar paths to the isometric tensors, two affine comparisons of parent interactions, and the
interpolation of the entangled bonds. The interaction is an infinitely differentiable function of
the parameter on each piece, so the pieces can be joined to a continuously differentiable path.

## Main results

* `MPSTensor.joinedByDifferentiableGappedPath_of_unitary_common_factor`: the parent interactions of
  the two tensors, included in the common physical space, are joined by a differentiable gapped
  path.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Sections II.C and II.F.2.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open ManyBody MPTensor Set

namespace MPSTensor

/-- The coefficients of the normalized interpolating bond are differentiable functions of the
parameter. arXiv:1010.3732, Section II.F.2, equation `eq:sym:omega-gamma`. -/
theorem contDiff_normalizedBondInterpolationVector_apply {D₀ D₁ : ℕ} (h₀ : 0 < D₀) (h₁ : 0 < D₁)
    {n : WithTop ℕ∞} (x : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    ContDiff ℝ n fun γ ↦ normalizedBondInterpolationVector D₀ D₁ γ x := by
  have hnorm : ContDiff ℝ n fun γ : ℝ ↦
      (Real.sqrt (bondInterpolationSquaredNorm D₀ D₁ γ) : ℂ) := by
    refine Complex.ofRealCLM.contDiff.comp (ContDiff.sqrt ?_ fun γ ↦
      (bondInterpolationSquaredNorm_pos h₀ h₁ γ).ne')
    unfold bondInterpolationSquaredNorm
    fun_prop
  have hentry (i j : Fin (D₀ + D₁)) :
      ContDiff ℝ n fun γ ↦ bondInterpolationMatrix D₀ D₁ γ i j := by
    simp only [bondInterpolationMatrix, Matrix.diagonal_apply]
    split_ifs
    · simp only [bondInterpolationWeight]
      cases finSumFinEquiv.symm i
      · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
      · exact Complex.ofRealCLM.contDiff
    · exact contDiff_const
  exact (hnorm.inv fun γ ↦ by
    exact_mod_cast (Real.sqrt_pos.2 (bondInterpolationSquaredNorm_pos h₀ h₁ γ)).ne').mul
      (hentry _ _)

/-- The two-site interaction of the normalized interpolating bond is a differentiable function of
the parameter. -/
theorem contDiff_normalizedBondInteraction {D₀ D₁ : ℕ} (h₀ : 0 < D₀) (h₁ : 0 < D₁)
    {n : WithTop ℕ∞} : ContDiff ℝ n (normalizedBondInteraction D₀ D₁) := by
  refine contDiffOn_univ.mp (contDiffOn_matrix fun s t ↦ contDiffOn_univ.mpr ?_)
  simp only [normalizedBondInteraction, twoSiteBondInteraction_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, bondPenalty, bondVectorProjection, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  exact (contDiff_const.mul (contDiff_const.sub
    ((contDiff_normalizedBondInterpolationVector_apply h₀ h₁ _).mul
      (Complex.conjCLE.contDiff.comp
        (contDiff_normalizedBondInterpolationVector_apply h₀ h₁ _))))).mul contDiff_const

/-- The interaction of the interpolating bond in the common physical space is a differentiable
function of the parameter. -/
theorem contDiff_commonPhysicalNormalizedBondInteraction {D₀ D₁ : ℕ} (h₀ : 0 < D₀) (h₁ : 0 < D₁)
    (d₀ d₁ : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (commonPhysicalNormalizedBondInteraction D₀ D₁ d₀ d₁) := by
  set E := Matrix.piKronecker fun _ : Fin 2 ↦
    commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁
  let L : MPOTensor.ChainOperator ((D₀ + D₁) * (D₀ + D₁)) 2 →ₗ[ℝ]
      MPOTensor.ChainOperator (((D₀ + D₁) * (D₀ + D₁) + d₀) + d₁) 2 :=
    (singleKrausMap E).restrictScalars ℝ
  exact contDiff_const.sub ((LinearMap.toContinuousLinearMap L).contDiff.comp
    (contDiff_const.sub (contDiff_normalizedBondInteraction h₀ h₁)))

/-- **Two injective tensors with the same factor system are joined by a differentiable gapped
path.** Let the on-site symmetries act on the injective tensors `A₀` and `A₁` by conjugation with
unitary projective representations with the same factor system. Then the parent interactions of the
two tensors, included in the common physical space, are joined by a continuously differentiable
path of symmetric interactions with a uniform gap. arXiv:1010.3732, Section II.F.2. -/
theorem joinedByDifferentiableGappedPath_of_unitary_common_factor
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hCov₀ : ∀ g, rotatePhysical (U₀ g) A₀ =
      fun i ↦ (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ)ᴴ)
    (hCov₁ : ∀ g, rotatePhysical (U₁ g) A₁ =
      fun i ↦ (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ) :
    JoinedByDifferentiableGappedPath (commonSptPhysicalAction ρ₀ ρ₁ h₀ h₁ U₀ U₁)
      (LinearMap.toMatrix' (parentInteraction
        (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) 2))
      (LinearMap.toMatrix' (parentInteraction
        (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) 2)) := by
  have hD₀ := NeZero.pos D₀
  have hD₁ := NeZero.pos D₁
  have haffine (A B : MPOTensor.ChainOperator (((D₀ + D₁) * (D₀ + D₁) + d₀) + d₁) 2) :
      ContDiffOn ℝ 1 (fun γ : ℝ ↦ A + γ • (B - A)) (Icc 0 1) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  have hpolar₀ : JoinedByDifferentiableGappedPath _ _ _ :=
    ⟨commonPhysicalLeftPolarGappedPath ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀,
      contDiffOn_parentInteraction_rotatePhysical_polarDeformation hA₀ _
        (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hA₀)⟩
  have hpolar₁ : JoinedByDifferentiableGappedPath _ _ _ :=
    ⟨commonPhysicalRightPolarGappedPath ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁,
      contDiffOn_parentInteraction_rotatePhysical_polarDeformation hA₁ _
        (commonPhysicalEmbeddingRight_isometry d₀ D₀ hA₁)⟩
  have hcomp₀ : JoinedByDifferentiableGappedPath _ _ _ :=
    ⟨commonPhysicalLeftParentComparisonPath ρ₀ ρ₁ hD₀ hD₁ h₀ h₁ U₀ U₁, haffine _ _⟩
  have hcomp₁ : JoinedByDifferentiableGappedPath _ _ _ :=
    ⟨commonPhysicalRightParentComparisonPath ρ₀ ρ₁ hD₀ hD₁ h₀ h₁ U₀ U₁, haffine _ _⟩
  have hbond : JoinedByDifferentiableGappedPath _ _ _ :=
    ⟨commonPhysicalNormalizedBondGappedPath ρ₀ ρ₁ hD₀ hD₁ h₀ h₁ U₀ U₁,
      (contDiff_commonPhysicalNormalizedBondInteraction hD₀ hD₁ d₀ d₁).contDiffOn⟩
  exact (((hpolar₀.symm.trans hcomp₀.symm).trans hbond).trans hcomp₁).trans hpolar₁

end MPSTensor
