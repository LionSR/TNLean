/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import QICLean.Analysis.Topology.MatrixConjugatorPath
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance
import TNLean.MPS.Tensor.Physical.BlockedPolar

/-!
# The virtual class along a continuous path of injective tensors

Let `A_t` be a continuous path of one-site injective tensors of fixed bond dimension, all symmetric
under the same on-site action. The class in `H²(G, ℂˣ)` of the virtual action at `t = 1` equals the
class at `t = 0`. No spectral gap is assumed, and the action need not be unitary.

The virtual action of `g` at `t` determines conjugation by a matrix `X_t(g)`, and this conjugation
depends continuously on `t`, since the coefficients of a matrix in the letters of `A_t` do. A
continuous path of conjugations has a continuous path of matrices. So the virtual representations
can be chosen continuous in `t`, for each group element separately, and
`MPSTensor.cohomologousTo_of_continuous_projectivePath` applies.

**Scope restriction (fixed bond dimension and exact tensor symmetry):** This is the first case of
the separation argument of arXiv:1010.3732, Section II.F.2, lines 1000–1063. The statement for
gapped Hamiltonians, with no tensors along the path, is `MPSTensor.cohomologousTo_of_gappedPath`;
see `docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.
-/

public section

open MPTensor
open scoped Matrix ScalarCohomology ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- **The class is constant along a continuous path of injective tensors.** Let `A_t`, `t ∈ [0,1]`,
be a continuous path of one-site injective tensors of fixed positive bond dimension with exact
on-site symmetry under one action `U`. Virtual representations of the symmetry on `A_0` and on
`A_1` have the same class in `H²(G, ℂˣ)`. Source: arXiv:1010.3732, Section II.F.2,
lines 1000–1063. -/
theorem cohomologousTo_of_continuous_isOnSiteSymmetric_tensorPath
    {G : Type} [Group G] (hD : 0 < D)
    (A : unitInterval → MPSTensor d D) (hA : Continuous A)
    (hInj : ∀ t, Kraus.IsInjective (A t))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hSym : ∀ t, IsOnSiteSymmetric (A t) U)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D) ω₁)
    (hρ₀ : ∀ g i, twistedTensor (A 0) U g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A 0 i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (hρ₁ : ∀ g i, twistedTensor (A 1) U g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A 1 i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ hD)) := by
  -- the coefficients of a matrix in the letters of `A t`
  let P (t : unitInterval) := physicalMatrix (A t)
  let C (t : unitInterval) := ((P t)ᴴ * P t)⁻¹ * (P t)ᴴ
  have hP : Continuous P := continuous_pi fun i ↦ continuous_pi fun p ↦
    ((continuous_apply i).comp hA).matrix_elem p.1 p.2
  have hdet (t : unitInterval) : ((P t)ᴴ * P t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self (P t)
      (injective_physicalMatrix_mulVec_of_isInjective (hInj t))).isUnit).ne_zero
  have hC : Continuous C := by
    have hG : Continuous fun t ↦ (P t)ᴴ * P t := hP.matrix_conjTranspose.matrix_mul hP
    refine Continuous.matrix_mul ?_ hP.matrix_conjTranspose
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hG.matrix_det.inv₀ hdet).smul hG.matrix_adjugate
  have hrec (t : unitInterval) (M : Matrix (Fin D) (Fin D) ℂ) :
      ∑ i, (∑ p, M p.1 p.2 * C t p i) • A t i = M := by
    have hCP : C t * P t = 1 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet t).isUnit]
    ext a b
    have h := fun q ↦ congrFun (congrFun hCP q) (a, b)
    simp only [Matrix.mul_apply] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q _ ↦ congrArg _ (h q)).trans ?_
    simp [Matrix.one_apply]
  have hX (g : G) : ∃ X : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous X ∧
      (∀ t, (X t).det ≠ 0) ∧ ∀ t i, twistedTensor (A t) U g i * X t = X t * A t i := by
    have hB : Continuous fun t ↦ twistedTensor (A t) U g :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const (y := U g i j)).smul ((continuous_apply j).comp hA)
    choose Y hY using fun t ↦ gaugeEquiv_twistedTensor_of_isNormal (hInj t).isNormal (hSym t) g
    have hα (t : unitInterval) (M : Matrix (Fin D) (Fin D) ℂ) :
        ∑ i, (∑ p, M p.1 p.2 * C t p i) • twistedTensor (A t) U g i =
          Y t * M * ((Y t)⁻¹ : GL (Fin D) ℂ) := by
      conv_rhs => rw [← hrec t M]
      simp only [hY, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    obtain ⟨X, hXc, hXd, hXi⟩ := Matrix.exists_continuous_conjugator_path hD
      (fun t M ↦ ∑ i, (∑ p, M p.1 p.2 * C t p i) • twistedTensor (A t) U g i)
      (fun M ↦ continuous_finsetSum _ fun i _ ↦ (continuous_finsetSum _ fun p _ ↦
        continuous_const.mul (hC.matrix_elem p i)).smul ((continuous_apply i).comp hB))
      (fun t ↦ ⟨Y t, hα t⟩)
    refine ⟨X, hXc, hXd, fun t i ↦ ?_⟩
    rw [← hXi t (A t i), hα, ← hY t i]
  choose X hXc hXd hXi using hX
  choose ω ρ hρ hCov using fun t ↦ exists_projectiveRepresentation_of_virtual_covariance (A t)
    (hInj t).isNormal U (fun g ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (X g t) (hXd g t))
    fun g i ↦
      (Units.eq_mul_inv_iff_mul_eq _).mpr (hXi g t i)
  have hpath := cohomologousTo_of_continuous_projectivePath hD ρ fun g ↦ by
    simpa only [hρ, Matrix.GeneralLinearGroup.val_mkOfDetNeZero] using hXc g⁻¹
  exact (cohomologousTo_of_isNormal (A 1) (hInj 1).isNormal U hD (hCov 1) hρ₁).trans
    (hpath.trans (cohomologousTo_of_isNormal (A 0) (hInj 0).isNormal U hD hρ₀ (hCov 0)))

end MPSTensor
