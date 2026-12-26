/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Cohomology.ProjectiveUnitary
public import TNLean.MPS.Symmetry.FixedPoint.TwoSiteBondInteraction
import TNLean.MPS.Symmetry.FixedPoint.BondProductContinuity
import QICLean.Analysis.Projection.MatrixStarProjection
public import TNLean.MPS.Symmetry.FixedPoint.SPTFixedPoint
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Symmetry.FixedPoint.BondProductHamiltonianSymmetry

/-!
# The normalized bond interaction of two direct-sum fixed points

The normalized interpolation of the two maximally entangled bond states of arXiv:1010.3732,
Section II.F.2, `eq:sym:omega-gamma`, gives a two-site interaction on the common physical space of
the direct sum of the two virtual representations. It is an orthogonal projection, depends
continuously on the parameter, and commutes with the on-site symmetry of the direct sum,
`eq:1d-sym:jointsym`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace MPSTensor

/-- The two-site parent interaction of the normalized direct-sum bond.
Source: arXiv:1010.3732, Section II.F.2, `eq:sym:omega-gamma`. -/
noncomputable def normalizedBondInteraction (D₀ D₁ : ℕ) (γ : ℝ) :
    MPOTensor.ChainOperator ((D₀ + D₁) * (D₀ + D₁)) 2 :=
  twoSiteBondInteraction (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    (bondPenalty (normalizedBondInterpolationVector D₀ D₁ γ)))

/-- The normalized bond interaction is an orthogonal projection, including
both endpoints. Source: arXiv:1010.3732, Section II.F.2. -/
theorem normalizedBondInteraction_isStarProjection {D₀ D₁ : ℕ}
    (h₀ : 0 < D₀) (h₁ : 0 < D₁) (γ : ℝ) :
    IsStarProjection (normalizedBondInteraction D₀ D₁ γ) := by
  apply twoSiteBondInteraction_isStarProjection
  have h := bondPenalty_isStarProjection _
    (normalizedBondInterpolationVector_sum_normSq h₀ h₁ γ)
  exact Matrix.isStarProjection_reindex finProdFinEquiv.symm _ h

/-- The normalized two-site interaction depends continuously on the
parameter. Source: arXiv:1010.3732, Section II.F.2, `eq:sym:omega-gamma`. -/
theorem continuous_normalizedBondInteraction {D₀ D₁ : ℕ}
    (h₀ : 0 < D₀) (h₁ : 0 < D₁) :
    Continuous (normalizedBondInteraction D₀ D₁) := by
  apply continuous_matrix
  intro s t
  simp only [normalizedBondInteraction, twoSiteBondInteraction_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (continuous_const.mul ((continuous_apply _).comp
    ((continuous_apply _).comp ((continuous_bondPenalty _).comp
      (continuous_normalizedBondInterpolationVector h₀ h₁))))).mul continuous_const

/-- For a pointwise unitary projective virtual action, the physical action
`U(g) = W_gᵀ ⊗ W_g⁻¹` of the fixed-point tensor as a unitary representation.
Source: arXiv:1010.3732, Section II.F.2, `eq:1d-sym:jointsym`. -/
noncomputable def sptFixedPointUnitaryAction
    {G : Type} [Group G] {D : ℕ}
    {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈
      Matrix.unitaryGroup (Fin D) ℂ) :
    G →* Matrix.unitaryGroup (Fin (D * D)) ℂ :=
  (sptFixedPointAction ρ 1).codRestrict (Matrix.unitaryGroup (Fin (D * D)) ℂ)
    (sptFixedPointAction_mem_unitaryGroup ρ 1 hρ (fun _ => by simp))

open scoped Kronecker in
/-- Each local normalized bond interaction commutes with the two-site
physical symmetry. Source: arXiv:1010.3732, Section II.F.2,
equation eq:1d-sym:jointsym. -/
theorem normalizedBondInteraction_commute_onSite
    {G : Type} [Group G] {D₀ D₁ : ℕ}
    {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (g : G) (γ : ℝ) :
    Commute (normalizedBondInteraction D₀ D₁ γ)
      (Matrix.piKronecker fun _ : Fin 2 ↦ sptFixedPointAction (ρ₀.directSum ρ₁) 1 g) := by
  let ρ := ρ₀.directSum ρ₁
  let X : Matrix (Fin (D₀ + D₁)) (Fin (D₀ + D₁)) ℂ := ρ.X g⁻¹
  let S := Matrix.reindex finProdFinEquiv finProdFinEquiv (Xᴴ ⊗ₖ Xᵀ)
  have hX : X ∈ Matrix.unitaryGroup (Fin (D₀ + D₁)) ℂ :=
    ρ₀.directSum_mem_unitaryGroup ρ₁ g⁻¹ (h₀ g⁻¹) (h₁ g⁻¹)
  have hS : S ∈ Matrix.unitaryGroup (Fin ((D₀ + D₁) * (D₀ + D₁))) ℂ :=
    Matrix.reindex_mem_unitaryGroup finProdFinEquiv (Xᴴ ⊗ₖ Xᵀ)
      (Matrix.kronecker_mem_unitary (Unitary.star_mem hX)
        (Matrix.transpose_mem_unitaryGroup_iff.mpr hX))
  have hfix : S *ᵥ normalizedBondInterpolationVector D₀ D₁ γ =
      normalizedBondInterpolationVector D₀ D₁ γ :=
    normalizedBondInterpolationVector_fixed_directSum
      ρ₀ ρ₁ g⁻¹ γ (h₀ g⁻¹) (h₁ g⁻¹)
  let P := (incomingBondPerm (D₀ + D₁) 2).permMatrix ℂ
  let U : Matrix.unitaryGroup (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2) ℂ :=
    ⟨P, incomingBondPerm_mem_unitaryGroup (D₀ + D₁) 2⟩
  have hlocal :=
    (bondPenaltyAt_commute_sitewise_of_unitary_fixed (N := 2)
      (normalizedBondInterpolationVector D₀ D₁ γ) S hS hfix (by omega)
      (finRotate 2 0)).map (Unitary.conjStarAlgAut ℂ _ U)
  simp only [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose] at hlocal
  have haction : P * Matrix.piKronecker (fun _ : Fin 2 => S) * Pᴴ =
      Matrix.piKronecker fun _ : Fin 2 ↦ sptFixedPointAction ρ 1 g := by
    simpa only [P, S, X,
      Matrix.piKronecker_apply, sptGauge,
      Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup (ρ.X g⁻¹) hX] using
        incomingBondPerm_conj_sptFixedPointAction ρ g 2
  have hBond : P * bondPenaltyAt (normalizedBondInterpolationVector D₀ D₁ γ)
      (by omega) (finRotate 2 0) * Pᴴ = normalizedBondInteraction D₀ D₁ γ := by
    have h := embed_twoSiteBondInteraction_eq_conj (N := 2) (by omega) 0
      (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (bondPenalty (normalizedBondInterpolationVector D₀ D₁ γ)))
    have hw : ManyBody.ringWindow (by omega : 2 ≤ 2) (0 : Fin 2) =
        Function.Embedding.refl (Fin 2) := by
      ext j
      fin_cases j <;> rfl
    rw [hw, ManyBody.placeAlong_refl] at h
    simpa only [normalizedBondInteraction, bondPenaltyAt, P,
      ← Matrix.reindex_symm, Equiv.apply_symm_apply] using h.symm
  rw [haction, hBond] at hlocal
  exact hlocal.symm

end MPSTensor
