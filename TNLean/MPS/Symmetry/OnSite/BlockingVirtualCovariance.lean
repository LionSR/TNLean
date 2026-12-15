/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Physical.Blocking
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum

/-!
# Exact virtual covariance under common physical blocking

A common physical blocking replaces the on-site action by its tensor power.
The virtual representation itself is unchanged, so its factor system is
unchanged. The statements allow any block length; a positive length is needed
only in later applications to periodic coefficients and injectivity.

Source context: arXiv:1010.3732, Appendix C, lines 2653–2717, and
arXiv:1606.00608, lines 318–344.
-/


set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true
open scoped Matrix

namespace MPSTensor

/-- The tensor-power on-site unitary representation in the blocked physical
coordinates. Source context: arXiv:1606.00608, lines 318–344. -/
noncomputable def blockUnitaryPhysicalAction
    {G : Type*} [Monoid G] {α : Type*} [Fintype α] [DecidableEq α]
    (U : G →* Matrix.unitaryGroup α ℂ) (L : ℕ) :
    G →* Matrix.unitaryGroup (Fin L → α) ℂ where
  toFun g := ⟨Matrix.piKronecker fun _ : Fin L ↦ (U g : Matrix α α ℂ),
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦ (U g).property⟩
  map_one' := by
    apply Subtype.ext
    change (Matrix.piKronecker fun _ : Fin L ↦ (U 1 : Matrix α α ℂ)) = 1
    rw [map_one]
    exact Matrix.piKronecker_one
  map_mul' g h := by
    apply Subtype.ext
    change (Matrix.piKronecker fun _ : Fin L ↦ (U (g * h) : Matrix α α ℂ)) =
      (Matrix.piKronecker fun _ : Fin L ↦ (U g : Matrix α α ℂ)) *
        (Matrix.piKronecker fun _ : Fin L ↦ (U h : Matrix α α ℂ))
    rw [map_mul]
    exact (Matrix.piKronecker_mul _ _).symm

/-- A unitary projective virtual action implements the blocked on-site
symmetry with exactly the same factor system. Source context:
arXiv:1010.3732, Appendix C, lines 2653–2717. -/
theorem rotatePhysical_block_of_unitary_virtual_covariance
    {G : Type} [Group G] {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (A : MPTensor α (Fin D)) (U : G →* Matrix.unitaryGroup α ℂ) {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (hCov : ∀ g, rotatePhysical (U g) A = fun i =>
      (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ) (L : ℕ) :
    ∀ g, rotatePhysical (blockUnitaryPhysicalAction U L g) (Kraus.block A L) =
      fun i => (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * Kraus.block A L i *
        (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  intro g
  funext i
  have h := twistedTensor_block_eq_gauge
    (U := (Matrix.unitaryGroup α ℂ).subtype.comp U) (g := g) (R := ρ.X g⁻¹)
    (fun i => by
      rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hρ g⁻¹)]
      exact congrFun (hCov g) i) L i
  rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hρ g⁻¹)] at h
  exact h

end MPSTensor
