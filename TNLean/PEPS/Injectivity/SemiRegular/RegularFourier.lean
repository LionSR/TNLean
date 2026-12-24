/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Character.UnitaryAlgebra
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import QICLean.Representation.Character.DeltaPositive
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import TNLean.PEPS.Injectivity.SemiRegular.UnitarySectorRepresentations

/-!
# Orthonormal Fourier rows of the finite regular representation

The actual regular permutation matrices have an orthonormal decomposition into
irreducible rows. The multiplicity of each irreducible row equals its dimension.
The proof transports the regular character identity from Mathlib’s group algebra
representation and applies the unitary matrix-block decomposition.
Source: SCP10, Section 4.1 and Section 7, lines 2992–3019.
-/

@[expose] public section

open scoped Matrix Kronecker
namespace TNLean.PEPS
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The group algebra and the standard Hilbert-space regular matrices are equivalent
as representations. Source: SCP10, Section 4.1. -/
noncomputable def leftRegularEuclideanMatrixEquiv :
    (Representation.leftRegular ℂ G).Equiv
      (Representation.euclideanMatrixRepresentation (leftRegularMatrix G)) :=
  leftRegularMatrixEquiv.trans
    (Representation.Equiv.mk (WithLp.linearEquiv (2 : ENNReal) ℂ (G → ℂ)).symm
      fun g => by ext x; rfl)

/-- The actual Hilbert-space regular representation has inverse adjoints.
Source: SCP10, regular accessible coordinates, lines 1765–1920. -/
theorem leftRegularEuclidean_adjoint (g : G) :
    LinearMap.adjoint
        (Representation.euclideanMatrixRepresentation (leftRegularMatrix G) g) =
      Representation.euclideanMatrixRepresentation (leftRegularMatrix G) g⁻¹ := by
  change LinearMap.adjoint (Matrix.toEuclideanLin (leftRegularMatrix G g)) =
    Matrix.toEuclideanLin (leftRegularMatrix G g⁻¹)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  apply left_inv_eq_right_inv
    (show (leftRegularMatrix G g).conjTranspose * leftRegularMatrix G g = 1 from ?_)
  · rw [← map_mul, mul_inv_cancel, map_one]
  · apply (Matrix.mem_unitaryGroup_iff').mp
    change Matrix.permMatrixHom (MulAction.toPermHom G G g) ∈ _
    rw [Matrix.permMatrixHom_apply]
    exact ((MulAction.toPermHom G G g)⁻¹).permMatrix_mem_unitaryGroup

/-- An actual unitary Fourier basis of the regular matrices, with row then multiplicity
coordinates and multiplicities equal to irreducible dimensions. Source: SCP10,
Section 7, lines 2992–3019. -/
theorem exists_unitary_leftRegular_fourier :
    ∃ (K : ℕ) (d : Fin K → ℕ)
      (b : OrthonormalBasis ((k : Fin K) × (Fin (d k) × Fin (d k))) ℂ
        (EuclideanSpace ℂ G))
      (D : ∀ k, G →* Matrix (Fin (d k)) (Fin (d k)) ℂ),
      (∀ k, 0 < d k) ∧
      (∀ k g, D k g ∈ Matrix.unitaryGroup (Fin (d k)) ℂ) ∧
      (∀ k, Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k))) ∧
      (∀ k k', k ≠ k' →
        Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k)) ≠
          Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k'))) ∧
      ∀ g, LinearMap.toMatrix b.toBasis b.toBasis
        (Representation.euclideanMatrixRepresentation (leftRegularMatrix G) g) =
        Matrix.blockDiagonal' (fun k => D k g ⊗ₖ
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℂ)) := by
  classical
  have hU : ∀ g, leftRegularMatrix G g ∈ Matrix.unitaryGroup G ℂ := by
    intro g
    change Matrix.permMatrixHom (MulAction.toPermHom G G g) ∈ _
    rw [Matrix.permMatrixHom_apply]
    exact ((MulAction.toPermHom G G g)⁻¹).permMatrix_mem_unitaryGroup
  obtain ⟨K, d, m, b, D, hd, -, hunit, hirr, hcross, hmult, hact⟩ :=
    exists_unitary_sector_representations (leftRegularMatrix G) hU
  obtain rfl : d = m := by
    funext k
    have h := hmult k
    rw [Representation.characterMultiplicity,
      ← Representation.char_iso (leftRegularEuclideanMatrixEquiv (G := G)),
      ← Representation.characterMultiplicity, Representation.characterMultiplicity_leftRegular,
      Representation.char_one, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact_mod_cast h
  let e : ((k : Fin K) × (Fin (d k) × Fin (d k))) ≃
      ((k : Fin K) × (Fin (d k) × Fin (d k))) :=
    Equiv.sigmaCongrRight fun k => Equiv.prodComm _ _
  let c := b.reindex e
  refine ⟨K, d, c, D, hd, hunit, hirr, hcross, ?_⟩
  intro g
  apply toMatrix_eq_repeatedBlocks
  intro k i j
  simpa [c, e] using hact g k j i
end TNLean.PEPS
