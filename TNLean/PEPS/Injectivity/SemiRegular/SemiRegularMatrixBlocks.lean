/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.SemiRegular.BlockMultiplicityRepresentation
import QICLean.Representation.Character.UnitaryAlgebra
import QICLean.Representation.Character.SemiRegularGroupAlgebra
import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import QICLean.Representation.Character.DeltaPositive
import QICLean.Representation.Character.Twirl
import TNLean.PEPS.Injectivity.SemiRegular.UnitarySectorRepresentations

/-!
# Matrix blocks of arbitrary semi-regular representations

Every finite-dimensional unitary representation has positive irreducible dimensions
and positive copy multiplicities, together with an isometric matrix identifying its
original matrices with the corresponding repeated irreducible blocks. The copy
multiplicities are the actual character multiplicities. When the original
representation is semi-regular, retaining one copy of each sector is also semi-regular.

Source: SCP10, arXiv:1001.3807, Section 4.1, Definition 4.5, and Section 7,
lines 2977–3019.
-/

@[expose] public section

noncomputable section
open scoped Matrix Kronecker
namespace TNLean.PEPS
variable {G n : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]

/-- Every finite-dimensional unitary representation has actual irreducible matrix
blocks and positive copy multiplicities. The isometric matrix identifies the
original representation with their repeated direct sum, and each copy count equals
its character multiplicity. Source: SCP10, Section 4.1 and Section 7, lines 2977–3019. -/
theorem exists_unitary_matrix_blocks
    (U : G →* Matrix n n ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup n ℂ) :
    ∃ (K : ℕ) (d m : Fin K → ℕ)
      (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (Q : Matrix n (Σ i, Fin (d i) × Fin (m i)) ℂ),
      (∀ i, 0 < d i) ∧ (∀ i, 0 < m i) ∧
      (∀ i g, D i g ∈ Matrix.unitaryGroup (Fin (d i)) ℂ) ∧
      (∀ i, Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i))) ∧
      (∀ i j, i ≠ j →
        Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i)) ≠
          Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D j))) ∧
      Q.IsIsometry ∧
      (∀ g, U g = Q * blockMultiplicityRepresentation d m D g * Q.conjTranspose) ∧
      ∀ i, Representation.characterMultiplicity (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)
        (Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i))) =
          (m i : ℂ) := by
  classical
  obtain ⟨K, d, m, b, D, hd, hm, hunit, hirr, hcross, hmult, hact⟩ :=
    exists_unitary_sector_representations U hU
  let e : ((k : Fin K) × (Fin (m k) × Fin (d k))) ≃
      ((k : Fin K) × (Fin (d k) × Fin (m k))) :=
    Equiv.sigmaCongrRight fun k => Equiv.prodComm _ _
  let c := b.reindex e
  have hfourier : ∀ g, LinearMap.toMatrix c.toBasis c.toBasis
      (Matrix.toEuclideanLin (U g)) = blockMultiplicityRepresentation d m D g := by
    intro g
    apply toMatrix_eq_repeatedBlocks c (fun k => D k g)
    intro k i j
    simp only [c, OrthonormalBasis.reindex_apply]
    exact hact g k j i
  obtain ⟨Q, hQ, hreg⟩ := orthonormal_matrix_intertwiner
    U (blockMultiplicityRepresentation d m D) c hfourier
  refine ⟨K, d, m, D, Q, hd, hm, hunit, hirr, hcross, hQ, hreg, ?_⟩
  let eU : Representation.Equiv (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)
      (Representation.euclideanMatrixRepresentation U) :=
    Representation.Equiv.mk (WithLp.linearEquiv (2 : ENNReal) ℂ (n → ℂ)).symm
      fun g => by ext x; rfl
  intro i
  simpa only [Representation.characterMultiplicity, ← Representation.char_iso eU]
    using hmult i

omit [Fintype G] in
/-- Removing repeated copies preserves semi-regularity of a unitarily equivalent
representation. A relation among the single-copy blocks also holds among every
repeated block and therefore among the original group operators.
Source: SCP10, Definition 4.5 and Section 7, lines 2977–3019. -/
theorem isSemiRegular_blockMatrixRepresentation_of_intertwiner [Finite G]
    {I : Type*} [Fintype I] [DecidableEq I]
    (U : G →* Matrix n n ℂ) (d m : I → ℕ)
    (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (Q : Matrix n (Σ i, Fin (d i) × Fin (m i)) ℂ)
    (hreg : ∀ g, U g = Q * blockMultiplicityRepresentation d m D g * Q.conjTranspose)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    Representation.IsSemiRegular
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp (blockMatrixRepresentation d D)) := by
  classical
  let := Fintype.ofFinite G
  have hLI := Representation.linearIndependent_of_isSemiRegular
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp U) hSemi
  apply Representation.isSemiRegular_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have hmin : ∑ x : G, c x • blockMatrixRepresentation d D x = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_sum, map_zero]
    simp only [map_smul]
    exact hc
  have hD : ∀ k, ∑ x : G, c x • D k x = 0 := by
    intro k
    ext i j
    have h := congrArg (fun M => M ⟨k, i⟩ ⟨k, j⟩) hmin
    change (∑ x : G, c x • Matrix.blockDiagonal' (fun k => D k x)) ⟨k, i⟩ ⟨k, j⟩ = 0 at h
    simpa only [Matrix.sum_apply, Matrix.smul_apply,
      Matrix.blockDiagonal'_apply_eq, Matrix.zero_apply] using h
  have hrep : ∑ x : G, c x • blockMultiplicityRepresentation d m D x = 0 := by
    ext ⟨k, i, j⟩ ⟨k', i', j'⟩
    change (∑ x : G, c x • Matrix.blockDiagonal'
      (fun k => D k x ⊗ₖ (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ)))
      ⟨k, (i, j)⟩ ⟨k', (i', j')⟩ = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    by_cases hk : k = k'
    · subst k'
      have h := congrArg (fun M => M i i') (hD k)
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply] at h
      simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, smul_eq_mul]
      simp only [smul_eq_mul] at h
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, h, zero_mul]
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hk, smul_zero, Finset.sum_const_zero]
  have hUzero : ∑ x : G, c x • U x = 0 := by
    calc
      _ = Q * (∑ x : G, c x • blockMultiplicityRepresentation d m D x) * Q.conjTranspose := by
        simp only [hreg, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hrep, Matrix.mul_zero, Matrix.zero_mul]
  have hρ : ∑ x : G, c x • (Matrix.toLinAlgEquiv'.toMonoidHom.comp U) x = 0 := by
    change ∑ x : G, c x • Matrix.toLinAlgEquiv' (U x) = 0
    have h := congrArg Matrix.toLinAlgEquiv' hUzero
    simpa only [map_sum, map_smul, map_zero] using h
  exact (Fintype.linearIndependent_iff.mp hLI) c hρ g

/-- A finite-dimensional unitary semi-regular representation determines its positive
irreducible dimensions, positive copy multiplicities, and actual matrix intertwiner.
The resulting single-copy representation is unitary and semi-regular, with no
irreducible enumeration or decomposition assumed as input.
Source: SCP10, Definition 4.5 and Section 7, lines 2977–3019. -/
theorem exists_minimalSemiRegular_matrix
    (U : G →* Matrix n n ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup n ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    ∃ (K : ℕ) (d m : Fin K → ℕ)
      (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (Q : Matrix n (Σ i, Fin (d i) × Fin (m i)) ℂ),
      (∀ i, 0 < d i) ∧ (∀ i, 0 < m i) ∧
      (∀ i g, D i g ∈ Matrix.unitaryGroup (Fin (d i)) ℂ) ∧
      (∀ i, Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i))) ∧
      (∀ i j, i ≠ j →
        Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i)) ≠
          Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D j))) ∧
      Q.IsIsometry ∧
      (∀ g, U g = Q * blockMultiplicityRepresentation d m D g * Q.conjTranspose) ∧
      (∀ i, Representation.characterMultiplicity (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)
        (Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i))) =
          (m i : ℂ)) ∧
      (∀ g, blockMatrixRepresentation d D g ∈ Matrix.unitaryGroup (Σ i, Fin (d i)) ℂ) ∧
      Representation.IsSemiRegular
        (Matrix.toLinAlgEquiv'.toMonoidHom.comp (blockMatrixRepresentation d D)) := by
  obtain ⟨K, d, m, D, Q, hd, hm, hunit, hirr, hcross, hQ, hreg, hmult⟩ :=
    exists_unitary_matrix_blocks U hU
  refine ⟨K, d, m, D, Q, hd, hm, hunit, hirr, hcross, hQ, hreg, hmult, ?_,
    isSemiRegular_blockMatrixRepresentation_of_intertwiner U d m D Q hreg hSemi⟩
  intro g
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change Matrix.blockDiagonal' (fun k => D k g) *
    (Matrix.blockDiagonal' (fun k => D k g))ᴴ = 1
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one (m' := fun k : Fin K => Fin (d k)) using 1
  congr 1
  funext k
  exact Matrix.mem_unitaryGroup_iff.mp (hunit k g)

end TNLean.PEPS
