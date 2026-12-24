/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Representation.Character.UnitaryAlgebra
public import QICLean.Representation.Character.DeltaPositive
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite

/-!
# Unitary representations as repeated irreducible matrix sectors

A finite-dimensional unitary representation has an orthonormal basis in which it acts by
irreducible unitary matrices, one for each character, each repeated as often as its character
multiplicity. The regular representation and the semi-regular representations of the string-net
comparison are both read off from this decomposition.

Source: SCP10, arXiv:1001.3807, Section 4.1 and Section 7, lines 2977–3019.
-/

@[expose] public section

noncomputable section
open scoped Matrix Kronecker
namespace TNLean.PEPS

/-- Representations with equal matrices in an orthonormal basis are intertwined by the isometry
whose columns are the basis vectors. -/
theorem orthonormal_matrix_intertwiner
    {G n K : Type*} [Group G] [Fintype n] [DecidableEq n]
    [Fintype K] [DecidableEq K]
    (U : G →* Matrix n n ℂ) (L : G →* Matrix K K ℂ)
    (b : OrthonormalBasis K ℂ (EuclideanSpace ℂ n))
    (hb : ∀ g, LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin (U g)) = L g) :
    ∃ Q : Matrix n K ℂ, Q.IsIsometry ∧ ∀ g, U g = Q * L g * Q.conjTranspose := by
  let c := EuclideanSpace.basisFun n ℂ
  let Q := c.toBasis.toMatrix b
  have hQ : Q.IsIsometry := c.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hInv : Q.conjTranspose = b.toBasis.toMatrix c := by
    calc
      _ = (b.toBasis.toMatrix c * Q) * Q.conjTranspose := by
        rw [show b.toBasis.toMatrix c * Q = 1 from
          Module.Basis.toMatrix_mul_toMatrix_flip b.toBasis c.toBasis, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc, c.toMatrix_orthonormalBasis_self_mul_conjTranspose b,
          Matrix.mul_one]
  refine ⟨Q, hQ, ?_⟩
  intro g
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    c.toBasis b.toBasis c.toBasis b.toBasis (Matrix.toEuclideanLin (U g))
  rw [hb] at h
  rw [hInv]
  simpa only [Q, c, OrthonormalBasis.coe_toBasis, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin] using h.symm

variable {G n : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]

/-- A finite-dimensional unitary representation has an orthonormal basis of irreducible rows on
which it acts by pairwise inequivalent irreducible unitary matrix representations, the number of
rows of a sector being its character multiplicity. Source: SCP10, Section 4.1. -/
theorem exists_unitary_sector_representations
    (U : G →* Matrix n n ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup n ℂ) :
    ∃ (K : ℕ) (d m : Fin K → ℕ)
      (b : OrthonormalBasis ((k : Fin K) × (Fin (m k) × Fin (d k))) ℂ
        (EuclideanSpace ℂ n))
      (D : ∀ k, G →* Matrix (Fin (d k)) (Fin (d k)) ℂ),
      (∀ k, 0 < d k) ∧ (∀ k, 0 < m k) ∧
      (∀ k g, D k g ∈ Matrix.unitaryGroup (Fin (d k)) ℂ) ∧
      (∀ k, Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k))) ∧
      (∀ k k', k ≠ k' →
        Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k)) ≠
          Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k'))) ∧
      (∀ k, Representation.characterMultiplicity
        (Representation.euclideanMatrixRepresentation U)
        (Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k))) =
          (m k : ℂ)) ∧
      ∀ g k i j, Representation.euclideanMatrixRepresentation U g
        (b ⟨k, (i, j)⟩) = ∑ j', D k g j' j • b ⟨k, (i, j')⟩ := by
  classical
  obtain ⟨K, d, m, b, S, hd, hm, hspan, hirr, hcross, _hdim, hmult, hact⟩ :=
    Representation.exists_unitary_character_matrix_blocks U hU
  have hUadj : ∀ g, LinearMap.adjoint (Representation.euclideanMatrixRepresentation U g) =
      Representation.euclideanMatrixRepresentation U g⁻¹ := by
    intro g
    change LinearMap.adjoint (Matrix.toEuclideanLin (U g)) = Matrix.toEuclideanLin (U g⁻¹)
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    apply left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.mp (hU g))
    rw [← map_mul, mul_inv_cancel, map_one]
  let i₀ : ∀ k, Fin (m k) := fun k => ⟨0, hm k⟩
  have hlin : ∀ k, LinearIndependent ℂ (fun j => b ⟨k, (i₀ k, j)⟩) :=
    fun k => b.orthonormal.linearIndependent.comp (fun j => ⟨k, (i₀ k, j)⟩)
      (by intro j j' h; simpa using h)
  let rb : ∀ k, Module.Basis (Fin (d k)) ℂ (S k (i₀ k)).toSubmodule := fun k =>
    (Module.Basis.span (hlin k)).map (LinearEquiv.ofEq _ _ (hspan k (i₀ k)).symm)
  have hrb : ∀ k j, (rb k j : EuclideanSpace ℂ n) = b ⟨k, (i₀ k, j)⟩ := by
    intro k j
    dsimp only [rb]
    rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]
  have horth : ∀ k, Orthonormal ℂ (rb k) := by
    intro k
    rw [orthonormal_iff_ite]
    intro j j'
    change inner ℂ (rb k j : EuclideanSpace ℂ n) (rb k j' : EuclideanSpace ℂ n) = _
    rw [hrb, hrb]
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_self_left,
      true_and, eq_self] using orthonormal_iff_ite.mp b.orthonormal
        ⟨k, (i₀ k, j)⟩ ⟨k, (i₀ k, j')⟩
  let ob : ∀ k, OrthonormalBasis (Fin (d k)) ℂ (S k (i₀ k)).toSubmodule :=
    fun k => (rb k).toOrthonormalBasis (horth k)
  let D : ∀ k, G →* Matrix (Fin (d k)) (Fin (d k)) ℂ :=
    fun k => (LinearMap.toMatrixAlgEquiv (ob k).toBasis).toMonoidHom.comp
      (S k (i₀ k)).toRepresentation
  have he : ∀ k, Nonempty ((S k (i₀ k)).toRepresentation.Equiv
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D k))) := by
    intro k
    refine ⟨Representation.Equiv.mk (ob k).toBasis.equivFun fun g => ?_⟩
    apply LinearMap.ext
    intro x
    exact (LinearMap.toMatrix_mulVec_repr (ob k).toBasis (ob k).toBasis
      ((S k (i₀ k)).toRepresentation g) x).symm
  have hDunit : ∀ k g, D k g ∈ Matrix.unitaryGroup (Fin (d k)) ℂ := by
    intro k g
    have hstar : star (D k g) = D k g⁻¹ := by
      change (LinearMap.toMatrix (ob k).toBasis (ob k).toBasis
        ((S k (i₀ k)).toRepresentation g))ᴴ = _
      rw [← LinearMap.toMatrix_adjoint (ob k) (ob k),
        Representation.adjoint_subrepresentation_of_unitary _ hUadj]
      rfl
    rw [Matrix.mem_unitaryGroup_iff', hstar, ← map_mul, inv_mul_cancel, map_one]
  have hDact : ∀ g k i j, Representation.euclideanMatrixRepresentation
      U g (b ⟨k, (i, j)⟩) =
        ∑ j', D k g j' j • b ⟨k, (i, j')⟩ := by
    intro g
    obtain ⟨B, hB⟩ := hact g
    have hDB : ∀ k, D k g = B k := by
      intro k
      ext j' j
      change LinearMap.toMatrix (ob k).toBasis (ob k).toBasis
        ((S k (i₀ k)).toRepresentation g) j' j = B k j' j
      rw [LinearMap.toMatrix_apply]
      have hvec : (S k (i₀ k)).toRepresentation g ((ob k).toBasis j) =
          ∑ l, B k l j • (ob k).toBasis l := by
        apply Subtype.ext
        change Representation.euclideanMatrixRepresentation U g
          ((ob k).toBasis j : EuclideanSpace ℂ n) = _
        simpa only [ob, Module.Basis.coe_toOrthonormalBasis, OrthonormalBasis.coe_toBasis,
          Submodule.coe_sum, Submodule.coe_smul, hrb] using hB k (i₀ k) j
      rw [hvec]
      simp only [OrthonormalBasis.coe_toBasis, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_self, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    intro k i j
    rw [hDB]
    exact hB k i j
  refine ⟨K, d, m, b, D, hd, hm, hDunit, ?_, ?_, ?_, hDact⟩
  · intro k
    obtain ⟨e⟩ := he k
    exact (irreducible_equiv e).mp (hirr k (i₀ k))
  · intro k k' hkk hchar
    obtain ⟨e⟩ := he k
    obtain ⟨e'⟩ := he k'
    exact hcross k k' hkk (i₀ k) (i₀ k')
      ((Representation.char_iso e).trans (hchar.trans (Representation.char_iso e').symm))
  · intro k
    obtain ⟨e⟩ := he k
    rw [← Representation.char_iso e]
    exact hmult k (i₀ k)

end TNLean.PEPS
