/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Labelled finite spectra

Factorizations of the characteristic polynomial give a way to specify a
spectrum with its multiplicities independently of the indexing used by
the spectral theorem. The index family may have repeated energies.
-/

@[expose] public section

open Polynomial

/-- Two finite families with the same multiset of values differ by a bijection of the indices. -/
theorem Fintype.exists_equiv_of_map_univ_eq {ι κ γ : Type*} [Fintype ι] [Fintype κ] {f : ι → γ}
    {g : κ → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ κ, ∀ i, g (e i) = f i := by
  classical
  have hfiber (c : γ) : Nonempty ({i // f i = c} ≃ {j // g j = c}) := by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    simpa [Multiset.count_map, Finset.card_def, eq_comm] using congr_arg (Multiset.count c) h
  exact ⟨Equiv.ofFiberEquiv fun c => (hfiber c).some, Equiv.ofFiberEquiv_map _⟩

namespace Matrix

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {A : Matrix V V ℂ} {d : ι → ℂ}

private theorem roots_of_charpoly (h : A.charpoly = ∏ i, (X - C (d i))) :
    A.charpoly.roots = Finset.univ.val.map d := by
  rw [h]
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

/-- A complete list of spectral labels for a Hermitian matrix agrees
with the spectral theorem up to a bijection of indices. -/
theorem IsHermitian.exists_equiv_eigenvalues_of_charpoly (hA : A.IsHermitian)
    (h : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ e : ι ≃ V, ∀ i, (hA.eigenvalues (e i) : ℂ) = d i := by
  refine Fintype.exists_equiv_of_map_univ_eq (g := fun i ↦ (hA.eigenvalues i : ℂ)) ?_
  exact (roots_of_charpoly h).symm.trans hA.roots_charpoly_eq_eigenvalues

/-- An eigenbasis determines the characteristic polynomial. Its vectors
need not be orthogonal and repeated eigenvalues are allowed. -/
theorem charpoly_eq_of_mulVec_eq_smul {v : V → V → ℂ} {modes : V → ℂ}
    (hv : LinearIndependent ℂ v) (he : ∀ i, A *ᵥ v i = modes i • v i) :
    A.charpoly = ∏ i, (X - C (modes i)) := by
  let P := Matrix.of fun i j ↦ v j i
  have hP : IsUnit P := Matrix.linearIndependent_col_iff_isUnit.mp hv
  have h : A * P = P * diagonal modes := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (he j) i
  rw [charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det P).mp hP).ne_zero h, charpoly_diagonal]

/-- Restrict a labelled eigenbasis to a coordinate sector. It is
enough to know the support and eigenvector equations for the labels
in the sector. The ambient matrix can have arbitrary action elsewhere. -/
theorem charpoly_submatrix_of_supported_eigenvectors (p : V → Prop) [DecidablePred p]
    {v : V → V → ℂ} {d : V → ℂ} (hv : LinearIndependent ℂ v)
    (hs : ∀ i, p i → ∀ j, ¬p j → v i j = 0)
    (he : ∀ i, p i → A *ᵥ v i = d i • v i) :
    (A.submatrix (Subtype.val : Subtype p → V) Subtype.val).charpoly =
      ∏ i : Subtype p, (X - C (d i)) := by
  let w (i j : Subtype p) := v i j
  apply charpoly_eq_of_mulVec_eq_smul (v := w)
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp
      (hv.comp (Subtype.val : Subtype p → V) Subtype.coe_injective) c
    funext j
    by_cases hj : p j
    · have h := congrFun hc ⟨j, hj⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply, w] using h
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Pi.smul_apply, Function.comp_apply, hs i i.property j hj, smul_zero]
  intro i
  funext j
  refine Eq.trans ?_ (congrFun (he i i.property) j)
  simp only [mulVec, dotProduct, w, submatrix_apply]
  exact Fintype.sum_of_injective Subtype.val Subtype.coe_injective _ _
    (fun k hk ↦ by rw [hs i i.property k (fun h ↦ hk ⟨⟨k, h⟩, rfl⟩), mul_zero]) (fun _ ↦ rfl)

/-- Reading the spectrum from a factored characteristic polynomial. -/
theorem hasEigenvalue_iff_of_charpoly (h : A.charpoly = ∏ i, (X - C (d i))) {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin A) μ ↔ ∃ i, μ = d i := by
  rw [hasEigenvalue_toEuclideanLin_iff_mem_spectrum, mem_spectrum_iff_isRoot_charpoly,
    h, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Multiplicity of a Hermitian eigenvalue as a characteristic root. -/
theorem IsHermitian.finrank_eigenspace_eq_rootMultiplicity (hA : A.IsHermitian) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin A) μ) =
      rootMultiplicity μ A.charpoly := by
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hA).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_eq, toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin]

/-- At any energy, the dimension of the eigenspace of a Hermitian matrix
is the number of labels carrying that energy. -/
theorem IsHermitian.finrank_eigenspace_of_charpoly (hA : A.IsHermitian)
    (h : A.charpoly = ∏ i, (X - C (d i))) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin A) μ) =
      Fintype.card {i // d i = μ} := by
  rw [hA.finrank_eigenspace_eq_rootMultiplicity, ← count_roots, roots_of_charpoly h,
    Fintype.card_subtype]
  simp [Multiset.count_map, Finset.card_def, eq_comm]

variable {α : Type*} [LinearOrder α] {b : V → α}

/-- Eigenvalues of a block triangular matrix are exactly those of the diagonal blocks. -/
theorem BlockTriangular.hasEigenvalue_iff (h : A.BlockTriangular b) {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin A) μ ↔
      ∃ a ∈ Finset.univ.image b, Module.End.HasEigenvalue
        (toEuclideanLin (A.toSquareBlock b a)) μ := by
  simp only [hasEigenvalue_toEuclideanLin_iff_mem_spectrum, mem_spectrum_iff_isRoot_charpoly,
    h.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]

/-- The multiplicity of each Hermitian eigenvalue is additive over the blocks,
including eigenvalues shared between different blocks. -/
theorem IsHermitian.finrank_eigenspace_of_blockTriangular (hA : A.IsHermitian)
    (h : A.BlockTriangular b) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin A) μ) =
      ∑ a ∈ Finset.univ.image b, Module.finrank ℂ (Module.End.eigenspace
        (toEuclideanLin (A.toSquareBlock b a)) μ) := by
  have hb (a : α) : (A.toSquareBlock b a).IsHermitian := hA.submatrix _
  rw [hA.finrank_eigenspace_eq_rootMultiplicity, h.charpoly_eq]
  simp only [(hb _).finrank_eigenspace_eq_rootMultiplicity]
  generalize Finset.univ.image b = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul, ih]
    exact mul_ne_zero (charpoly_monic _).ne_zero
      (monic_prod_of_monic _ _ fun _ _ ↦ charpoly_monic _).ne_zero

end Matrix
