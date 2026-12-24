/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QICLean.Algebra.Hermitian.OrthogonalProjection

/-!
# Coordinates of a family of orthogonal isometries

Let `W k` be isometries into a common space with pairwise orthogonal ranges. The rows
`(W k)ᴴ`, one below the other and listed along an equivalence `e : s ≃ Σ k, n k`, form a coisometry
`Matrix.sectorCoordinates W e`, and a sum `∑ k, W k * B k * (W k)ᴴ` is the block-diagonal matrix of
the `B k` in these coordinates.

This is the finite-dimensional step from a decomposition into orthogonal sectors to the coisometry
`U` of arXiv:1606.00608, Proposition 4.13 (lines 1863--1870) and of the fusion identities in
Appendix C.4 (lines 2020--2029).

## Main results

* `Matrix.mul_eq_zero_of_isOrthogonalProjection_of_sum_eq_one`,
  `Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one`: orthogonal projections with sum `1` are
  pairwise orthogonal, and so are isometries whose range projections have sum `1`.
* `Matrix.sectorCoordinates_mul_conjTranspose`: `U * Uᴴ = 1`.
* `Matrix.conjTranspose_sectorCoordinates_mul_mul`: `Uᴴ (⨁ B k) U = ∑ k, W k * B k * (W k)ᴴ`.
* `Matrix.exists_sectorCoordinates_eq`: every coisometry onto a direct sum arises in this way.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- Orthogonal projections with sum `1` are pairwise orthogonal. -/
theorem mul_eq_zero_of_isOrthogonalProjection_of_sum_eq_one {ι : Type*} [Fintype ι] {D : ℕ}
    {P : ι → Matrix (Fin D) (Fin D) ℂ} (hP : ∀ i, IsOrthogonalProjection (P i))
    (hSum : ∑ i, P i = 1) {i j : ι} (hij : i ≠ j) : P i * P j = 0 := by
  let e := Fintype.equivFin ι
  simpa using orthogonalProjection_mul_eq_zero_of_sum_eq_one (fun u ↦ P (e.symm u))
    (fun u ↦ hP _) ((e.symm.sum_comp P).trans hSum) (e.injective.ne hij)

/-- Isometries whose range projections have sum `1` have pairwise orthogonal ranges. -/
theorem conjTranspose_mul_eq_zero_of_sum_eq_one {ι : Type*} [Fintype ι] {D : ℕ} {k : ι → ℕ}
    {V : ∀ i, Matrix (Fin D) (Fin (k i)) ℂ} (hIso : ∀ i, (V i)ᴴ * V i = 1)
    (hSum : ∑ i, V i * (V i)ᴴ = 1) {i j : ι} (hij : i ≠ j) : (V i)ᴴ * V j = 0 := by
  have h := mul_eq_zero_of_isOrthogonalProjection_of_sum_eq_one (fun t ↦
    ⟨isHermitian_mul_conjTranspose_self (V t), by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (V t), hIso, Matrix.one_mul]⟩) hSum hij
  calc (V i)ᴴ * V j = ((V i)ᴴ * V i) * (V i)ᴴ * (V j * ((V j)ᴴ * V j)) := by
        rw [hIso, hIso, Matrix.one_mul, Matrix.mul_one]
    _ = (V i)ᴴ * (V i * (V i)ᴴ * (V j * (V j)ᴴ)) * V j := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

variable {ι m s : Type*} {n : ι → Type*} (W : ∀ k, Matrix m (n k) ℂ) (e : s ≃ Σ k, n k)

/-- The rows of the adjoints of the matrices `W k`, listed along `e`. -/
def sectorCoordinates : Matrix s m ℂ :=
  fun x a ↦ star (W (e x).1 a (e x).2)

variable {W}

/-- The coordinates of a family of isometries with pairwise orthogonal ranges form a coisometry. -/
theorem sectorCoordinates_mul_conjTranspose [Fintype m] [DecidableEq s]
    [∀ k, DecidableEq (n k)] (hiso : ∀ k, (W k)ᴴ * W k = 1)
    (horth : ∀ k l, k ≠ l → (W k)ᴴ * W l = 0) :
    sectorCoordinates W e * (sectorCoordinates W e)ᴴ = 1 := by
  classical
  suffices h : ∀ x y : Σ k, n k, ((W x.1)ᴴ * W y.1) x.2 y.2 = if x = y then 1 else 0 by
    ext x y
    simpa [Matrix.mul_apply, sectorCoordinates, Matrix.one_apply, e.injective.eq_iff] using
      h (e x) (e y)
  rintro ⟨k, x⟩ ⟨l, y⟩
  obtain rfl | hkl := eq_or_ne k l
  · simp [hiso, Matrix.one_apply]
  · simp [horth k l hkl, hkl]

variable (W)

/-- A sum of corners is block diagonal in the coordinates of the sectors. -/
theorem conjTranspose_sectorCoordinates_mul_mul [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (n k)] [Fintype s] (B : ∀ k, Matrix (n k) (n k) ℂ) :
    (sectorCoordinates W e)ᴴ * (blockDiagonal' B).submatrix e e * sectorCoordinates W e =
      ∑ k, W k * B k * (W k)ᴴ := by
  ext a b
  have hright : ∀ x : s, ((blockDiagonal' B).submatrix e e * sectorCoordinates W e) x b =
      (B (e x).1 * (W (e x).1)ᴴ) (e x).2 b := fun x ↦ by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, sectorCoordinates]
    rw [e.sum_comp fun y ↦ blockDiagonal' B (e x) y * star (W y.1 b y.2), Fintype.sum_sigma]
    obtain ⟨k, i⟩ := e x
    rw [Finset.sum_eq_single k (fun l _ hl ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagonal'_apply_ne _ _ _ hl.symm, zero_mul]) (by simp)]
    simp only [blockDiagonal'_apply_eq, Matrix.conjTranspose_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
  simp only [hright, Matrix.conjTranspose_apply, sectorCoordinates, star_star]
  rw [e.sum_comp fun y ↦ W y.1 a y.2 * (B y.1 * (W y.1)ᴴ) y.2 b, Fintype.sum_sigma]
  simp only [Matrix.mul_assoc, Matrix.mul_apply (M := W _)]

/-- Every coisometry onto a direct sum consists of the coordinates of isometries with pairwise
orthogonal ranges. -/
theorem exists_sectorCoordinates_eq [Fintype m] [DecidableEq s] [∀ k, DecidableEq (n k)]
    {U : Matrix s m ℂ} (hU : U * Uᴴ = 1) :
    ∃ W : ∀ k, Matrix m (n k) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      (∀ k l, k ≠ l → (W k)ᴴ * W l = 0) ∧ sectorCoordinates W e = U := by
  have h : ∀ x y, (U * Uᴴ) x y = if x = y then 1 else 0 := fun x y ↦ by
    rw [hU, Matrix.one_apply]
  refine ⟨fun k ↦ (U.submatrix (fun i ↦ e.symm ⟨k, i⟩) id)ᴴ, fun k ↦ ?_, fun k l hkl ↦ ?_, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h (e.symm ⟨k, i⟩) (e.symm ⟨k, j⟩)
  · ext i j
    simpa [Matrix.mul_apply, hkl] using h (e.symm ⟨k, i⟩) (e.symm ⟨l, j⟩)
  · ext x a
    simp [sectorCoordinates]

end Matrix
