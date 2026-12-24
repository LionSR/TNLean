/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
public import TNLean.MPS.CanonicalForm.PhysicalReindex
public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
public import TNLean.MPS.MPDO.Vertical.VerticalCompression
public import TNLean.MPS.Operator.Product.BlockOp

/-!
# Vertical canonical form of matrix product density operators

A tensor in canonical form which generates density operators is also in vertical canonical form
(arXiv:1606.00608, Proposition 4.13).

The vertically viewed tensor has the two properties that characterise direct sums of normal tensors
(`TNLean.MPS.MPDO.Vertical.VerticalCompression`), so it is a sum of orthogonal corners which are
positive multiples of normal tensors. Two of these normal tensors that generate the same vectors up
to phases are unitarily equivalent; choosing one representative of each class and rotating the
isometries accordingly gives the basis of normal tensors, the positive diagonal multiplicity
matrices and the coisometry.

## Main results

* `MPOTensor.IsVerticalCompression.exists_normal_sectors`: a vertical compression of a density
  operator is a sum of orthogonal corners, each a positive multiple of a normal tensor.
* `MPOTensor.verticalCF_of_canonicalForm`: arXiv:1606.00608, Proposition 4.13.
* `MPOTensor.isCanonicalForm_blockOp`: canonical form is preserved by physical blocking.

## References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, Proposition 4.13, lines 1863--1921.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α β : Type*} [Fintype α] {D : ℕ} {M : MPTensor (α × α) (Fin D)}

/-- Canonical form is preserved by physical blocking of a positive number of sites.

Source: arXiv:1606.00608, lines 636--659 and Appendix C.4, lines 1951--1956. -/
theorem isCanonicalForm_blockOp (hM : M.IsCanonicalForm) (p : ℕ) (hp : 0 < p) :
    (M.blockOp p).IsCanonicalForm := by
  rw [MPTensor.blockOp_eq_reindexPhysical_block]
  exact (hM.block p hp).reindexPhysical _

/-- A vertical compression of a density operator is a sum of corners by isometries with pairwise
orthogonal ranges, and each corner is a positive multiple of a normal tensor, itself a vertical
compression.

Source: arXiv:1606.00608, Proposition 4.13, lines 1873--1897. -/
theorem IsVerticalCompression.exists_normal_sectors [Fintype β]
    {T : MPTensor (Fin D × Fin D) β} (h : IsVerticalCompression M T) (hC : M.IsCanonicalForm)
    (hM : IsMPDO M) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (μ : Fin r → ℂ) (B : (k : Fin r) → MPOTensor D (dim k))
      (V : (k : Fin r) → Matrix β (Fin (dim k)) ℂ),
      (∀ k, 0 < μ k) ∧ (∀ k, (B k).IsNormalTensor) ∧ (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧ (∀ k v, T v * V k = V k * (μ k • B k v)) ∧
      (∀ v, T v = ∑ k, V k * (μ k • B k v) * (V k)ᴴ) ∧
      ∀ k, IsVerticalCompression M (B k) := by
  classical
  let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let T' : MPTensor (Fin D × Fin D) (Fin (Fintype.card β)) := fun v ↦
    (T v).submatrix e.symm e.symm
  have hT' : IsVerticalCompression M T' :=
    h.compress ((1 : Matrix β β ℂ).submatrix id e.symm) one_pos fun v ↦ by
      ext i j
      simp [T', Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨r, dim, μ, B, V, -, hμ, hB, hV, hVV, hint, -, hcorner, hrec, -, -⟩ :=
    MPSTensor.exists_normalTensor_blockDecomp_with_isometry_of_hasInvariantProjectorClosure T'
      (hT'.hasInvariantProjectorClosure hC hM) (hT'.hasNoPeriodicVectors hC hM)
  have hiso : ∀ k l, ((V k).submatrix e id)ᴴ * (V l).submatrix e id = (V k)ᴴ * V l :=
    fun k l ↦ by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hTT' : ∀ v, T v = (T' v).submatrix e e := fun v ↦ by simp [T']
  refine ⟨r, dim, μ, B, fun k ↦ (V k).submatrix e id, hμ, hB, fun k ↦ (hiso k k).trans (hV k),
    fun k l hkl ↦ (hiso k l).trans (hVV k l hkl), fun k v ↦ ?_, fun v ↦ ?_,
    fun k ↦ hT'.compress (V k) (hμ k) fun v ↦ (hcorner k v).symm⟩
  · rw [hTT', Matrix.submatrix_mul_equiv, hint]
    rfl
  · rw [hTT', hrec]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    rfl

variable [DecidableEq α]

/-- **Vertical canonical form of matrix product density operators.** A tensor in canonical form
which generates density operators is in vertical canonical form.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem verticalCF_of_canonicalForm (hC : M.IsCanonicalForm) (hM : IsMPDO M) : IsVerticalCF M := by
  classical
  obtain ⟨r, dim, μ, B, V, hμ, hB, hV, hVV, -, hrec, hcomp⟩ :=
    (IsVerticalCompression.of_eq (V := 1) fun v ↦ by simp).exists_normal_sectors
      (M := M) (T := verticalTensor M) hC hM
  let C := MPSTensor.mpvPhaseClassData B
  have hU : ∀ p : (j : Fin C.g) × Fin (C.copies j),
      ∃ U : Matrix (Fin (dim (C.enumEquiv p))) (Fin (dim (C.repr p.1))) ℂ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ v, B (C.enumEquiv p) v * U = U * B (C.repr p.1) v :=
    fun p ↦ IsVerticalCompression.exists_unitary hC hM (hB _) (hB _) (C.enum_phase p.1 p.2)
      (hcomp _) ((hcomp _).isSlicePositive hM)
  choose U hU₁ hU₂ hU using hU
  refine ⟨.ofSectors (ω := fun j q ↦ μ (C.enum j q)) C.copies_pos (fun j q ↦ hμ _)
    (fun j ↦ hB (C.repr j)) C.blocks_not_equiv (fun p ↦ V (C.enumEquiv p) * U p) (fun p ↦ ?_)
    (fun p q hpq ↦ ?_) fun v ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V _), hV, Matrix.one_mul,
      hU₂]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V _),
      hVV _ _ (C.enumEquiv.injective.ne hpq), Matrix.zero_mul, Matrix.mul_zero]
  · rw [hrec, ← C.enumEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc (V _) (U p), ← hU, ← Matrix.mul_assoc (V _), ← Matrix.mul_assoc _ (U p)ᴴ,
      Matrix.mul_assoc _ (U p) (U p)ᴴ, hU₁, Matrix.mul_one]
    rfl

end MPOTensor
