/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCut
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm

/-!
# The partial transpose as a sum of sector swaps

For the virtual boundary on two registers the unnormalized partial transpose
has blocks `(|G| / d) SWAP` on matching labels, and vanishes elsewhere.
QICLean's Wedderburn isomorphism is algebraic. We do not assume that it
preserves the adjoint. Instead we recover self-adjointness of each swap
by compression with the orthogonal central projections.

## References

* Li et al., arXiv:2406.08567, Appendix C (ideal singlet partial transpose).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Partial transpose before normalization, with the first translation eliminated. -/
def kernel (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Matrix (G × G) (G × G) ℂ :=
  Matrix.of fun x y => permOp (regular G) (y.1 * x.1⁻¹) x.2 y.2

theorem partialTranspose_pair :
    partialTransposeLeft (pair G) = (Fintype.card (G × G) : ℂ)⁻¹ • kernel G := by
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [pair, partialTransposeLeft_apply, Matrix.smul_apply, Matrix.sum_apply,
    kroneckerMap_apply, kernel, Matrix.of_apply]
  rw [sum_eq_single (z * x⁻¹)]
  · simp [permOp_apply_apply, regular]
  · intro g _ hg
    have h : regular G g x ≠ z := fun hx => hg ((eq_mul_inv_iff_mul_eq).mpr hx)
    rw [permOp_apply_apply, ite_eq_right h, zero_mul]
  · simp

theorem kernel_hermitian : (kernel G).IsHermitian := by
  ext ⟨x, y⟩ ⟨z, t⟩
  change (permOp (regular G) (x * z⁻¹))ᴴ y t = permOp (regular G) (z * x⁻¹) y t
  rw [conjTranspose_permOp, _root_.mul_inv_rev, inv_inv]

theorem trace_kernel : (kernel G).trace = Fintype.card (G × G) := by
  simp [Matrix.trace, kernel, permOp_apply_apply]

/-- The diagonal block for a matching pair of irreducible labels. -/
def sector (l : IrrepLabel G) : Matrix (G × G) (G × G) ℂ :=
  labelProj (regular G) l ⊗ₖ labelProj (regular G) l

/-- Swap the two irrep indices, leaving multiplicity coordinates alone. -/
def flipOp (l : IrrepLabel G) : Matrix (G × G) (G × G) ℂ :=
  ∑ i, ∑ j, matrixUnitOp (regular G) l i j ⊗ₖ matrixUnitOp (regular G) l j i

variable (l : IrrepLabel G)

theorem sector_projection : IsStarProjection (sector l) := by
  constructor
  · change sector l * sector l = _
    rw [sector, ← mul_kronecker_mul, labelProj_mul_self]
  · change (sector l)ᴴ = _
    rw [sector, conjTranspose_kronecker, (isHermitian_labelProj _ _).eq]

theorem sector_mul_of_ne {k : IrrepLabel G} (h : l ≠ k) : sector l * sector k = 0 := by
  rw [sector, sector, ← mul_kronecker_mul, labelProj_mul_labelProj_of_ne _ h, zero_kronecker]

theorem trace_sector : (sector l).trace = (l.dim : ℂ) ^ 4 := by
  rw [sector, trace_kronecker, trace_labelProj, multiplicity_regular]
  push_cast
  ring

private theorem trace_unit_mul (i j : Fin l.dim) (a : MonoidAlgebra ℂ G) :
    (groupAlgebraRep (regular G) (l.matrixUnit i j * a)).trace =
      IrrepLabel.block l a j i * l.dim := by
  rw [trace_groupAlgebraRep, sum_eq_single l]
  · rw [IrrepLabel.block_mul, multiplicity_regular]
    simp [IrrepLabel.block, IrrepLabel.wedderburnEquiv_matrixUnit, trace_single_mul]
  · intro k _ hk
    rw [IrrepLabel.block_mul]
    simp [IrrepLabel.block, IrrepLabel.wedderburnEquiv_matrixUnit, hk]
  · simp

private theorem trace_unit (i j : Fin l.dim) :
    (matrixUnitOp (regular G) l i j).trace = if i = j then (l.dim : ℂ) else 0 := by
  simpa [matrixUnitOp, IrrepLabel.block, Matrix.one_apply, eq_comm] using trace_unit_mul l i j 1

theorem trace_flipOp : (flipOp l).trace = (l.dim : ℂ) ^ 3 := by
  simp only [flipOp, trace_sum, trace_kronecker, trace_unit]
  simp [ite_mul]
  ring

omit [DecidableEq G] in
private theorem coeff_unit (i j : Fin l.dim) (g : G) :
    (Fintype.card G : ℂ) / l.dim * (l.matrixUnit i j).coeff g =
      IrrepLabel.block l (MonoidAlgebra.single g⁻¹ 1) j i := by
  classical
  have h := trace_unit_mul l i j (MonoidAlgebra.single g⁻¹ 1)
  rw [trace_groupAlgebraRep_regular, MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv,
    mul_one] at h
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  rw [div_mul_eq_mul_div, div_eq_iff hd, h]

/-- Matrix-unit expansion of the unnormalized partial transpose. -/
theorem kernel_eq_sum :
    kernel G = ∑ l : IrrepLabel G, ((Fintype.card G : ℂ) / l.dim) • flipOp l := by
  ext ⟨x, y⟩ ⟨z, t⟩
  let a := MonoidAlgebra.single (z * x⁻¹) (1 : ℂ)
  have he : permOp (regular G) (z * x⁻¹) = groupAlgebraRep (regular G) a := by
    simp [a, groupAlgebraRep_single]
  rw [kernel, Matrix.of_apply, he, IrrepLabel.eq_sum_matrixUnit a]
  simp only [map_sum, map_smul, flipOp, Matrix.sum_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, matrixUnitOp, groupAlgebraRep_regular_apply _ x z, coeff_unit,
    _root_.mul_inv_rev,
    inv_inv]
  rfl

theorem flipOp_sq : flipOp l * flipOp l = sector l := by
  simp only [flipOp, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul,
    matrixUnitOp_mul_matrixUnitOp]
  ext x y
  simp only [sector, ← sum_matrixUnitOp_diag, Matrix.sum_apply, kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j]
  · rw [sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem sector_mul_flipOp : sector l * flipOp l = flipOp l := by
  simp only [sector, flipOp, Finset.mul_sum, ← mul_kronecker_mul, labelProj_mul_matrixUnitOp]

theorem flipOp_mul_sector : flipOp l * sector l = flipOp l := by
  rw [← flipOp_sq, ← Matrix.mul_assoc, flipOp_sq, sector_mul_flipOp]

theorem sector_mul_kernel :
    sector l * kernel G = ((Fintype.card G : ℂ) / l.dim) • flipOp l := by
  rw [kernel_eq_sum, Finset.mul_sum, sum_eq_single l]
  · rw [Matrix.mul_smul, sector_mul_flipOp]
  · intro k _ hk
    rw [Matrix.mul_smul, ← sector_mul_flipOp k, ← Matrix.mul_assoc, sector_mul_of_ne l hk.symm,
      Matrix.zero_mul, smul_zero]
  · simp

theorem kernel_mul_sector :
    kernel G * sector l = ((Fintype.card G : ℂ) / l.dim) • flipOp l := by
  rw [kernel_eq_sum, Finset.sum_mul, sum_eq_single l]
  · rw [Matrix.smul_mul, flipOp_mul_sector]
  · intro k _ hk
    rw [Matrix.smul_mul, ← flipOp_mul_sector k, Matrix.mul_assoc, sector_mul_of_ne k hk,
      Matrix.mul_zero, smul_zero]
  · simp

/-- Compress the Hermitian kernel to avoid any adjoint assumption on the Wedderburn
equivalence. -/
theorem flipOp_hermitian : (flipOp l).IsHermitian := by
  have h := congrArg Matrix.conjTranspose (kernel_mul_sector l)
  have hs : (sector l)ᴴ = sector l := (sector_projection l).isSelfAdjoint
  rw [conjTranspose_mul, hs, kernel_hermitian.eq, sector_mul_kernel, conjTranspose_smul] at h
  simp only [star_div₀, star_natCast] at h
  have := l.dim_pos
  exact (smul_right_injective _ (by positivity : (Fintype.card G : ℂ) / l.dim ≠ 0) h.symm)

end TNLean.PEPS.RegularBoundary
