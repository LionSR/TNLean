/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySwap
import QICLean.Spectral.Projection.ContinuousSpectralProjection

/-!
# Spectrum with a uniform background

The symmetric and alternating parts of a matching block have dimensions
`(d^4 + d^3)/2` and `(d^4 - d^3)/2`. The remaining dimension comes from
mismatched labels. We give all multiplicities at once by computing the trace
against any real test function. In particular a function can select a single
eigenvalue, even when several blocks give the same one.

## References

* Li et al., arXiv:2406.08567, Appendix C (ideal singlet partial transpose).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Partial transpose with the joint dimension cleared. -/
def shifted (G : Type*) [Group G] [Fintype G] [DecidableEq G] (v : ℝ) :=
  (v : ℂ) • kernel G + (1 - (v : ℂ)) • (1 : Matrix (G × G) (G × G) ℂ)

theorem partialTranspose_noisy_pair (v : ℝ) :
    partialTransposeLeft (noisy v (pair G)) =
      (Fintype.card (G × G) : ℂ)⁻¹ • shifted G v := by
  rw [noisy, partialTransposeLeft_add, partialTransposeLeft_smul, partialTranspose_pair,
    partialTransposeLeft_smul, mixed, partialTransposeLeft_smul, partialTransposeLeft_one,
    shifted, smul_add, smul_comm, smul_comm (1 - (v : ℂ))]

theorem shifted_hermitian (v : ℝ) : (shifted G v).IsHermitian :=
  (kernel_hermitian.smul (by simp [IsSelfAdjoint])).add
    (isHermitian_one.smul (by simp [IsSelfAdjoint]))

theorem trace_shifted (v : ℝ) : (shifted G v).trace = Fintype.card (G × G) := by
  rw [shifted, trace_add, trace_smul, trace_smul, trace_kernel, trace_one]
  simp only [smul_eq_mul]
  ring

private theorem cfc_mul_of_eigenmatrix {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℂ} (ha : A.IsHermitian) (f : ℝ → ℝ)
    {r : ℝ} (hb : A * B = (r : ℂ) • B) : cfc f A * B = (f r : ℂ) • B := by
  ext i j
  have hc : A *ᵥ B.col j = (r : ℂ) • B.col j :=
    congrArg (fun M : Matrix X X ℂ => M.col j) hb
  exact congrFun (cfc_mulVec_of_mulVec_eq_smul ha f hc) i

variable (l : IrrepLabel G) (v : ℝ)

theorem kernel_mul_flipOp :
    kernel G * flipOp l = ((Fintype.card G : ℂ) / l.dim) • sector l := by
  rw [← sector_mul_flipOp l, ← Matrix.mul_assoc, kernel_mul_sector, Matrix.smul_mul, flipOp_sq]

theorem shifted_mul_add :
    shifted G v * (sector l + flipOp l) =
      ((1 - v + v * (Fintype.card G / (l.dim : ℝ)) : ℝ) : ℂ) • (sector l + flipOp l) := by
  simp only [shifted, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
    kernel_mul_sector, kernel_mul_flipOp, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
    add_smul, smul_add, smul_smul]
  abel

theorem shifted_mul_sub :
    shifted G v * (sector l - flipOp l) =
      ((1 - v - v * (Fintype.card G / (l.dim : ℝ)) : ℝ) : ℂ) • (sector l - flipOp l) := by
  rw [shifted, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_sub, kernel_mul_sector, kernel_mul_flipOp]
  simp only [Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
    sub_smul, smul_sub, smul_smul]
  abel

theorem shifted_mul_complement :
    shifted G v * (1 - ∑ k : IrrepLabel G, sector k) =
      ((1 - v : ℝ) : ℂ) • (1 - ∑ k : IrrepLabel G, sector k) := by
  have h : kernel G * (1 - ∑ k : IrrepLabel G, sector k) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Finset.mul_sum]
    simp only [kernel_mul_sector, ← kernel_eq_sum, sub_self]
  rw [shifted, add_mul, Matrix.smul_mul, Matrix.smul_mul, h, smul_zero, zero_add,
    Matrix.one_mul, Complex.ofReal_sub, Complex.ofReal_one]

private theorem trace_cfc_shifted_sector (f : ℝ → ℝ) :
    (cfc f (shifted G v) * sector l).trace.re =
      ((l.dim : ℝ) ^ 4 + l.dim ^ 3) / 2 *
        f (1 - v + v * (Fintype.card G / (l.dim : ℝ))) +
      ((l.dim : ℝ) ^ 4 - l.dim ^ 3) / 2 *
        f (1 - v - v * (Fintype.card G / (l.dim : ℝ))) := by
  have hp := congrArg (fun M => (Matrix.trace M).re)
    (cfc_mul_of_eigenmatrix (shifted_hermitian v) f (shifted_mul_add l v))
  have hm := congrArg (fun M => (Matrix.trace M).re)
    (cfc_mul_of_eigenmatrix (shifted_hermitian v) f (shifted_mul_sub l v))
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, trace_smul, smul_eq_mul,
    trace_sector, trace_flipOp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.add_re, Complex.sub_re] at hp hm
  linear_combination hp / 2 + hm / 2

/-- All eigenvalues with multiplicity, expressed as a spectral trace formula.
No continuity hypothesis is needed in finite dimension. -/
theorem trace_cfc_shifted (f : ℝ → ℝ) :
    (cfc f (shifted G v)).trace.re =
      ((Fintype.card (G × G) : ℝ) - ∑ k : IrrepLabel G, (k.dim : ℝ) ^ 4) * f (1 - v) +
      ∑ k : IrrepLabel G,
        (((k.dim : ℝ) ^ 4 + k.dim ^ 3) / 2 *
          f (1 - v + v * (Fintype.card G / (k.dim : ℝ))) +
        ((k.dim : ℝ) ^ 4 - k.dim ^ 3) / 2 *
          f (1 - v - v * (Fintype.card G / (k.dim : ℝ)))) := by
  have h := congrArg (fun M => (Matrix.trace M).re)
    (cfc_mul_of_eigenmatrix (shifted_hermitian v) f (shifted_mul_complement (G := G) v))
  simp only [Matrix.mul_sub, Matrix.mul_one, Finset.mul_sum, trace_sub, trace_sum,
    trace_smul, smul_eq_mul, trace_one, trace_sector, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.sub_re, Complex.re_sum, trace_cfc_shifted_sector] at h
  rw [mul_comm _ (f (1 - v))]
  exact sub_eq_iff_eq_add.mp h

end TNLean.PEPS.RegularBoundary
