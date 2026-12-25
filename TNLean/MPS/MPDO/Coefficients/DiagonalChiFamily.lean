/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Diagonal matrices whose trace powers are structure coefficients

In arXiv:1606.00608, Theorem 4.14(ii) (label `thm:IV.13`, lines 972--985), the
structure coefficients of the operators `O_L(M_α)` are the traces of powers
`c^{(L)}_{α,β,γ} = tr(χ_{α,β,γ}^L)` of positive diagonal matrices indexed by
triples of BNT labels. This file defines such families of diagonal matrices and
proves the trace-power identity. The coefficients, the product law and the
idempotent condition of the theorem are in
`TNLean.MPS.MPDO.Coefficients.BNTCoefficients`.
-/

@[expose] public section

open scoped ComplexOrder

namespace MPOTensor

/-- A family of diagonal matrices `χ_{α,β,γ}` indexed by ordered triples drawn
from a common index type `I`. The diagonal size `dim α β γ` is allowed to
depend on the triple, and `entry α β γ` gives the diagonal entries as complex
numbers.

In the RFP characterization of [Cirac--Perez-Garcia--Schuch--Verstraete 2017,
Theorem 4.14(ii)] the index type `I`
collects the BNT labels `α, β, γ`, and every `χ_{α,β,γ}` is a diagonal matrix
with positive real entries. Positivity is *not* part of this structure: it is
supplied separately through `PosEntries` so that the bare data can be used in
intermediate constructions. -/
structure DiagonalChiFamily (I : Type*) where
  /-- Size of the diagonal matrix `χ_{α,β,γ}` — the cardinality of its index
  set `Fin _`, not the linear-algebraic rank. -/
  dim : I → I → I → ℕ
  /-- Diagonal entries of `χ_{α,β,γ}`, in order. -/
  entry : ∀ α β γ : I, Fin (dim α β γ) → ℂ

namespace DiagonalChiFamily

variable {I : Type*} (χ : DiagonalChiFamily I)

/-- The underlying diagonal matrix `χ_{α,β,γ}` on the index set `Fin (dim α β γ)`. -/
noncomputable def matrix (α β γ : I) :
    Matrix (Fin (χ.dim α β γ)) (Fin (χ.dim α β γ)) ℂ :=
  Matrix.diagonal (χ.entry α β γ)

/-- The trace-power coefficient `∑_k (χ_{α,β,γ,k})^L`. -/
noncomputable def tracePowerCoeff (α β γ : I) (L : ℕ) : ℂ :=
  ∑ k, (χ.entry α β γ k) ^ L

/-- The $L$-th power of `χ_{α,β,γ}` is again diagonal, with entries
`(χ_{α,β,γ,k})^L`. -/
theorem matrix_pow (α β γ : I) (L : ℕ) :
    χ.matrix α β γ ^ L = Matrix.diagonal fun k => (χ.entry α β γ k) ^ L := by
  simp [matrix, Matrix.diagonal_pow]

/-- Trace-power identity: `tr(χ_{α,β,γ}^L) = ∑_k (χ_{α,β,γ,k})^L`, i.e. the
trace of the $L$-th matrix power matches `tracePowerCoeff`. -/
theorem trace_matrix_pow (α β γ : I) (L : ℕ) :
    (χ.matrix α β γ ^ L).trace = χ.tracePowerCoeff α β γ L := by
  simp [matrix_pow, Matrix.trace_diagonal, tracePowerCoeff]

/-- Predicate asserting that every entry of `χ_{α,β,γ}` is a positive real
number, matching the positivity hypothesis of
[Cirac--Perez-Garcia--Schuch--Verstraete 2017, Theorem 4.14(ii)].
Under the scoped `ComplexOrder` instance, a
strict inequality `0 < z` on `ℂ` is equivalent to `0 < z.re ∧ z.im = 0`. -/
def PosEntries : Prop :=
  ∀ α β γ : I, ∀ k : Fin (χ.dim α β γ), 0 < χ.entry α β γ k

end DiagonalChiFamily

end MPOTensor
