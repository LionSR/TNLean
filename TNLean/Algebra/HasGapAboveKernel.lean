/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Gap of a positive Hamiltonian above its kernel

A frustration-free Hamiltonian is positive and its ground space is its kernel. Its spectral gap is
the least nonzero eigenvalue. This is the quantity bounded below, uniformly in the length of the
chain, by the gap theorems for parent Hamiltonians.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

/-- Every nonzero eigenvalue of the matrix `H` is at least `γ`. For `H` positive semidefinite and
`γ > 0` this is a spectral gap `γ` above the kernel of `H`. -/
abbrev HasGapAboveKernel {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (γ : ℝ) :
    Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) z → z = 0 ∨ (γ : ℂ) ≤ z
