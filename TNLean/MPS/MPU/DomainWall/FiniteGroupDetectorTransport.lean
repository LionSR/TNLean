/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Transport through the intermediate detector states

The finite-group detector in arXiv:2405.00439, Section V, `detectG`
(`Papers/2405.00439/MPU-DW.tex`, lines 2108–2117), is a product of interval
operators applied to a ground state. This module defines that product and the
linear-algebra identity that carries a vector through its successive factors.
The value of the detector on the ground states is established in
`MPOTensor.GroupFamily.BlockActionData.exists_correctedDetector_mulVec_eq_inv_cyclicInvariant`
and `MPOTensor.GroupFamily.BlockActionData.exists_fbc25Detector_mulVec_eq_inv_cyclicInvariant`.
The dependence of the printed detector on its endpoints is discussed in
`docs/paper-gaps/gs24_truncation_detector_endpoint_dependence.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MPOTensor.FiniteGroupDetector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A chronological product transports an initial vector through a specified
sequence of intermediate vectors, multiplying exactly their scalar factors.
This is a general matrix identity used in the endpoint audit of
arXiv:2405.00439, `detectG`, lines 2108–2117. -/
theorem reverse_prod_mulVec_eq_smul_of_steps (A : ℕ → Matrix ι ι ℂ)
    (v : ℕ → ι → ℂ) (c : ℕ → ℂ) (n : ℕ)
    (hstep : ∀ r < n, A r *ᵥ v r = c r • v (r + 1)) :
    ((List.range n).map A).reverse.prod *ᵥ v 0 =
      ((List.range n).map c).prod • v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ((List.range (n + 1)).map A).reverse.prod =
        A n * ((List.range n).map A).reverse.prod := by
      simp [List.range_succ]
    rw [hprod, ← mulVec_mulVec, ih (fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr)),
      mulVec_smul, hstep n (Nat.lt_succ_self n), smul_smul, List.prod_range_succ]

/-- The chronological forward word followed by the chronological undo word.
Here `F 0` creates the first excitation and `D r` is the interval whose
adjoint is the `r`th undo operation. Source: arXiv:2405.00439, `detectG`,
lines 2108–2117, with the product convention made explicit. -/
def detectorTransportWord (F D : ℕ → Matrix ι ι ℂ) (m : ℕ) : Matrix ι ι ℂ :=
  ((List.range (m + 1)).map fun r ↦ (D r)ᴴ).reverse.prod *
    ((List.range m).map fun r ↦ F (r + 1)).reverse.prod * F 0

end MPOTensor.FiniteGroupDetector
