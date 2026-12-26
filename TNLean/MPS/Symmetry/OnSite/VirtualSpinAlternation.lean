/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.SpinHalfObstruction
import Mathlib.Tactic.Module

/-!
# Virtual spins alternate for a half-integer physical spin

Let a tensor `A` transform under a half-integer representation `U` of `SU(2)`, with a virtual
representation `V`. The virtual space is the sum of its integer part, where `V(-1) = 1`, and its
half-integer part, where `V(-1) = -1`. Every matrix `A^i` exchanges the two parts, so they are
invariant subspaces of the products of two matrices.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, line 1100.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {d D : ℕ}

/-- The projector onto the integer part (`s = 1`) or the half-integer part (`s = -1`) of a
representation of `SU(2)`: `(1 + s V(-1)) / 2`. -/
noncomputable def spinParityProjector
    (V : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin D) (Fin D) ℂ) (s : ℤˣ) :
    Matrix (Fin D) (Fin D) ℂ :=
  (1 / 2 : ℂ) • (1 + (s : ℂ) • V specialUnitaryNegOne)

variable (V : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin D) (Fin D) ℂ)

private theorem map_negOne_mul_self : V specialUnitaryNegOne * V specialUnitaryNegOne = 1 := by
  rw [← map_mul, ← map_one V]
  congr 1
  ext i j
  simp [specialUnitaryNegOne]

/-- `V(-1)` is `s` on the part of parity `s`. -/
theorem map_negOne_mul_spinParityProjector (s : ℤˣ) :
    V specialUnitaryNegOne * spinParityProjector V s = (s : ℂ) • spinParityProjector V s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [spinParityProjector, mul_add, map_negOne_mul_self, add_comm, smul_add]

/-- The parts of a representation of integer and half-integer spin are complementary. -/
theorem spinParityProjector_add : spinParityProjector V 1 + spinParityProjector V (-1) = 1 := by
  simp only [spinParityProjector, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
  module

/-- The projectors of the two parities are idempotent and their product vanishes. -/
theorem spinParityProjector_mul (s t : ℤˣ) :
    spinParityProjector V s * spinParityProjector V t =
      if s = t then spinParityProjector V s else 0 := by
  have h := map_negOne_mul_spinParityProjector V t
  rw [spinParityProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [← two_smul ℂ, smul_smul] <;> simp [spinParityProjector]

/-- The parts of integer and half-integer spin are invariant under the representation. -/
theorem commute_spinParityProjector (s : ℤˣ) (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Commute (V g) (spinParityProjector V s) := by
  have h : Commute (V g) (V specialUnitaryNegOne) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
    congr 1
    ext i j
    simp [specialUnitaryNegOne]
  exact ((Commute.one_right _).add_right (h.smul_right _)).smul_right _

variable {V} {A : MPSTensor d D}
  {U : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin d) (Fin d) ℂ}

/-- **Integer and half-integer virtual spins alternate.** If the physical representation has
half-integer spin, `U(-1) = -1`, every matrix of the tensor maps the part of parity `s` to the part
of parity `-s`. Source: arXiv:2011.12127, line 1100. -/
theorem mul_spinParityProjector (hU : U specialUnitaryNegOne = -1)
    (hA : ∀ g i, twistedTensor A U g i * V g = V g * A i) (s : ℤˣ) (i : Fin d) :
    A i * spinParityProjector V s = spinParityProjector V (-s) * A i := by
  have h := hA specialUnitaryNegOne i
  have h1 : twistedTensor A U specialUnitaryNegOne i = -A i := by
    simp [twistedTensor, hU, Matrix.one_apply, Finset.sum_neg_distrib]
  rw [h1, neg_mul, neg_eq_iff_eq_neg] at h
  simp [spinParityProjector, mul_add, add_mul, h]

/-- **Two invariant subspaces after blocking two sites.** The products of two matrices preserve the
parts of integer and of half-integer virtual spin. Source: arXiv:2011.12127, line 1100. -/
theorem commute_mul_spinParityProjector (hU : U specialUnitaryNegOne = -1)
    (hA : ∀ g i, twistedTensor A U g i * V g = V g * A i) (s : ℤˣ) (i j : Fin d) :
    Commute (A i * A j) (spinParityProjector V s) := by
  rw [Commute, SemiconjBy, mul_assoc, mul_spinParityProjector hU hA, ← mul_assoc,
    mul_spinParityProjector hU hA, neg_neg, mul_assoc]

/-- Both invariant subspaces are nonzero unless the tensor vanishes.
Source: arXiv:2011.12127, line 1100. -/
theorem spinParityProjector_ne_zero (hU : U specialUnitaryNegOne = -1)
    (hA : ∀ g i, twistedTensor A U g i * V g = V g * A i) (h0 : A ≠ 0) (s : ℤˣ) :
    spinParityProjector V s ≠ 0 := fun hs => h0 <| funext fun i => by
  have h1 := mul_spinParityProjector hU hA s i
  have h2 := mul_spinParityProjector hU hA (-s) i
  have h3 : spinParityProjector V s + spinParityProjector V (-s) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact spinParityProjector_add V
    · rw [neg_neg, add_comm, spinParityProjector_add V]
  rw [hs, zero_add] at h3
  rw [neg_neg, hs, zero_mul, h3, mul_one] at h2
  exact h2

end MPSTensor
