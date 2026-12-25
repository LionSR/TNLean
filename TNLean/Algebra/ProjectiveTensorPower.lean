/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# Blocking makes a projective representation linear

Let `X` be a projective representation of a group on `ℂ^D`, for instance the action of an on-site
symmetry on a bond of a normal PEPS. A bond of a block of `D` sites in a row consists of `D` bonds,
and `X` acts on it by `X(g)^{⊗ D}`. The matrices `(det X(g))⁻¹ X(g)^{⊗ D}` do not depend on the
choice of the scalar in `X(g)`, so they form a linear representation. Hence the class of the
projective representation is trivial after blocking, for any group, and two projective
representations of dimensions `D` and `D'` both become linear when `D D'` sites are blocked.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III.B, line 1443]
-/

@[expose] public section

open Matrix

namespace TNLean

variable {D : ℕ}

/-- The tensor power `X^{⊗ mD}` with the factor `(det X)^{-m}`, as a homomorphism from the projective
linear group. -/
noncomputable def projectiveTensorPower (D m : ℕ) : ProjGenLinGroup (Fin D) ℂ →*
    Matrix (Fin (m * D) → Fin D) (Fin (m * D) → Fin D) ℂ :=
  QuotientGroup.lift _
    { toFun := fun X ↦ ((X.val.det)⁻¹ ^ m) • piKronecker fun _ : Fin (m * D) ↦ X.val
      map_one' := by simp
      map_mul' := fun X Y ↦ by
        rw [Units.val_mul, det_mul, mul_inv, mul_pow, smul_mul_smul_comm, piKronecker_mul] }
    fun X hX ↦ by
      rw [GeneralLinearGroup.center_eq_range_scalar] at hX
      obtain ⟨u, rfl⟩ := hX
      have h : (GeneralLinearGroup.scalar (Fin D) u).val = (u : ℂ) • (1 : Matrix _ _ ℂ) := by
        rw [GeneralLinearGroup.coe_scalar, scalar_apply, smul_one_eq_diagonal]
      change ((GeneralLinearGroup.scalar (Fin D) u).val.det)⁻¹ ^ m •
        piKronecker (fun _ : Fin (m * D) ↦ (GeneralLinearGroup.scalar (Fin D) u).val) = 1
      rw [h, piKronecker_smul_one, det_smul, det_one, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin, smul_smul, inv_pow, ← pow_mul, mul_comm D m,
        inv_mul_cancel₀ (pow_ne_zero _ u.ne_zero), one_smul]

/-- The value on the class of `X` is a multiple of the action of `X` on a bundle of `m D` bonds. For a
homomorphism `P : G →* PGL(D, ℂ)` the composition with `projectiveTensorPower D m` is thus a linear
representation that represents the action of `P` on the bundle.
Source: CPGSV21, line 1443. -/
theorem projectiveTensorPower_mk (m : ℕ) (X : GL (Fin D) ℂ) :
    projectiveTensorPower D m (ProjGenLinGroup.mk X) =
      ((X.val.det)⁻¹ ^ m) • piKronecker fun _ : Fin (m * D) ↦ X.val := rfl

end TNLean
