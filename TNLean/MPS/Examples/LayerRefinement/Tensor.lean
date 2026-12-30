/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.LayerProduct
public import TNLean.MPS.FundamentalTheorem.Refinement.BoundaryModes
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A reflection and a four-cycle on a virtual spin

The two physical letters apply a reflection or a cyclic permutation to a bond of
dimension four. On the diagonal the transfer map is a lazy walk on a four-cycle.
On the off-diagonal part its square satisfies a quadratic equation. Working with
the square includes the singular point \(t=1/2\).

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace MPSTensor.ReflectionShift

open Refinement

local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

/-- The reflection changes the sign of the first basis vector. -/
def sign : Fin 4 → ℂ := ![-1, 1, 1, 1]

/-- A physical qubit with two virtual operations of weights \(1-t\) and \(t\). -/
noncomputable def tensor (t : ℝ) : MPSTensor 2 4 :=
  ![(Real.sqrt (1 - t) : ℂ) • diagonal sign,
    (Real.sqrt t : ℂ) • (1 : Mat).submatrix (Equiv.addRight 1) id]

/-- The local clock eigenvalue. -/
noncomputable def clockRate (t : ℝ) : ℂ := 1 - t + t * Complex.I

variable {t : ℝ}

private theorem sign_star (i : Fin 4) : star (sign i) = sign i := by
  fin_cases i <;> simp [sign]

private theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

private theorem reflection_adjoint : (diagonal sign)ᴴ = diagonal sign := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [conjTranspose_apply, sign_star]
  · simp [conjTranspose_apply, h, Ne.symm h]

private theorem shift_conjugate (X : Mat) (i j : Fin 4) :
    let S := (1 : Mat).submatrix (Equiv.addRight 1) id
    (S * X * Sᴴ) i j = X (i + 1) (j + 1) := by
  simp [Matrix.mul_apply, Matrix.one_apply, submatrix_apply]

/-- Normalization of the two letters. -/
theorem isTP_tensor (ht : t ∈ Set.Ioo 0 1) : Kraus.IsTP (tensor t) := by
  have h₀ : diagonal sign * diagonal sign = (1 : Mat) := by
    rw [diagonal_mul_diagonal]
    simp only [sign_sq, diagonal_one]
  have h₁ : ((1 : Mat).submatrix (Equiv.addRight 1) id)ᴴ *
      (1 : Mat).submatrix (Equiv.addRight 1) id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  simp only [Kraus.IsTP, Fin.sum_univ_two, tensor, Matrix.cons_val_zero,
    Matrix.cons_val_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ht.1.le, Real.mul_self_sqrt (sub_nonneg.mpr ht.2.le),
    reflection_adjoint, h₀, h₁, ← add_smul, ← Complex.ofReal_add, sub_add_cancel,
    Complex.ofReal_one, one_smul]

/-- Entry formula for the transfer map, including the coherences. -/
theorem transfer_apply (ht : t ∈ Set.Ioo 0 1) (X : Mat) (i j : Fin 4) :
    Kraus.mapLM (tensor t) X i j =
      (1 - t) * (sign i * sign j) * X i j + t * X (i + 1) (j + 1) := by
  simp only [Kraus.transferMap_apply, Fin.sum_univ_two, tensor, Matrix.cons_val_zero,
    Matrix.cons_val_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ht.1.le, Real.mul_self_sqrt (sub_nonneg.mpr ht.2.le),
    reflection_adjoint, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shift_conjugate,
    mul_diagonal, diagonal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem transfer_diag (ht : t ∈ Set.Ioo 0 1) (u : Fin 4 → ℂ) (c : ℂ)
    (h : ∀ i, u (i + 1) = c * u i) :
    Kraus.mapLM (tensor t) (diagonal u) = (1 - (t : ℂ) + t * c) • diagonal u := by
  ext i j
  rw [transfer_apply ht, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [sign_sq, diagonal_apply_eq, diagonal_apply_eq, h]
    ring
  · simp [hij]

/-- The local channel fixes the identity. -/
theorem transfer_one (ht : t ∈ Set.Ioo 0 1) : Kraus.mapLM (tensor t) 1 = 1 := by
  simpa using transfer_diag ht (fun _ ↦ 1) 1 (by simp)

/-- The clock \(\mathrm{diag}(1,i,-1,-i)\) has eigenvalue \(1-t+it\). -/
theorem transfer_clock (ht : t ∈ Set.Ioo 0 1) :
    Kraus.mapLM (tensor t) (diagonal clock) = clockRate t • diagonal clock :=
  transfer_diag ht clock Complex.I (by
    intro i
    fin_cases i <;> norm_num [clock, show (3 : Fin 4) + 1 = 0 by decide])

/-- The conjugate clock has the conjugate eigenvalue. -/
theorem transfer_clock_conj (ht : t ∈ Set.Ioo 0 1) :
    Kraus.mapLM (tensor t) (diagonal fun i ↦ conj (clock i)) =
      conj (clockRate t) • diagonal (fun i ↦ conj (clock i)) := by
  simp only [clockRate, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
  exact transfer_diag ht _ (-Complex.I) (by
    intro i
    fin_cases i <;> norm_num [clock, show (3 : Fin 4) + 1 = 0 by decide])

/-- The alternating diagonal has a real eigenvalue. -/
theorem transfer_alternating (ht : t ∈ Set.Ioo 0 1) :
    Kraus.mapLM (tensor t) (diagonal ![1, -1, 1, -1]) =
      (1 - 2 * (t : ℂ)) • diagonal ![1, -1, 1, -1] := by
  rw [show 1 - 2 * (t : ℂ) = 1 - t + t * (-1 : ℂ) by ring]
  exact transfer_diag ht _ (-1) (by
    intro i
    fin_cases i <;> norm_num [show (3 : Fin 4) + 1 = 0 by decide])

end MPSTensor.ReflectionShift
