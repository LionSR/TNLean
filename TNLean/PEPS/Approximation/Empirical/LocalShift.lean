/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Resolution
import Mathlib.Tactic.Linarith

/-!
# How much one local operator can change a measurement

Write the measured observable as a near part and a far part.
If these commute and the operation misses the far part, its spectral
shift is at most twice the norm of the near part. The bound contains
no dimension or multiplicity factor.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A X N : Matrix ι ι ℂ} {b : ℝ}

/-- Spectral blocks of `X` between levels of `A` farther than `b` vanish. -/
def Shift (A X : Matrix ι ι ℂ) (b : ℝ) : Prop :=
  ∀ x ∈ values A, ∀ y ∈ values A,
    b < |x - y| → pointProj A x * X * pointProj A y = 0

private theorem vanish {Y : Matrix ι ι ℂ} {t : ℝ} (h : (t : ℂ) • Y = N * Y - Y * N)
    (ht : 2 * ‖N‖ < |t|) : Y = 0 := by
  by_contra hn
  have hl : |t| * ‖Y‖ ≤ 2 * ‖N‖ * ‖Y‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, h]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
      (le_of_eq (by ring)))
  exact (mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hn)).not_ge hl

/-- The commutator with the full observable is the commutator with
its near part. Use this identity separately on each spectral block. -/
theorem shift_of_local (hA : A.IsHermitian) (hc : Commute N A)
    (hx : Commute (A - N) X) (hb : 2 * ‖N‖ ≤ b) : Shift A X b := by
  intro x hx' y hy ht
  let P := pointProj A x
  let Q := pointProj A y
  have hp : A * P = (x : ℂ) • P := (full_band hA).mul_pointProj hx'
  have hq : Q * A = (y : ℂ) • Q := (full_band hA).pointProj_mul hy
  have hf (z) : Commute (A - N) (pointProj A z) :=
    (((Commute.refl A).sub_left hc).symm.cfc_real _).symm
  have h := ((hf x).mul_right hx).mul_right (hf y)
  apply vanish (N := N) _ (hb.trans_lt ht)
  change ((x - y : ℝ) : ℂ) • (P * X * Q) = _
  rw [Complex.ofReal_sub, sub_smul]
  have h1 : A * (P * X * Q) = (x : ℂ) • (P * X * Q) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, smul_mul_assoc, smul_mul_assoc]
  have h2 : P * X * Q * A = (y : ℂ) • (P * X * Q) := by
    rw [Matrix.mul_assoc, hq, mul_smul_comm]
  rw [← h1, ← h2]
  have hc' : (A - N) * (P * X * Q) = P * X * Q * (A - N) := h.eq
  rw [sub_mul, mul_sub] at hc'
  rw [sub_eq_iff_eq_add.mp hc']
  abel

theorem shift_of_commute (hA : A.IsHermitian) (hx : Commute A X) (hb : 0 ≤ b) :
    Shift A X b :=
  shift_of_local hA (Commute.zero_left _) (by rwa [sub_zero]) (by simpa)

end TNLean.PEPS.Approximation.Empirical
