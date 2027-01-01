/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Tail

/-!
# A polynomial filter for a centered average

For a Hermitian contraction `A` use the polynomial
`(1 - A²)^d`. The tail decays exponentially with `d`. The loss on
a reference state depends only on its second moment and the degree.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℂ} {b r : ℝ}

/-- The polynomial filter of degree at most `2*d`. -/
noncomputable def attenuate (A : Matrix ι ι ℂ) (d : ℕ) : Matrix ι ι ℂ :=
  (1 - A ^ 2) ^ d

theorem attenuate_eq (hA : A.IsHermitian) (d : ℕ) :
    attenuate A d = cfc (fun x : ℝ ↦ (1 - x ^ 2) ^ d) A := by
  have ha := hA.isSelfAdjoint
  rw [cfc_pow (fun x : ℝ ↦ 1 - x ^ 2) d A, cfc_sub (fun _ : ℝ ↦ 1) (fun x ↦ x ^ 2) A,
    cfc_const_one ℝ A, cfc_pow_id (R := ℝ) A 2]
  rfl

theorem Shift.attenuate (h : Shift A X b) (hA : A.IsHermitian) (hb : 0 ≤ b) (d : ℕ) :
    Shift A (Empirical.attenuate X d) (d * (2 * b)) := by
  have hi := shift_of_commute hA (Commute.one_right _) (show 0 ≤ 2 * b by positivity)
  have hh : Shift A (X ^ 2) (2 * b) := by simpa using h.pow hA 2
  exact (hi.sub hh).pow hA d

private theorem unit_bound (hn : ‖A‖ ≤ 1) {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    0 ≤ 1 - x ^ 2 := by
  have h := (spectrum.norm_le_norm_of_mem hx).trans hn
  rw [Real.norm_eq_abs] at h
  nlinarith [sq_abs x, abs_nonneg x]

theorem norm_attenuate (hA : A.IsHermitian) (hn : ‖A‖ ≤ 1) (d : ℕ) :
    ‖attenuate A d‖ ≤ 1 := by
  rw [attenuate_eq hA]
  apply norm_cfc_le zero_le_one
  intro x hx
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (unit_bound hn hx)]
  exact pow_le_one₀ (unit_bound hn hx) (sub_le_self _ (sq_nonneg _))

theorem tail_decay (hA : A.IsHermitian) (hn : ‖A‖ ≤ 1) (hr : 0 ≤ r) (d : ℕ) :
    ‖tail A r * attenuate A d‖ ≤ Real.exp (d * -(r ^ 2)) := by
  rw [tail, attenuate_eq hA, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine norm_cfc_le (Real.exp_pos _).le fun x hx ↦ ?_
  split
  · simpa only [zero_mul, norm_zero] using (Real.exp_pos (d * -(r ^ 2))).le
  next h =>
    rw [one_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (unit_bound hn hx),
      Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (unit_bound hn hx)
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_abs x, lt_of_not_ge h]

theorem loss_le (hA : A.IsHermitian) (hn : ‖A‖ ≤ 1) (d : ℕ) :
    (1 - attenuate A d) ^ 2 ≤ (d : ℝ) • A ^ 2 := by
  have ha := hA.isSelfAdjoint
  rw [attenuate_eq hA, ← cfc_const_one ℝ A, ← cfc_sub (fun _ : ℝ ↦ 1)
    (fun x ↦ (1 - x ^ 2) ^ d) A, ← cfc_pow (fun x : ℝ ↦ 1 - (1 - x ^ 2) ^ d) 2 A,
    ← cfc_pow_id (R := ℝ) A 2, ← cfc_smul (d : ℝ) (fun x : ℝ ↦ x ^ 2) A]
  refine cfc_mono fun x hx ↦ ?_
  have hp := unit_bound hn hx
  have hl : 0 ≤ (1 - x ^ 2) ^ d := pow_nonneg hp _
  have hu : (1 - x ^ 2) ^ d ≤ 1 := pow_le_one₀ hp (sub_le_self _ (sq_nonneg _))
  have h := one_add_mul_le_pow (show -2 ≤ -(x ^ 2) by linarith) d
  rw [← sub_eq_add_neg] at h
  rw [smul_eq_mul]
  nlinarith

end TNLean.PEPS.Approximation.Empirical
