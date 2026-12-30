/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A unitary basis with equal diagonal entries in dimension two

For a traceless matrix, a unit vector with zero expectation exists
on a real great circle. The orthogonal vector then also has zero
expectation. Here we solve the corresponding real quadratic directly.
-/

@[expose] public section

open Matrix ComplexConjugate

namespace MPSTensor.LayerCut

private theorem real_direction (u v : ℂ) :
    ∃ (d : ℂ) (b : ℝ), d ≠ 0 ∧ d * v + conj d * u = b := by
  by_cases h : u = conj v
  · subst u
    refine ⟨1, _, one_ne_zero, (Complex.conj_eq_iff_re.mp ?_).symm⟩
    simp [add_comm]
  · refine ⟨u - conj v, _, sub_ne_zero.mpr h, (Complex.conj_eq_iff_re.mp ?_).symm⟩
    simp only [map_mul, map_add, map_sub, starRingEnd_self_apply]
    ring

private theorem real_parameter (b r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, 1 + t * b - t ^ 2 * r = 0 := by
  refine ⟨(b + Real.sqrt (b ^ 2 + 4 * r)) / (2 * r), ?_⟩
  have h := Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * r by positivity)
  field_simp
  linear_combination -h

private theorem off_diagonal_parameter (x u v : ℂ) :
    ∃ z : ℂ, x + z * v + conj z * u - z * conj z * x = 0 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨d, b, hd, hb⟩ := real_direction (u / x) (v / x)
  obtain ⟨t, ht⟩ := real_parameter b _ (Complex.normSq_pos.mpr hd)
  field_simp at hb
  have he := congrArg Complex.ofReal ht
  push_cast at he
  rw [← Complex.mul_conj] at he
  refine ⟨(t : ℂ) * d, ?_⟩
  rw [map_mul, Complex.conj_ofReal]
  linear_combination (t : ℂ) * hb + x * he

private theorem normalize (z : ℂ) :
    ∃ r : ℝ, ((r : ℂ) ^ 2) * (1 + z * conj z) = 1 := by
  let a := 1 + Complex.normSq z
  have ha : 0 < a := by unfold a; exact add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  refine ⟨(Real.sqrt a)⁻¹, ?_⟩
  have h : (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by
    rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  rw [Complex.mul_conj]
  exact_mod_cast h

/-- Every complex two-by-two matrix has an orthonormal basis in
which its two diagonal entries are equal. -/
theorem exists_balanced_pair (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (m p q : ℂ),
      Uᴴ * U = 1 ∧ U * B = !![m, p; q, m] * U := by
  let x := (B 0 0 - B 1 1) / 2
  let m := (B 0 0 + B 1 1) / 2
  obtain ⟨z, hz⟩ := off_diagonal_parameter x (B 0 1) (B 1 0)
  obtain ⟨r, hr⟩ := normalize z
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, z; -conj z, 1]
  refine ⟨(r : ℂ) • M, m, B 0 1 - z * x, B 1 0 - conj z * x, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one,
        smul_eq_mul, Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal,
        starRingEnd_self_apply, one_apply_eq] <;>
      (try rw [Matrix.one_apply_ne (by decide)]) <;>
      first | ring1 | linear_combination hr
  · rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    ext i j
    unfold x at hz
    fin_cases i <;> fin_cases j <;> simp only [M, x, m, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one] <;>
      first | ring1 | linear_combination hz | linear_combination -hz

end MPSTensor.LayerCut
