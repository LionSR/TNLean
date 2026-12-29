/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleDirichlet
import Mathlib.Analysis.Fourier.ZMod

/-!
# The sharp scalar Poincaré inequality for a cycle

The normalized cycle Laplacian acts on the first Fourier mode by
`cycleFourierGap N`. Fourier inversion shows that all other nonconstant
modes have at least that eigenvalue. We give the quadratic form statement
for arbitrary complex functions with the counting measure.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate Real

namespace ZMod

variable {N : ℕ} [NeZero N]

private theorem dft_parseval (f : ZMod N → ℂ) :
    (N : ℝ) * ∑ j, ‖f j‖ ^ 2 = ∑ k, ‖𝓕 f k‖ ^ 2 := by
  have hinv (j : ZMod N) : ∑ k, stdAddChar (j * k) * 𝓕 f k = (N : ℂ) * f j := by
    have h := congrFun (dft_dft f) (-j)
    simpa only [dft_apply (𝓕 f), mul_neg, neg_neg, smul_eq_mul, mul_comm _ j] using h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_pow, ← Complex.conj_mul']
  conv_rhs =>
    arg 2; ext k
    lhs
    rw [dft_apply, map_sum]
  simp only [smul_eq_mul, map_mul, AddChar.map_neg_eq_conj, Complex.conj_conj,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_comm (stdAddChar _), mul_assoc, ← Finset.mul_sum, hinv]
  ring

private theorem dft_difference (f : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (fun i ↦ f i - f (i + 1)) k = (1 - stdAddChar k) * 𝓕 f k := by
  have he : ∑ j, stdAddChar (-(j * k)) * f (j + 1) =
      stdAddChar k * ∑ j, stdAddChar (-(j * k)) * f j := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ ?_
    rw [show (Equiv.addRight (1 : ZMod N)) i = i + 1 from rfl]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, show k + -((i + 1) * k) = -(i * k) by ring]
  simp only [dft_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, he, sub_mul, one_mul]

/-- Every nonconstant frequency has squared difference at least that
of the first Fourier character. -/
theorem cycleFourierGap_le_norm_one_sub_stdAddChar {k : ZMod N} (hk : k ≠ 0) :
    2 * cycleFourierGap N ≤ ‖1 - stdAddChar k‖ ^ 2 := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk₁ : (1 : ℝ) ≤ k.val := by exact_mod_cast (val_pos.mpr hk)
  have hk₂ : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.val_lt
  let θ := π * k.val / N
  have hlo : π / N ≤ θ := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le hk₁) hp.le
  have hhi : π / N ≤ π - θ := by
    unfold θ
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hk₂ Real.pi_pos.le]
  have hx : 0 ≤ π / (N : ℝ) := by positivity
  have hx' : -(π / 2) ≤ π / N := (neg_nonpos.mpr Real.pi_div_two_pos.le).trans hx
  have hle : Real.sin (π / N) ≤ Real.sin θ := by
    rcases le_total θ (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hx' h hlo
    rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hx' (by linarith) hhi
  have hθ : stdAddChar k = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    rw [stdAddChar_apply, toCircle_apply]
    unfold θ
    push_cast
    congr 1
    ring
  rw [cycleFourierGap_eq_sin_sq, norm_sub_rev, hθ, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, sq_abs, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hs : 0 ≤ Real.sin (π / N) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith only [hx, hlo, hhi])
  nlinarith only [pow_le_pow_left₀ hs hle 2]

/-- Poincaré inequality for the unnormalized cycle with counting measure.
The factor two reflects the normalized Laplacian in `cycleFourierGap`. -/
theorem cycle_poincare_of_sum_zero (f : ZMod N → ℂ) (hf : ∑ i, f i = 0) :
    2 * cycleFourierGap N * ∑ i, ‖f i‖ ^ 2 ≤ ∑ i, ‖f i - f (i + 1)‖ ^ 2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)
  rw [mul_left_comm (N : ℝ), dft_parseval, dft_parseval (fun i ↦ f i - f (i + 1)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [dft_difference, norm_mul, mul_pow]
  by_cases hk : k = 0
  · simp [hk, dft_apply_zero, hf]
  exact mul_le_mul_of_nonneg_right (cycleFourierGap_le_norm_one_sub_stdAddChar hk)
    (sq_nonneg _)

/-- The sharp Poincaré constant on the cycle, with a freely chosen
centering constant. -/
theorem cycle_poincare (f : ZMod N → ℂ) :
    ∃ c : ℂ, 2 * cycleFourierGap N * ∑ i, ‖f i - c‖ ^ 2 ≤
      ∑ i, ‖f i - f (i + 1)‖ ^ 2 := by
  let c := (∑ i, f i) / N
  have h : ∑ i, (f i - c) = 0 := by
    unfold c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_div_cancel₀ _ (NeZero.ne (N : ℂ)), sub_self]
  exact ⟨c, by simpa only [sub_sub_sub_cancel_right] using
    cycle_poincare_of_sum_zero (fun i ↦ f i - c) h⟩

end ZMod

namespace Fin

/-- Reindex the cycle inequality by consecutive site indices. -/
theorem cycle_poincare {N : ℕ} [NeZero N] (f : Fin N → ℂ) :
    ∃ c : ℂ, 2 * ZMod.cycleFourierGap N * ∑ i, ‖f i - c‖ ^ 2 ≤
      ∑ i, ‖f i - f (i + 1)‖ ^ 2 := by
  let e := ZMod.finEquiv N
  obtain ⟨c, h⟩ := ZMod.cycle_poincare (fun i ↦ f (e.symm i))
  rw [← e.toEquiv.sum_comp, ← e.toEquiv.sum_comp (fun i ↦ ‖f (e.symm i) -
    f (e.symm (i + 1))‖ ^ 2)] at h
  exact ⟨c, by simpa using h⟩

variable {n : ℕ}

private theorem val_step {m : ℕ} {i j : Fin (m + 1)} (h : i.val + 1 = j.val) : i + 1 = j := by
  have hi : i ≠ last m := by rintro rfl; simp at h; omega
  exact Fin.ext (by rw [Fin.val_add_one, ite_eq_right hi, h])

private theorem reflect_edges (f : Fin (n + 1) → ℂ) :
    let g := append f (f ∘ rev)
    (∑ i, ‖g i - g (i + 1)‖ ^ 2) =
      2 * ∑ i : Fin n, ‖f i.castSucc - f i.succ‖ ^ 2 := by
  have hl (i : Fin n) :
      castAdd (n + 1) i.castSucc + 1 = castAdd (n + 1) i.succ := val_step rfl
  have hr (i : Fin n) :
      natAdd (n + 1) i.castSucc + 1 = natAdd (n + 1) i.succ := val_step rfl
  have ht : castAdd (n + 1) (last n) + 1 = natAdd (n + 1) 0 := val_step (by simp)
  have he : natAdd (n + 1) (last n) + 1 = castAdd (n + 1) (0 : Fin (n + 1)) := by
    rw [natAdd_last, last_add_one]
    rfl
  dsimp only
  rw [sum_univ_add]
  conv_lhs => lhs; rw [sum_univ_castSucc]
  conv_lhs => rhs; rw [sum_univ_castSucc]
  simp only [hl, hr, ht, he, append_left, append_right, Function.comp_apply,
    rev_zero, rev_last, rev_castSucc, rev_succ, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [two_mul]
  congr 1
  exact Fintype.sum_equiv revPerm _ _ fun i ↦ by rw [revPerm_apply, norm_sub_rev]

/-- The scalar Neumann inequality on a path is the cycle inequality
on the even reflection. The normalized gap is `1 - cos (π / (n+1))`. -/
theorem path_poincare (f : Fin (n + 1) → ℂ) :
    ∃ c : ℂ, 2 * ZMod.cycleFourierGap (n + 1 + (n + 1)) * ∑ i, ‖f i - c‖ ^ 2 ≤
      ∑ i : Fin n, ‖f i.castSucc - f i.succ‖ ^ 2 := by
  let g := append f (f ∘ rev)
  obtain ⟨c, h⟩ := cycle_poincare g
  have he : ∑ i, ‖g i - c‖ ^ 2 = 2 * ∑ i, ‖f i - c‖ ^ 2 := by
    rw [sum_univ_add, two_mul]
    simp only [g, append_left, append_right, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv revPerm _ _ fun _ ↦ rfl
  rw [he, show (∑ i, ‖g i - g (i + 1)‖ ^ 2) = _ from reflect_edges f, mul_left_comm] at h
  exact ⟨c, le_of_mul_le_mul_left h zero_lt_two⟩

end Fin
