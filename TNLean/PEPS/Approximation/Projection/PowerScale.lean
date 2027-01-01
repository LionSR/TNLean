/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Choosing a polynomial scale

The exponent loss from a sampling error of order `m^(-α)` and a
boundary error of order `1/m` is exactly the factor `1/min(α,1)`.
The prefactor can absorb any fixed threshold on the allowed sizes.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Projection

/-- Pass from a large-size error and cost to a uniform accuracy statement. -/
theorem polynomial_scale {A B C s α : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 < C) (hs : 0 < s) (hα : 0 < α) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ m : ℕ, N ≤ m ∧ A / m + B / (m : ℝ) ^ α ≤ ε ∧
        C * (m : ℝ) ^ s ≤ M * (ε⁻¹) ^ (s / min α 1) := by
  let a := min α 1
  have ha : 0 < a := lt_min hα one_pos
  have hi : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr (min_le_right _ _)
  let K := (N : ℝ) + 1 + A + B
  have hk : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hkp : 0 < K := one_pos.trans_le hk
  refine ⟨C * 2 ^ s * K ^ (s / a), by positivity, fun ε hε h1 ↦ ?_⟩
  let x := K / ε
  have hj : K ≤ x := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right hkp.le h1)
  have hx : 1 ≤ x := hk.trans hj
  have hx0 := one_pos.trans_le hx
  let y := x ^ a⁻¹
  have hy : x ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hi
  let m := ⌈y⌉₊
  have hlo : y ≤ (m : ℝ) := Nat.le_ceil y
  have hml : 1 ≤ (m : ℝ) := hx.trans (hy.trans hlo)
  have hmh : (m : ℝ) ≤ 2 * y := by
    have h := Nat.ceil_lt_add_one (hx0.le.trans hy)
    change (⌈y⌉₊ : ℝ) ≤ _
    linarith [hx.trans hy]
  have hme : x ≤ (m : ℝ) ^ a := by
    have hr := Real.rpow_le_rpow (hx0.le.trans hy) hlo ha.le
    rwa [show y ^ a = x from Real.rpow_inv_rpow hx0.le ha.ne'] at hr
  refine ⟨m, Nat.cast_le (α := ℝ) |>.mp (le_trans (show (N : ℝ) ≤ K by unfold K; linarith)
    (hj.trans (hy.trans hlo))), ?_, ?_⟩
  · have hma : x ≤ (m : ℝ) ^ α :=
      hme.trans (Real.rpow_le_rpow_of_exponent_le hml (min_le_left _ _))
    calc
      _ ≤ A / x + B / x := add_le_add
        (div_le_div_of_nonneg_left hA.le hx0 (hy.trans hlo))
        (div_le_div_of_nonneg_left hB hx0 hma)
      _ = (A + B) / x := (add_div ..).symm
      _ ≤ K / x := div_le_div_of_nonneg_right
        (by unfold K; linarith [Nat.cast_nonneg (α := ℝ) N]) hx0.le
      _ = ε := by unfold x; field_simp
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmh hs.le)
      hC.le).trans (le_of_eq ?_)
    have hp : y ^ s = x ^ (s / a) := by
      rw [show s / a = a⁻¹ * s by ring, Real.rpow_mul hx0.le]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hx0.le.trans hy), hp,
      show x = K * ε⁻¹ from div_eq_mul_inv .., Real.mul_rpow hkp.le (by positivity)]
    change _ = C * 2 ^ s * K ^ (s / a) * (ε⁻¹) ^ (s / a)
    ring

end TNLean.PEPS.Approximation.Projection
