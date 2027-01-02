/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.ClockLaw
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Suppression of exceptional lines

One minimal clock already supplies a lower bound on the total weight.
All clocks with more extra lines are suppressed exponentially, even
after counting all words of length n over the clock alphabet.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b n : ℕ} [NeZero n]

theorem card_le (b n : ℕ) [NeZero n] : Fintype.card (Clock b n) ≤ (b + 1) ^ n := by
  have h : Function.Injective (phase : Clock b n → ZMod n → Fin (b + 1)) :=
    fun _ _ he ↦ Clock.ext he
  simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective phase h

theorem mass_le_of_nonminimal (hb : 0 < b) (hn : b * b ≤ n)
    (c : Clock b n) (hc : n % b < c.extra) :
    c.mass ≤ (penalty b ^ n) ^ 2 := by
  obtain ⟨a, ha⟩ := exists_minimal hb hn
  have h : weight c ≤ penalty b ^ n * weight a := by
    unfold weight
    rw [← pow_add, ha, add_comm, ← Nat.mul_succ]
    exact pow_le_pow_of_le_one (penalty_pos b).le (penalty_lt_one hb).le
      (Nat.mul_le_mul_left _ hc)
  rw [mass, div_le_iff₀ (total_pos hb hn)]
  refine (pow_le_pow_left₀ c.weight_pos.le h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left a.weight_le (sq_nonneg _)

private theorem extra_mass (hb : 0 < b) (hn : b * b ≤ n) (c : Clock b n) :
    c.extra * c.mass ≤ b * c.mass + n * (penalty b ^ n) ^ 2 := by
  by_cases h : n % b < c.extra
  · have he : c.extra ≤ n := by have := c.length_eq; omega
    refine le_trans ?_ (le_add_of_nonneg_left (by have := c.mass_nonneg; positivity))
    exact
      (mul_le_mul (Nat.cast_le.mpr he) (mass_le_of_nonminimal hb hn c h)
        c.mass_nonneg (Nat.cast_nonneg _))
  · have he := (le_of_not_gt h).trans (Nat.mod_lt n hb).le
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) c.mass_nonneg) ?_
    exact le_add_of_nonneg_right
      (by positivity)

theorem law_nonneg (n : ℕ) [NeZero n] (i : Fin (b + 1)) : 0 ≤ law n i :=
  Finset.sum_nonneg fun c _ ↦ by split <;> first | exact c.mass_nonneg | exact le_rfl

/-- Only the last phase is exceptional. Its probability tends to zero
over all sizes, including nonmultiples. -/
theorem last_le (hb : 0 < b) (hn : b * b ≤ n) :
    law n (Fin.last b) ≤ (b : ℝ) / n + penalty b ^ n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply le_of_mul_le_mul_left _ hp
  rw [n_mul_law, mul_add, mul_div_cancel₀ _ hp.ne']
  refine (Finset.sum_le_sum (fun c _ ↦ extra_mass hb hn c)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mass hb hn, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (((b + 1) ^ n : ℕ) : ℝ) * (n * (penalty b ^ n) ^ 2) := by
        gcongr
        exact card_le b n
    _ = _ := by
      simp only [penalty, Nat.cast_pow, Nat.cast_add, Nat.cast_one, inv_pow]
      field_simp

end Clock

end TNLean.PEPS.Approximation.Periodic
