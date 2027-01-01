/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.ClockExistence
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The probability law obtained by tracing out the records

A single factor `1/(b+1)` is charged per site on an extra line.
Squaring and normalizing the resulting amplitudes gives a rotation
invariant measure. Every regular phase has exactly the same weight.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b n : ℕ} [NeZero n]

/-- Per-vertex amplitude for one extra clock reading. -/
noncomputable def penalty (b : ℕ) : ℝ := ((b : ℝ) + 1)⁻¹

/-- A line has n vertices, so it is charged n times. -/
noncomputable def weight (c : Clock b n) : ℝ := penalty b ^ (n * c.extra)

noncomputable def total (b n : ℕ) [NeZero n] : ℝ := ∑ c : Clock b n, weight c ^ 2

noncomputable def mass (c : Clock b n) : ℝ := weight c ^ 2 / total b n

/-- The reading at a fixed column in the normalized mixture. -/
noncomputable def law (n : ℕ) [NeZero n] (i : Fin (b + 1)) : ℝ :=
  ∑ c : Clock b n, if c.phase 0 = i then mass c else 0

theorem penalty_pos (b : ℕ) : 0 < penalty b := by unfold penalty; positivity

theorem penalty_lt_one (hb : 0 < b) : penalty b < 1 :=
  inv_lt_one_of_one_lt₀ (by simpa using Nat.cast_pos (α := ℝ) |>.mpr hb)

theorem weight_pos (c : Clock b n) : 0 < weight c := pow_pos (penalty_pos _) _

theorem weight_le (c : Clock b n) : weight c ^ 2 ≤ total b n :=
  Finset.single_le_sum (f := fun a ↦ weight a ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ c)

theorem total_pos (hb : 0 < b) (hn : b * b ≤ n) : 0 < total b n := by
  obtain ⟨c, _⟩ := exists_minimal hb hn
  exact lt_of_lt_of_le (pow_pos c.weight_pos 2) c.weight_le

theorem mass_nonneg (c : Clock b n) : 0 ≤ mass c :=
  div_nonneg (sq_nonneg _) ((sq_nonneg _).trans c.weight_le)

theorem sum_mass (hb : 0 < b) (hn : b * b ≤ n) : ∑ c : Clock b n, mass c = 1 := by
  simp only [mass, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (total_pos hb hn).ne'

@[simp]
theorem shift_mass (c : Clock b n) (z : ZMod n) : mass (shift z c) = mass c := by
  simp [mass, weight]

theorem sum_law (hb : 0 < b) (hn : b * b ≤ n) : ∑ i : Fin (b + 1), law n i = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simpa using sum_mass hb hn

theorem law_eq (i : Fin (b + 1)) (x : ZMod n) :
    (∑ c : Clock b n, if c.phase x = i then mass c else 0) = law n i := by
  apply Fintype.sum_equiv (shift x)
  intro c
  simp [shift_phase]

theorem n_mul_law (i : Fin (b + 1)) :
    n * law n i = ∑ c : Clock b n, Fintype.card {x // c.phase x = i} * mass c := by
  calc
    _ = ∑ x : ZMod n, ∑ c : Clock b n, if c.phase x = i then mass c else 0 := by
        simp only [law_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [Fintype.card_subtype, ← Finset.sum_filter]

theorem regular_law (n : ℕ) [NeZero n] (i j : Fin b) :
    law n i.castSucc = law n j.castSucc := by
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)
  simp only [n_mul_law, card_regular]

theorem regular_formula (hn : b * b ≤ n) (i : Fin b) :
    law n i.castSucc = (1 - law n (Fin.last b)) / b := by
  have hb : 0 < b := i.pos
  have he := sum_law hb hn
  rw [Fin.sum_univ_castSucc] at he
  have hu : ∑ j : Fin b, law n j.castSucc = b * law n i.castSucc := by
    simp_rw [fun j ↦ regular_law n j i]
    simp
  rw [hu] at he
  rw [eq_div_iff (by positivity : (b : ℝ) ≠ 0)]
  linarith

end Clock

end TNLean.PEPS.Approximation.Periodic
