/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.ShiftEntries
import Mathlib.LinearAlgebra.Trace

/-!
# Closing returns at the classical Wielandt length

The word `Y X^(D−1)` is a rank-one idempotent. It fills out any
return to the first vector by arbitrary positive multiples of `D`.
This rules out shortcuts of length `D−1`, and, in odd dimension,
also of length `D−2`.
-/
@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank.Chain

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {D : ℕ} (c : Chain S X Y D) {A H : End F V}

variable (hz : S ^ (D * (D - 1) + 1) ≤ ker (trace F V))

include c in
/-- The closing letter after any number of shifts. -/
theorem after_shift (i : ℕ) : Y * X ^ i ∈ S ^ (i + 1) := by
  rw [pow_succ']
  exact Submodule.mul_mem_mul c.hy (S.pow_mem_pow c.hx i)

include hz

/-- A return that can be extended to the target length by complete
circuits would give a word of nonzero trace. -/
theorem no_return (ha : A ∈ S ^ n) (m : ℕ)
    (hm : n + D * (m + 1) = D * (D - 1) + 1) : c.p 0 (A (c.e 0)) = 0 := by
  have hd := c.hd
  let P := (c.p 0).smulRight (c.e 0)
  have hp : P ∈ S ^ D := by
    have he : Y * X ^ (D - 1) = P := by
      ext z
      rw [c.last_power, mul_apply_eq_comp, smulRight_apply, map_smul, c.reset]
      rfl
    have hh := c.after_shift (D - 1)
    rwa [he, Nat.sub_add_cancel (by omega : 1 ≤ D)] at hh
  have hi : IsIdempotentElem P := by
    change P * P = P
    ext z
    simp [P, smulRight_apply, c.coord (by omega : 0 < D)]
  have ht := Submodule.mul_mem_mul ha ((S ^ D).pow_mem_pow hp (m + 1))
  rw [← pow_mul, ← pow_add, hm, hi.pow_succ_eq] at ht
  have he : A * P = (c.p 0).smulRight (A (c.e 0)) := by
    ext z
    simp [P, smulRight_apply]
  have : Module.Finite F V := Module.Finite.of_basis c.b
  have hh := mem_ker.mp (hz ht)
  rwa [he, trace_smulRight] at hh

omit hz in
private theorem power_pair {x u : V} {a b : F} (he : A x = a • x + b • u) (hu : A u = 0)
    (n : ℕ) : ∃ d : F, (A ^ n) x = a ^ n • x + d • u := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨a ^ n * b, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hd, map_add, map_smul, map_smul, hu, smul_zero,
      add_zero, he, smul_add, smul_smul, smul_smul, pow_succ]

/-- Iterating a shortcut of length `D−1` exactly `D−1` times leaves
room for one complete circuit. -/
theorem first_zero : c.p 0 c.w = 0 := by
  have hd := c.hd
  by_contra h
  let A := Y * X ^ (D - 2)
  have he : A (c.e 0) = c.p 0 c.w • c.e 0 + c.p (D - 1) c.w • c.e (D - 1) := by
    have hh := c.penultimate
    rw [c.interior_zero_of_first h (j := 1) le_rfl (by omega), zero_smul, add_zero] at hh
    unfold A
    rw [mul_apply_eq_comp, c.shift, zero_add]
    exact hh
  have hu : A (c.e (D - 1)) = 0 := by
    unfold A
    rw [mul_apply_eq_comp, c.shift_last (by omega : 0 < D - 2), map_zero]
  obtain ⟨d, hh⟩ := power_pair he hu (D - 1)
  have hm := (S ^ (D - 2 + 1)).pow_mem_pow (c.after_shift (D - 2)) (D - 1)
  rw [← pow_mul] at hm
  have hi : (D - 2 + 1) * (D - 1) + D * (0 + 1) = D * (D - 1) + 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
    rw [hk, show 3 + k - 2 = 1 + k by omega, show 3 + k - 1 = 2 + k by omega]
    ring
  have ht := c.no_return hz hm 0 hi
  rw [hh, map_add, map_smul, map_smul, c.coord (by omega : 0 < D),
    c.coord (by omega : 0 < D), ite_eq_left rfl, ite_eq_right (by omega),
    smul_zero, add_zero, smul_eq_mul, mul_one] at ht
  exact pow_ne_zero _ h ht

/-- The penultimate column has just two possible nonzero entries. -/
theorem last_pair : c.w = c.p 1 c.w • c.e 1 + c.p (D - 1) c.w • c.e (D - 1) := by
  have he := c.penultimate
  rwa [c.first_zero hz, zero_smul, zero_add] at he

/-- In odd dimension a return to the second vector of length `D−2`
can be repeated `(D−1)/2` times and completed to the target. -/
theorem second_zero_of_odd (ho : Odd D) : c.p 1 c.w = 0 := by
  have hd := c.hd
  by_cases hd' : D = 3
  · simpa only [show D - 2 = 1 by omega] using c.terminal_zero
  obtain ⟨b, hb⟩ := ho
  let A := Y * X ^ (D - 3)
  have he : A (c.e 1) = c.p 1 c.w • c.e 1 + c.p (D - 1) c.w • c.e (D - 1) := by
    unfold A
    rw [mul_apply_eq_comp, c.shift, show 1 + (D - 3) = D - 2 by omega]
    exact c.last_pair hz
  have hu : A (c.e (D - 1)) = 0 := by
    unfold A
    rw [mul_apply_eq_comp, c.shift_last (by omega : 0 < D - 3), map_zero]
  obtain ⟨d, hh⟩ := power_pair he hu b
  have hm := Submodule.mul_mem_mul
    (Submodule.mul_mem_mul (c.after_shift (D - 2))
      ((S ^ (D - 3 + 1)).pow_mem_pow (c.after_shift (D - 3)) b)) c.hx
  rw [← pow_mul, ← pow_add, ← pow_succ] at hm
  have hi : D - 2 + 1 + (D - 3 + 1) * b + 1 + D * (b - 1 + 1) = D * (D - 1) + 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    rw [show b - 1 + 1 = b by omega, hb, hk,
      show 2 * (1 + k) + 1 - 2 = 1 + 2 * k by omega,
      show 2 * (1 + k) + 1 - 3 = 2 * k by omega, Nat.add_sub_cancel]
    ring
  have ht := c.no_return hz hm (b - 1) hi
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, c.step, hh, map_add, map_smul,
    map_smul, c.shift_last (by omega : 0 < D - 2), c.shift, show 1 + (D - 2) = D - 1 by omega,
    smul_zero, add_zero, map_smul, c.reset, map_smul, c.coord (by omega : 0 < D),
    ite_eq_left rfl, smul_eq_mul, mul_one] at ht
  exact Classical.byContradiction fun h ↦ pow_ne_zero _ h ht

private theorem square_at_three (hD : D = 3) : c.p 0 ((Y * Y) (c.e 0)) = 0 := by
  obtain ⟨a, b, hh⟩ := c.column_pair (i := 0) (by omega)
  have hw := c.last_pair hz
  rw [c.second_zero_of_odd hz (by rw [hD]; exact ⟨1, rfl⟩), zero_smul, zero_add] at hw
  have he : (Y * Y) (c.e 0) = b • c.e 0 + a • (c.p (D - 1) c.w • c.e (D - 1)) := by
    rw [mul_apply_eq_comp, hh, map_add, map_smul, map_smul, c.reset, ← hw,
      show 0 + 1 = D - 2 by omega]
    rfl
  have hm : Y * Y ∈ S ^ 2 := by rw [sq]; exact Submodule.mul_mem_mul c.hy c.hy
  have hm' := Submodule.mul_mem_mul hm hm
  rw [← pow_add] at hm'
  have ht := c.no_return hz hm' 0 (by rw [hD])
  rw [mul_apply_eq_comp, he, map_add, map_smul, map_smul, map_smul, he, mul_apply_eq_comp,
    c.reset] at ht
  have hb : b = 0 := by
    simpa [c.coord (by omega : 0 < D), show (0 : ℕ) ≠ D - 1 by omega,
      c.first_close_zero (by omega : 0 + 2 < D)] using ht
  rw [he, hb]
  simp [c.coord (by omega : 0 < D), show 0 ≠ D - 1 by omega]

/-- All columns before the penultimate one follow the shift. At
dimension three the two-letter word requires a separate return. -/
theorem weighted_step {i : ℕ} (hi : i + 2 < D) : ∃ a : F, Y (c.e i) = a • c.e (i + 1) := by
  by_cases hj : i + 3 < D
  · exact c.column_step hj
  have he : c.p 0 ((Y * Y) (c.e i)) = 0 := by
    by_cases hi0 : i = 0
    · rw [hi0]
      exact c.square_at_three hz (by omega)
    have hm : Y * Y ∈ S ^ 2 := by rw [sq]; exact Submodule.mul_mem_mul c.hy c.hy
    obtain ⟨_, _, _, _, h⟩ := c.word_endpoints (n := 1) (by omega) hm
    rw [h, c.coord (by omega : 0 < D), ite_eq_right (Ne.symm hi0), c.shift,
      show i + 1 = D - 2 by omega, ← w, c.first_zero hz, mul_zero, mul_zero, add_zero]
  obtain ⟨a, b, hh⟩ := c.column_pair hi
  rw [mul_apply_eq_comp, hh, map_add, map_smul, map_smul, c.reset, map_add, map_smul,
    map_smul, show i + 1 = D - 2 by omega, ← w, c.first_zero hz, smul_zero, add_zero,
    c.coord (by omega : 0 < D), ite_eq_left rfl, smul_eq_mul, mul_one] at he
  exact ⟨a, by simpa [he] using hh⟩
end MPSTensor.WordGrowth.Corank.Chain
