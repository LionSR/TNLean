/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.NormalForm

/-!
# Endpoint restrictions on the closing letter

Modulo the centralizer only the two extreme placements affect the
first row or the last column of a word. Thus `Y eᵢ` is a combination
of `eᵢ₊₁` and `e_{D−1}` for `i ≤ D−3`. Applying the same reasoning
to one more letter removes the latter term for `i < D−3`.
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

/-- The two ends of any word below the dimension. The scalar `b` is
the same in the first row and the last column. -/
theorem word_endpoints (hn : n + 1 < D) (ha : A ∈ S ^ (n + 1)) :
    ∃ a b d : F, A (c.e (D - 1)) = b • c.e (D - 1) + a • c.e n ∧
      ∀ z, c.p 0 (A z) = b * c.p 0 z + d * c.p 0 (Y ((X ^ n) z)) := by
  obtain ⟨H, f, hh, rfl⟩ := c.decompose hn ha
  obtain ⟨b, hb, hb'⟩ := c.endpoints hh
  refine ⟨f (Fin.last n), b, f 0, ?_, ?_⟩
  · rw [LinearMap.add_apply, hb, LinearMap.sum_apply, Fintype.sum_eq_single (Fin.last n)]
    · simp only [LinearMap.smul_apply, singleWord, Fin.val_last, Nat.add_sub_cancel,
        Nat.sub_self, pow_zero, mul_one, mul_apply_eq_comp, c.reset, c.shift, zero_add]
    · intro i hi
      have hi' : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      simp only [LinearMap.smul_apply, singleWord, mul_apply_eq_comp]
      rw [c.shift_last (by omega : 0 < n + 1 - 1 - i.val)]
      simp
  · intro z
    rw [LinearMap.add_apply, LinearMap.sum_apply, map_add, hb', map_sum, Fintype.sum_eq_single 0]
    · simp [singleWord]
    · intro i hi
      have hi' := Fin.pos_of_ne_zero hi
      simp only [LinearMap.smul_apply, map_smul, singleWord, mul_apply_eq_comp,
        c.first_shift hi', smul_zero]

/-- No return from the last to the first vector has length strictly
between one and `D`. -/
theorem no_short_return (hlo : 2 ≤ n) (hn : n < D) (ha : A ∈ S ^ n) :
    c.p 0 (A (c.e (D - 1))) = 0 := by
  obtain _ | n := n
  · omega
  obtain ⟨a, b, _, hh, _⟩ := c.word_endpoints hn ha
  rw [hh, map_add, map_smul, map_smul, c.coord (by omega : 0 < D),
    c.coord (by omega : 0 < D), ite_eq_right (by omega : (0 : ℕ) ≠ D - 1),
    ite_eq_right (by omega : (0 : ℕ) ≠ n), smul_zero, smul_zero, add_zero]

include c in
/-- Products through the shift are exact-length words. -/
theorem two_letters (i : ℕ) : Y * X ^ i * Y ∈ S ^ (i + 2) := by
  have hm : Y * X ^ i ∈ S ^ (i + 1) := by
    rw [pow_succ']
    exact Submodule.mul_mem_mul c.hy (S.pow_mem_pow c.hx i)
  rw [pow_succ]
  exact Submodule.mul_mem_mul hm c.hy

/-- Only the last two columns can contribute to the first row. -/
theorem first_close_zero {i : ℕ} (hi : i + 2 < D) : c.p 0 (Y (c.e i)) = 0 := by
  have hh := c.no_short_return (by omega) hi (c.two_letters i)
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, c.reset, c.shift, zero_add] at hh

/-- Two-term expansion for each column before the last two. -/
theorem column_pair {i : ℕ} (hi : i + 2 < D) :
    ∃ a b : F, Y (c.e i) = b • c.e (D - 1) + a • c.e (i + 1) := by
  obtain ⟨a, b, _, hh, _⟩ := c.word_endpoints hi (c.two_letters i)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, c.reset, c.shift, zero_add] at hh
  exact ⟨_, _, hh⟩

/-- Before the last three columns the closing letter acts by a
weighted shift. -/
theorem column_step {i : ℕ} (hi : i + 3 < D) :
    ∃ a : F, Y (c.e i) = a • c.e (i + 1) := by
  obtain ⟨a, b, hh⟩ := c.column_pair (i := i) (by omega)
  have hm : Y * (Y * X ^ i * Y) ∈ S ^ (i + 3) := by
    rw [pow_succ']
    exact Submodule.mul_mem_mul c.hy (c.two_letters i)
  have hz := c.no_short_return (by omega) hi hm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, c.reset, c.shift, zero_add,
    hh, map_add, map_smul, map_smul, c.reset, map_add, map_smul, map_smul, c.first_close_zero hi,
    c.coord (by omega : 0 < D), ite_eq_left rfl, smul_zero, add_zero, smul_eq_mul, mul_one] at hz
  exact ⟨a, by simpa [hz] using hh⟩

/-- On the penultimate column, shifting between two closing letters
cannot contribute to the first row at these intermediate lengths. -/
theorem row_recursion {i : ℕ} (hi : 0 < i) (hi' : i + 2 < D) :
    c.p 0 (Y ((X ^ i) (Y (c.e (D - 2))))) = 0 := by
  obtain ⟨_, _, _, _, hh⟩ := c.word_endpoints hi' (c.two_letters i)
  have hz := hh (c.e (D - 2))
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, c.coord (by omega : 0 < D),
    ite_eq_right (by omega : (0 : ℕ) ≠ D - 2), c.shift, c.vanish (by omega :
      D ≤ D - 2 + (i + 1)), map_zero, map_zero, mul_zero, mul_zero, add_zero] at hz

end MPSTensor.WordGrowth.Corank.Chain
