/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Families bounded by a power of a scale

A family `f` of real numbers has growth degree at most `a` with respect to a scale `X` if there is
one constant `C` with `|f i| ≤ C * X i ^ a` for every index `i`. If `X ≥ 1`, degrees add under
products, are multiplied by the exponent under fixed powers, and take the maximum under sums and
maxima; rounding up keeps the degree, and the logarithm of a family of numbers `≥ 1` has degree at
most one. The polynomial cost estimates of ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`) follow
from these rules with explicit exponents and no explicit constants.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

variable {ι : Type*} {X f g : ι → ℝ} {a b : ℕ}

/-- `f` is at most a constant times `X ^ a`, with one constant for all indices. -/
def IsPolyBigO (X : ι → ℝ) (a : ℕ) (f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * X i ^ a

namespace IsPolyBigO

/-- A nonnegative family at most `C * X ^ a` has degree at most `a`. -/
theorem of_le (hX : ∀ i, 1 ≤ X i) (C : ℝ) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ C * X i ^ a) :
    IsPolyBigO X a f :=
  ⟨|C|, abs_nonneg C, fun i ↦ by
    have hXi := zero_le_one.trans (hX i)
    rw [abs_of_nonneg (h0 i)]
    exact (h i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hXi a))⟩

/-- The constant can be chosen at least one. -/
theorem exists_le (hX : ∀ i, 1 ≤ X i) (h : IsPolyBigO X a f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, f i ≤ C * X i ^ a := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C + 1, le_add_of_nonneg_left hC, fun i ↦ (le_abs_self _).trans ((hf i).trans ?_)⟩
  have hXi := zero_le_one.trans (hX i)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hXi a)

theorem of_abs_le (hg : IsPolyBigO X a g) (h : ∀ i, |f i| ≤ |g i|) : IsPolyBigO X a f :=
  let ⟨C, hC, hb⟩ := hg
  ⟨C, hC, fun i ↦ (h i).trans (hb i)⟩

/-- Passing to a larger degree. -/
theorem mono (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hab : a ≤ b) : IsPolyBigO X b f := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun i ↦ (hf i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hX i) hab) hC)⟩

/-- Constants have degree zero. -/
theorem const (c : ℝ) : IsPolyBigO X 0 fun _ ↦ c :=
  ⟨|c|, abs_nonneg c, fun i ↦ by rw [pow_zero, mul_one]⟩

theorem mul (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (a + b) fun i ↦ f i * g i := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun i ↦ ?_⟩
  calc |f i * g i| ≤ (C * X i ^ a) * (D * X i ^ b) := by
        rw [abs_mul]
        exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = C * D * X i ^ (a + b) := by ring

theorem pow (hf : IsPolyBigO X a f) (n : ℕ) : IsPolyBigO X (n * a) fun i ↦ f i ^ n := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C ^ n, pow_nonneg hC n, fun i ↦ ?_⟩
  rw [abs_pow, mul_comm n a, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) n

/-- Division by a power of a family whose inverse is known to have degree at most `b`. -/
theorem div_pow (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b fun i ↦ 1 / g i) (n : ℕ) :
    IsPolyBigO X (a + n * b) fun i ↦ f i / g i ^ n :=
  (hf.mul (hg.pow n)).of_abs_le fun i ↦ le_of_eq (by rw [one_div_pow, mul_one_div])

theorem add (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (max a b) fun i ↦ f i + g i := by
  obtain ⟨C, hC, hf⟩ := hf.mono hX (le_max_left a b)
  obtain ⟨D, hD, hg⟩ := hg.mono hX (le_max_right a b)
  refine ⟨C + D, add_nonneg hC hD, fun i ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf i) (hg i))

/-- Summands of the same degree. -/
theorem add_same (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hg : IsPolyBigO X a g) :
    IsPolyBigO X a fun i ↦ f i + g i :=
  (add hX hf hg).mono hX (max_self a).le

/-- Adding a constant does not change the degree. -/
theorem const_add (hX : ∀ i, 1 ≤ X i) (c : ℝ) (hf : IsPolyBigO X a f) :
    IsPolyBigO X a fun i ↦ c + f i :=
  (add hX (const c) hf).mono hX (max_le a.zero_le le_rfl)

/-- Adding a constant does not change the degree. -/
theorem add_const (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (c : ℝ) :
    IsPolyBigO X a fun i ↦ f i + c :=
  (add hX hf (const c)).mono hX (max_le le_rfl a.zero_le)

theorem max (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (Max.max a b) fun i ↦ Max.max (f i) (g i) :=
  (add hX (hf.of_abs_le (f := fun i ↦ |f i|) fun i ↦ (abs_abs _).le)
    (hg.of_abs_le (f := fun i ↦ |g i|) fun i ↦ (abs_abs _).le)).of_abs_le fun i ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ |f i| + |g i|)]
      exact abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem natCeil (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) :
    IsPolyBigO X a fun i ↦ (⌈f i⌉₊ : ℝ) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C + 1, by positivity, fun i ↦ ?_⟩
  have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.ceil_le_ceil (le_abs_self (f i)))
  have h2 := (Nat.ceil_lt_add_one (abs_nonneg (f i))).le
  rw [Nat.abs_cast]
  linarith only [h1, h2, hf i, one_le_pow₀ (hX i) (n := a)]

/-- The logarithm of numbers `≥ 1` that are polynomial in the scale has degree at most one. -/
theorem log (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (h1 : ∀ i, 1 ≤ f i) :
    IsPolyBigO X 1 fun i ↦ Real.log (f i) := by
  obtain ⟨C, hC, hf⟩ := hf.exists_le hX
  refine of_le hX (Real.log C + a) (fun i ↦ Real.log_nonneg (h1 i)) fun i ↦ ?_
  have hX0 := zero_lt_one.trans_le (hX i)
  have hC0 := zero_lt_one.trans_le hC
  have h := Real.log_le_log (zero_lt_one.trans_le (h1 i)) (hf i)
  rw [Real.log_mul hC0.ne' (by positivity), Real.log_pow] at h
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_self hX0.le) a.cast_nonneg
  have h3 := le_mul_of_one_le_right (Real.log_nonneg hC) (hX i)
  rw [pow_one, add_mul]
  linarith only [h, h2, h3]

theorem sqrt (hf : IsPolyBigO X a f) (h1 : ∀ i, 1 ≤ f i) :
    IsPolyBigO X a fun i ↦ Real.sqrt (f i) :=
  hf.of_abs_le fun i ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (zero_le_one.trans (h1 i))]
    exact Real.sqrt_le_self_iff.mpr (.inr (h1 i))

end IsPolyBigO

/-- `poly_degree` computes a growth degree of a family built from constants, sums, products, fixed
powers, maxima and rounding, given growth degrees of its atoms and the lower bound `1 ≤ X`. -/
syntax "poly_degree" : tactic

macro_rules
  | `(tactic| poly_degree) => `(tactic| with_reducible first
    | assumption
    | exact IsPolyBigO.const _
    | apply IsPolyBigO.mul <;> poly_degree
    | apply IsPolyBigO.div_pow <;> poly_degree
    | apply IsPolyBigO.const_add (by assumption); poly_degree
    | apply IsPolyBigO.add_const (by assumption); poly_degree
    | apply IsPolyBigO.add (by assumption) <;> poly_degree
    | apply IsPolyBigO.pow <;> poly_degree
    | apply IsPolyBigO.max (by assumption) <;> poly_degree
    | apply IsPolyBigO.natCeil (by assumption) <;> poly_degree)

/-- `poly_growth` proves `IsPolyBigO X a f`: it passes to the summands of `f`, computes a growth
degree of each with `poly_degree`, and compares it with `a`. -/
syntax "poly_growth" : tactic

macro_rules
  | `(tactic| poly_growth) => `(tactic| first
    | with_reducible apply IsPolyBigO.add_same (by assumption) <;> poly_growth
    | (apply IsPolyBigO.mono (by assumption); poly_degree; omega))

end TNLean.MPS.AreaLaw.ALVV
