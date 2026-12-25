/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Families bounded by a power of a scale

A family `f` of real numbers has growth degree at most `a` with respect to a scale `X` if there is
one constant `C` with `|f i| ≤ C * |X i ^ a|` for every index `i`: this is Mathlib's `f =O[⊤] fun i
↦ X i ^ a`. If `X ≥ 1`, degrees add under products, are multiplied by the exponent under fixed
powers, and take the maximum under sums and maxima; rounding up keeps the degree, and the logarithm
of a family of numbers `≥ 1` has degree at most one. The polynomial cost estimates of ALVV,
arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`) follow from these rules with explicit exponents and no
explicit constants.
-/

@[expose] public section

namespace TNLean

open Asymptotics

variable {ι : Type*} {X f g : ι → ℝ} {a b : ℕ}

/-- `f` is at most a constant times `X ^ a`, with one constant for all indices. -/
def IsPolyBigO (X : ι → ℝ) (a : ℕ) (f : ι → ℝ) : Prop :=
  f =O[⊤] fun i ↦ X i ^ a

/-- Domination up to a constant that holds for every index. -/
theorem isBigO_top_of_abs_le (c : ℝ) (h : ∀ i, |f i| ≤ c * |g i|) : f =O[⊤] g :=
  isBigO_top.mpr ⟨c, h⟩

namespace IsPolyBigO

/-- A nonnegative family at most `C * X ^ a` has degree at most `a`. -/
theorem of_le (hX : ∀ i, 1 ≤ X i) (C : ℝ) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ C * X i ^ a) :
    IsPolyBigO X a f :=
  isBigO_top_of_abs_le C fun i ↦ by
    rw [abs_of_nonneg (h0 i), abs_of_nonneg (pow_nonneg (zero_le_one.trans (hX i)) a)]
    exact h i

/-- The constant can be chosen at least one. -/
theorem exists_le (hX : ∀ i, 1 ≤ X i) (h : IsPolyBigO X a f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, f i ≤ C * X i ^ a := by
  obtain ⟨C, hf⟩ := isBigO_top.mp h
  refine ⟨Max.max 1 C, le_max_left _ _, fun i ↦ (le_abs_self _).trans ((hf i).trans ?_)⟩
  have hXi := pow_nonneg (zero_le_one.trans (hX i)) a
  rw [Real.norm_of_nonneg hXi]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hXi

theorem of_abs_le (hg : IsPolyBigO X a g) (h : ∀ i, |f i| ≤ |g i|) : IsPolyBigO X a f :=
  (isBigO_of_le _ h).trans hg

/-- Passing to a larger degree. -/
theorem mono (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hab : a ≤ b) : IsPolyBigO X b f :=
  hf.trans (isBigO_of_le _ fun i ↦ by
    simpa using pow_le_pow_right₀ ((hX i).trans (le_abs_self _)) hab)

/-- Constants have degree zero. -/
theorem const (c : ℝ) : IsPolyBigO X 0 fun _ ↦ c := by
  simpa only [IsPolyBigO, pow_zero] using isBigO_const_const c one_ne_zero ⊤

theorem mul (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (a + b) fun i ↦ f i * g i := by
  simpa only [IsPolyBigO, pow_add] using IsBigO.mul hf hg

theorem pow (hf : IsPolyBigO X a f) (n : ℕ) : IsPolyBigO X (n * a) fun i ↦ f i ^ n := by
  simpa only [IsPolyBigO, pow_mul'] using IsBigO.pow hf n

/-- Division by a power of a family whose inverse is known to have degree at most `b`. -/
theorem div_pow (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b fun i ↦ 1 / g i) (n : ℕ) :
    IsPolyBigO X (a + n * b) fun i ↦ f i / g i ^ n :=
  (hf.mul (hg.pow n)).of_abs_le fun i ↦ le_of_eq (by rw [one_div_pow, mul_one_div])

/-- Summands of the same degree. -/
theorem add_same (hf : IsPolyBigO X a f) (hg : IsPolyBigO X a g) :
    IsPolyBigO X a fun i ↦ f i + g i :=
  IsBigO.add hf hg

theorem add (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (max a b) fun i ↦ f i + g i :=
  (hf.mono hX (le_max_left a b)).add_same (hg.mono hX (le_max_right a b))

/-- Adding a constant does not change the degree. -/
theorem const_add (hX : ∀ i, 1 ≤ X i) (c : ℝ) (hf : IsPolyBigO X a f) :
    IsPolyBigO X a fun i ↦ c + f i :=
  ((const c).mono hX a.zero_le).add_same hf

/-- Adding a constant does not change the degree. -/
theorem add_const (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (c : ℝ) :
    IsPolyBigO X a fun i ↦ f i + c :=
  hf.add_same ((const c).mono hX a.zero_le)

theorem max (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) (hg : IsPolyBigO X b g) :
    IsPolyBigO X (Max.max a b) fun i ↦ Max.max (f i) (g i) :=
  (add hX (IsBigO.norm_left hf) (IsBigO.norm_left hg)).of_abs_le fun _ ↦
    abs_max_le_max_abs_abs.trans
      ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_abs_self _))

theorem natCeil (hX : ∀ i, 1 ≤ X i) (hf : IsPolyBigO X a f) :
    IsPolyBigO X a fun i ↦ (⌈f i⌉₊ : ℝ) :=
  (add_const hX (IsBigO.norm_left hf) 1).of_abs_le fun i ↦ by
    rw [Nat.abs_cast]
    exact (Nat.cast_le.mpr (Nat.ceil_le_ceil (le_abs_self _))).trans
      ((Nat.ceil_lt_add_one (abs_nonneg _)).le.trans (le_abs_self _))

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
    | apply IsPolyBigO.natCeil (by assumption) <;> poly_degree
    | fail "no hypothesis or closure rule gives a growth degree of some part of this family")

/-- `poly_growth` proves `IsPolyBigO X a f`: it passes to the summands of `f`, computes a growth
degree of each with `poly_degree`, and compares it with `a` by `omega`. The context must contain
`∀ i, 1 ≤ X i` and a growth degree of every atom; the atoms and `X` are matched up to reducible
unfolding, so casts have to be pushed inwards and the scale kept opaque.

It fails if some part of `f` is an atom without a hypothesis or an operation without a rule, such as
a subtraction or a real power, and if `omega` does not prove that the computed degree is at most
`a`; the two error messages tell these cases apart. -/
syntax "poly_growth" : tactic

macro_rules
  | `(tactic| poly_growth) => `(tactic| first
    | with_reducible apply IsPolyBigO.add_same <;> poly_growth
    | (apply IsPolyBigO.mono (by assumption); poly_degree
       first | omega | fail "the computed growth degree is not known to be at most the stated one"))

end TNLean
