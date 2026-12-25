/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Families bounded by `exp (O(Q))`

A family `f` of real numbers is bounded by `exp (O(Q))` if there is one constant `C` with
`|f i| ≤ exp (C * Q i)` for every index `i`. If `Q ≥ 1`, such families are closed under sums,
products, fixed powers, maxima and rounding, and logarithms of families of numbers `≥ 1` are `O(Q)`.
The quasipolynomial cost estimates of ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`) follow from
these rules with no explicit constants. Bounds `f = O(Q)` uniform in the index are written
`f =O[⊤] Q`.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open Asymptotics

variable {ι : Type*} {Q Q' f g : ι → ℝ}

/-- `f` is at most `exp (O(Q))`, with one constant for all indices. -/
def IsExpBigO (Q f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ Real.exp (C * Q i)

/-- Domination up to a constant that holds for every index. -/
theorem isBigO_top_of_abs_le (c : ℝ) (h : ∀ i, |f i| ≤ c * |g i|) : f =O[⊤] g :=
  isBigO_top.mpr ⟨c, h⟩

/-- A constant is `O(Q)` if `Q ≥ 1`. -/
theorem isBigO_top_const (hQ : ∀ i, 1 ≤ Q i) (c : ℝ) : (fun _ ↦ c) =O[⊤] Q :=
  isBigO_top_of_abs_le |c| fun i ↦
    le_mul_of_one_le_right (abs_nonneg c) ((hQ i).trans (le_abs_self _))

namespace IsExpBigO

theorem of_abs_le (hg : IsExpBigO Q g) (h : ∀ i, |f i| ≤ |g i|) : IsExpBigO Q f :=
  let ⟨C, hC, hb⟩ := hg
  ⟨C, hC, fun i ↦ (h i).trans (hb i)⟩

/-- The exponential of an `O(Q)` family. -/
theorem exp (hQ : ∀ i, 1 ≤ Q i) (h : f =O[⊤] Q) : IsExpBigO Q fun i ↦ Real.exp (f i) := by
  obtain ⟨C, hC⟩ := isBigO_top.mp h
  refine ⟨|C|, abs_nonneg C, fun i ↦ ?_⟩
  have hQi := zero_le_one.trans (hQ i)
  have h1 := hC i
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hQi] at h1
  rw [Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hQi)))

/-- An `O(Q)` family is at most `exp (O(Q))`. -/
theorem of_isBigO (hQ : ∀ i, 1 ≤ Q i) (h : f =O[⊤] Q) : IsExpBigO Q f :=
  (exp hQ h.norm_left).of_abs_le fun i ↦ by
    rw [Real.abs_exp]; exact (Real.add_one_le_exp ‖f i‖).trans' (by simp)

/-- Constants are at most `exp (O(Q))`. -/
theorem const (hQ : ∀ i, 1 ≤ Q i) (c : ℝ) : IsExpBigO Q fun _ ↦ c :=
  of_isBigO hQ (isBigO_top_const hQ c)

/-- Passing to a larger scale. -/
theorem trans_isBigO (h : IsExpBigO Q f) (hQ' : ∀ i, 1 ≤ Q' i) (hQQ : Q =O[⊤] Q') :
    IsExpBigO Q' f := by
  obtain ⟨C, _, hC⟩ := h
  exact (exp hQ' (hQQ.const_mul_left C)).of_abs_le fun i ↦ by rw [Real.abs_exp]; exact hC i

theorem mul (hf : IsExpBigO Q f) (hg : IsExpBigO Q g) : IsExpBigO Q fun i ↦ f i * g i := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun i ↦ ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) (Real.exp_pos _).le

theorem pow (hf : IsExpBigO Q f) (n : ℕ) : IsExpBigO Q fun i ↦ f i ^ n := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨n * C, by positivity, fun i ↦ ?_⟩
  rw [abs_pow, mul_assoc, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) n

/-- Division by a family whose inverse is at most `exp (O(Q))`. -/
theorem div_pow (hf : IsExpBigO Q f) (hg : IsExpBigO Q fun i ↦ 1 / g i) (n : ℕ) :
    IsExpBigO Q fun i ↦ f i / g i ^ n :=
  (hf.mul (hg.pow n)).of_abs_le fun i ↦ le_of_eq (by rw [one_div_pow, mul_one_div])

theorem add (hQ : ∀ i, 1 ≤ Q i) (hf : IsExpBigO Q f) (hg : IsExpBigO Q g) :
    IsExpBigO Q fun i ↦ f i + g i := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine (const hQ 2).mul ⟨C + D, add_nonneg hC hD, fun i ↦ (Real.abs_exp _).le⟩ |>.of_abs_le
    fun i ↦ ?_
  have hQi := zero_le_one.trans (hQ i)
  have h1 := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := C * Q i) (mul_nonneg hD hQi))
  have h2 := Real.exp_le_exp.mpr (le_add_of_nonneg_left (a := D * Q i) (mul_nonneg hC hQi))
  rw [abs_of_pos (a := 2 * Real.exp ((C + D) * Q i)) (by positivity), add_mul]
  linarith only [abs_add_le (f i) (g i), hf i, hg i, h1, h2]

theorem max (hQ : ∀ i, 1 ≤ Q i) (hf : IsExpBigO Q f) (hg : IsExpBigO Q g) :
    IsExpBigO Q fun i ↦ Max.max (f i) (g i) :=
  (add hQ (hf.of_abs_le (f := fun i ↦ |f i|) fun i ↦ (abs_abs _).le)
    (hg.of_abs_le (f := fun i ↦ |g i|) fun i ↦ (abs_abs _).le)).of_abs_le fun i ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ |f i| + |g i|)]
      exact abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem natFloor (hf : IsExpBigO Q f) : IsExpBigO Q fun i ↦ (⌊f i⌋₊ : ℝ) :=
  hf.of_abs_le fun i ↦ by
    rw [Nat.abs_cast]
    exact (Nat.cast_le.mpr (Nat.floor_le_floor (le_abs_self _))).trans
      (Nat.floor_le (abs_nonneg _))

theorem natCeil (hQ : ∀ i, 1 ≤ Q i) (hf : IsExpBigO Q f) : IsExpBigO Q fun i ↦ (⌈f i⌉₊ : ℝ) :=
  (add hQ (hf.of_abs_le (f := fun i ↦ |f i|) fun i ↦ (abs_abs _).le) (const hQ 1)).of_abs_le
    fun i ↦ by
      rw [Nat.abs_cast, abs_of_nonneg (by positivity : 0 ≤ |f i| + 1)]
      exact (Nat.cast_le.mpr (Nat.ceil_le_ceil (le_abs_self _))).trans
        (Nat.ceil_lt_add_one (abs_nonneg _)).le

/-- Logarithms of numbers `≥ 1` that are at most `exp (O(Q))` are `O(Q)`. -/
theorem log (hf : IsExpBigO Q f) (h1 : ∀ i, 1 ≤ f i) : (fun i ↦ Real.log (f i)) =O[⊤] Q := by
  obtain ⟨C, hC, hf⟩ := hf
  refine isBigO_top_of_abs_le C fun i ↦ ?_
  have h0 := zero_lt_one.trans_le (h1 i)
  rw [abs_of_nonneg (Real.log_nonneg (h1 i))]
  exact ((Real.log_le_iff_le_exp h0).mpr ((le_abs_self _).trans (hf i))).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

/-- A nonnegative family bounded by a polynomial in `L` is at most `exp (O(Q))` if `L` is. -/
theorem of_le_polynomial (hQ : ∀ i, 1 ≤ Q i) (hg : IsExpBigO Q g) (hf0 : ∀ i, 0 ≤ f i) {C : ℝ}
    {p : ℕ} (hf : ∀ i, f i ≤ C * (g i + 1) ^ p) : IsExpBigO Q f :=
  ((const hQ C).mul ((add hQ hg (const hQ 1)).pow p)).of_abs_le fun i ↦ by
    rw [abs_of_nonneg (hf0 i)]; exact (hf i).trans (le_abs_self _)

end IsExpBigO

/-- `exp_growth` proves that a family built from constants, sums, products, fixed powers, maxima and
rounding is at most `exp (O(Q))`, given such hypotheses on its atoms and the lower bound `1 ≤ Q`. -/
syntax "exp_growth" : tactic

macro_rules
  | `(tactic| exp_growth) => `(tactic| with_reducible first
    | assumption
    | exact IsExpBigO.const (by assumption) _
    | refine IsExpBigO.mul ?_ ?_ <;> exp_growth
    | refine IsExpBigO.div_pow ?_ ?_ _ <;> exp_growth
    | refine IsExpBigO.add (by assumption) ?_ ?_ <;> exp_growth
    | refine IsExpBigO.pow ?_ _ <;> exp_growth
    | refine IsExpBigO.max (by assumption) ?_ ?_ <;> exp_growth
    | refine IsExpBigO.natCeil (by assumption) ?_ <;> exp_growth)

end TNLean.MPS.AreaLaw.ALVV
