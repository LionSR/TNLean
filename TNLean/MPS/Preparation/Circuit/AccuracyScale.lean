/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation

/-!
# The block length for a prescribed accuracy

A ring of `N` sites cut into blocks of `q` sites is prepared up to an error `K N^k e^{-r q}` in a
depth `cost q`. For a prescribed error `ε` one takes `q = ⌈a log(N/ε) + b⌉`. If `q` exceeds `N`,
the ring is prepared exactly as a single block, and rings below a fixed length are prepared
exactly in bounded depth. The depth is then at most a constant times `f (log(N/ε))`, where
`cost q ≤ c f x` whenever `q ≤ a x + b`: `f x = x` for circuits whose depth is linear in the block
length, `f x = log(x + 1)` for trees.

This is the choice of the block length in arXiv:2307.01696, Supplemental Material, proof of
Theorem 1.

## Main results

* `MPSPreparation.exists_depth_le_of_block_error` — the depth for a prescribed accuracy.
* `MPSPreparation.exists_linear_cost_le`, `MPSPreparation.exists_tree_cost_le` — the two rates.

## References

* arXiv:2307.01696, Supplemental Material, proof of Theorem 1.
-/

@[expose] public section

namespace MPSPreparation

/-- A depth `C q` is at most a constant times `x` for `q ≤ a x + b` and `x ≥ log 2`. -/
theorem exists_linear_cost_le (C : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, Real.log 2 ≤ x → ∀ q : ℕ, (q : ℝ) ≤ a * x + b →
      ((C * q : ℕ) : ℝ) ≤ c * x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C * (a + b / Real.log 2), by positivity, fun x hx q hq => ?_⟩
  have hbx : b ≤ b / Real.log 2 * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hx hb
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hq, hbx]) (Nat.cast_nonneg C)

/-- A depth `C (⌊log₂ q⌋ + 1)` is at most a constant times `log(x + 1)` for `q ≤ a x + b` and
`x ≥ log 2`. -/
theorem exists_tree_cost_le (C : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, Real.log 2 ≤ x → ∀ q : ℕ, (q : ℝ) ≤ a * x + b →
      ((C * (Nat.log 2 q + 1) : ℕ) : ℝ) ≤ c * Real.log (x + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith only [hl2])
  have hlogb : 0 ≤ Real.logb 2 (a + b + 1) :=
    Real.logb_nonneg one_lt_two (by linarith only [ha, hb])
  refine ⟨_, by positivity, fun x hx q hq => natCast_mul_succ_le_mul_log ha hb hx ?_⟩
  have hx0 : 0 ≤ a * x := mul_nonneg ha.le (hl2.le.trans hx)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simpa using by linarith only [hx0, hb]
  · have : (2 : ℝ) ^ Nat.log 2 q ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 hq0.ne'
    linarith only [this, hq]

/-- The rate `log(x + 1)` is positive at `log 2`. -/
theorem log_log_two_add_one_pos : 0 < Real.log (Real.log 2 + 1) :=
  Real.log_pos (by linarith only [Real.log_pos one_lt_two])

/-- The rate `log(x + 1)` increases from `log 2` on. -/
theorem monotoneOn_log_add_one :
    MonotoneOn (fun x : ℝ => Real.log (x + 1)) (Set.Ici (Real.log 2)) := fun x hx y _ hxy => by
  have h : Real.log 2 ≤ x := hx
  exact Real.log_le_log (by linarith only [Real.log_pos one_lt_two, h]) (by linarith only [hxy])

/-- **Depth for a prescribed accuracy.** Let `G N T δ` say that a ring of `N` sites is prepared in
depth `T` with error `δ`. Suppose that, for `N ≥ 2` in a set of admissible lengths,

* blocks of `Lmin ≤ q ≤ N` sites give the error `K N^k e^{-r q}` in depth `cost q`;
* a single block of `N ≥ Lmin` sites gives the error `0` in depth `cost N`;
* rings of `N < Lmin` sites have error `0` in depth `Ks`.

If `cost q` is at most a multiple of `f x` for `q ≤ a x + b`, then every accuracy `0 < ε ≤ 1` is
reached in depth at most `c f(log(N/ε))`, with `c` independent of `N` and `ε`.

arXiv:2307.01696, Supplemental Material, proof of Theorem 1. -/
theorem exists_depth_le_of_block_error {G : ℕ → ℕ → ℝ → Prop} {admissible : ℕ → Prop}
    (hG : ∀ {N T δ δ'}, δ ≤ δ' → G N T δ → G N T δ')
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (k Lmin Ks : ℕ) (cost : ℕ → ℕ) (f : ℝ → ℝ)
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    (hcost : ∀ a b : ℝ, 0 < a → 0 ≤ b → ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, Real.log 2 ≤ x →
      ∀ q : ℕ, (q : ℝ) ≤ a * x + b → (cost q : ℝ) ≤ c * f x)
    (hlong : ∀ N q, 2 ≤ N → admissible N → Lmin ≤ q → 0 < q → q ≤ N →
      G N (cost q) (K * ((N : ℝ) ^ k * Real.exp (-(r * q)))))
    (hwhole : ∀ N, 2 ≤ N → admissible N → Lmin ≤ N → G N (cost N) 0)
    (hshort : ∀ N, 2 ≤ N → admissible N → N < Lmin → G N Ks 0) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ, 2 ≤ N → admissible N →
      ∃ T : ℕ, (T : ℝ) ≤ c * f (Real.log (N / ε)) ∧ G N T ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := max (k : ℝ) 1 / r with ha
  set b : ℝ := max (Real.log K) 0 / r + Lmin + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hmax : 0 ≤ max (Real.log K) 0 / r := by positivity
  obtain ⟨c, hc0, hc⟩ := hcost a (b + 1) ha0 (by linarith only [hb0])
  refine ⟨c + Ks / f (Real.log 2), fun ε hε hε1 N hN hadm => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2.trans (le_div_self (by positivity) hε hε1))
  set x := Real.log (N / ε)
  have hax : 0 ≤ a * x := mul_nonneg ha0.le (hl2.le.trans hx)
  have hfx : f (Real.log 2) ≤ f x := hf Set.self_mem_Ici hx hx
  have hKs : 0 ≤ Ks / f (Real.log 2) * f x := by
    have := hf0.trans_le hfx
    positivity
  have hle : ∀ q : ℕ, (q : ℝ) ≤ a * x + (b + 1) →
      (cost q : ℝ) ≤ (c + Ks / f (Real.log 2)) * f x := fun q hq => by
    rw [add_mul]
    linarith only [hc x hx q hq, hKs]
  have hQq := Nat.le_ceil (a * x + b)
  have hqQ : (⌈a * x + b⌉₊ : ℝ) < a * x + b + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hax, hb0])
  set q := ⌈a * x + b⌉₊
  by_cases hqN : q ≤ N
  · have hLq : Lmin + 1 ≤ q := by
      exact_mod_cast (show ((Lmin : ℝ) + 1) ≤ q by linarith only [hQq, hax, hb, hmax])
    refine ⟨cost q, hle q (by linarith only [hqQ]), hG ?_
      (hlong N q hN hadm (by omega) (by omega) hqN)⟩
    exact mul_pow_mul_exp_neg_le_of_le hK hr (by linarith only [hN2]) hε hε1 le_rfl
      (by linarith only [hb, (Nat.cast_nonneg Lmin : (0 : ℝ) ≤ Lmin)]) hQq
  · have hNq : (N : ℝ) ≤ q := by exact_mod_cast (not_le.mp hqN).le
    by_cases hNL : Lmin ≤ N
    · exact ⟨cost N, hle N (by linarith only [hNq, hqQ]), hG hε.le (hwhole N hN hadm hNL)⟩
    · refine ⟨Ks, ?_, hG hε.le (hshort N hN hadm (not_le.mp hNL))⟩
      have h1 : 0 ≤ c * f x := mul_nonneg hc0 (hf0.le.trans hfx)
      have h2 : (Ks : ℝ) ≤ Ks / f (Real.log 2) * f x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hf0]
        exact mul_le_mul_of_nonneg_left hfx (Nat.cast_nonneg _)
      rw [add_mul]
      linarith only [h1, h2]

end MPSPreparation
