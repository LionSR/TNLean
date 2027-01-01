/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Halves

/-!
# Room for exponentially many blocks

The first factor of the number of copies appears inside the
information estimate. The second factor multiplies the entropy
bound. Absorb each using half of the available exponential rate.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension
open Filter TorusSeams

variable {a r K C s : ℝ}

theorem reduced_rate (hs : 0 ≤ s) (ha : 2 * a ≤ r)
    (hK : K ≤ Real.exp (a * s)) :
    K * Real.exp (-(r * s)) ≤ Real.exp (-(a * s)) := by
  refine (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha hs]

theorem error_mono {μ ν : ℝ} (h : μ ≤ ν) : 2 * seamError μ ≤ 2 * seamError ν := by
  unfold seamError
  gcongr

theorem joined_rate (hs : 0 ≤ s) (ha : 2 * a ≤ r) (hC : 0 ≤ C)
    (hK : K ≤ Real.exp (a * s)) :
    2 * seamError (K * (C * Real.exp (-(r * s)))) ≤
      2 * seamError (C * Real.exp (-(r / 2 * s))) := by
  rw [mul_left_comm K]
  apply error_mono
  exact mul_le_mul_of_nonneg_left (reduced_rate hs (by linarith)
    (hK.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)))) hC

theorem total_rate {ε B : ℝ} (hs : 0 ≤ s) (ha : 2 * a ≤ r) (hK : K ≤ Real.exp (a * s))
    (h₁ : 1 ≤ K) (hε : 0 ≤ ε) (he : ε + 2 * B ≤ Real.exp (-(r * s)))
    (hl : Real.exp (-(a * s)) < Real.log 2) :
    K * B < Real.log 2 ∧ ε + 2 * (K * B) ≤ Real.exp (-(a * s)) := by
  have h₂ : ε + 2 * (K * B) ≤ Real.exp (-(a * s)) := by
    have h := mul_le_mul_of_nonneg_left he (zero_le_one.trans h₁)
    have h' := h.trans (reduced_rate hs ha hK)
    linarith only [h', le_mul_of_one_le_left hε h₁]
  exact ⟨by linarith only [hl, h₂, hε, Real.log_pos (by norm_num : (1 : ℝ) < 2)], h₂⟩

/-- Both losses are absorbed uniformly for every positive number
of blocks up to `exp (a*s)`. -/
theorem extension_cost {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    {f : ℝ → ℝ} (hf : ExpBound f) (q : ℕ) (D : ℝ) :
    ∃ a : ℝ, 0 < a ∧ 2 * a ≤ r ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : ℕ, (n : ℝ) ≤ D * s →
      ∀ K : ℝ, 1 ≤ K → K ≤ Real.exp (a * s) →
      let ε := 2 * seamError (C * Real.exp (-(r / 2 * s)))
      let B := K * (f s + 12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q))
      B < Real.log 2 ∧ ε + 2 * B ≤ Real.exp (-(a * s)) := by
  obtain ⟨d, hd, s₁, he⟩ := extraction_cost
    ((ExpBound.exp (half_pos hr)).scale hC.le).seam hf q D
  let a := min r d / 2
  have ha : 0 < a := half_pos (lt_min hr hd)
  have har : 2 * a ≤ r := by unfold a; linarith [min_le_left r d]
  have had : 2 * a ≤ d := by unfold a; linarith [min_le_right r d]
  obtain ⟨s₂, hl⟩ := eventually_atTop.mp ((ExpBound.exp ha).small (Real.log_pos one_lt_two))
  refine ⟨a, ha, har, max 0 (max s₁ s₂), ?_⟩
  intro s hs n hn K h₁ hK
  simp only [max_le_iff] at hs
  exact total_rate hs.1 had hK h₁ (by unfold seamError; positivity)
    (he s hs.2.1 n hn).2 (hl s hs.2.2)

end TNLean.PEPS.TorusExtension
