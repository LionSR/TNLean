/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram

/-!
# The cost of the energy estimates

The merge tree computes, besides the spaces, an estimate of the least energy of every interval.
This module bounds the declared cost of these estimates over all merges by an explicit polynomial.
For a gapped degenerate ground space (ALVV, arXiv:1602.08828v2, Theorem 6.1, `t:alg1`) it gives a
polynomial bound in the length of the chain.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.sq_regionalEnergyMPOBond_le`
* `TNLean.MPS.AreaLaw.ALVV.max_mul_energyEstimateCost_le_mul_pow`

**Scope restriction (cost model):** the bounds are on declared costs in exact arithmetic; see
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

/-- The squared bond dimension of the energy operators is at most `q³²⁰ (L + 2)^P` once
`P ≥ 60 log q`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem sq_regionalEnergyMPOBond_le {L q P : ℕ} (hP : 60 * Real.log (q : ℝ) ≤ P) :
    (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤
      Real.exp (320 * Real.log (q : ℝ)) * ((L : ℝ) + 2) ^ P := by
  have hlog : 0 ≤ Real.log ((L : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  calc (regionalEnergyMPOBond L q : ℝ) ^ 2
      ≤ Real.exp ((30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 2
    _ = Real.exp (320 * Real.log (q : ℝ) +
          60 * Real.log (q : ℝ) * Real.log ((L : ℝ) + 2)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (320 * Real.log (q : ℝ) + P * Real.log ((L : ℝ) + 2)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]

/-- **The cost of all energy estimates in terms of the parameters.** If `L, q, D, d ≤ E`, the bond
dimension of the spaces is at most `E⁶`, and the bond dimension of the family and the squared bond
dimension of the energy operators are at most `B`, then the estimates at all merges cost at most
`5 B³ E³⁵`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem max_mul_energyEstimateCost_le_mul_pow {L q D Bop d b : ℕ} {E B : ℝ} (hE : 1 ≤ E)
    (hB : 1 ≤ B) (hL : (L : ℝ) ≤ E) (hq : (q : ℝ) ≤ E) (hD : (D : ℝ) ≤ E) (hd : (d : ℝ) ≤ E)
    (hb : (b : ℝ) ≤ E ^ 6) (hBop : (Bop : ℝ) ≤ B)
    (hR : (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤ B) :
    ((max 1 L * energyEstimateCost L q D Bop d b : ℕ) : ℝ) ≤ 5 * B ^ 3 * E ^ 35 := by
  have hb' : ((max 1 b : ℕ) : ℝ) ≤ E ^ 6 := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le (one_le_pow₀ hE) hb
  have hL' : ((max 1 L : ℕ) : ℝ) ≤ E := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le hE hL
  have h {j k : ℕ} (hj : j ≤ 3) (hk : k ≤ 35) : B ^ j * E ^ k ≤ B ^ 3 * E ^ 35 :=
    mul_le_mul (pow_le_pow_right₀ hB hj) (pow_le_pow_right₀ hE hk) (by positivity)
      (by positivity)
  have h1 := h (j := 0) (k := 1) (by decide) (by decide)
  have h2 := h (j := 1) (k := 4) (by decide) (by decide)
  have h3 := h (j := 2) (k := 23) (by decide) (by decide)
  rw [Nat.cast_mul]
  simp only [energyEstimateCost, energyEstimateBond, applyWordFamilyCost, compressedEnergyCost,
    pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  calc _ ≤ E * (E * E ^ 2 * B + (1 + E * (E * E) * E * E ^ 2 * B ^ 2 * (E * E * E ^ 6) ^ 2) +
        (1 + E * E ^ 2 * B * (E * (E * E) * (B * (E * E * E ^ 6))) ^ 2 *
          (E * (E * E)) ^ 3)) := by gcongr
    _ = 2 * (B ^ 0 * E ^ 1) + B ^ 1 * E ^ 4 + B ^ 2 * E ^ 23 + B ^ 3 * E ^ 35 := by ring
    _ ≤ 5 * B ^ 3 * E ^ 35 := by linarith only [h1, h2, h3]

end TNLean.MPS.AreaLaw.ALVV
