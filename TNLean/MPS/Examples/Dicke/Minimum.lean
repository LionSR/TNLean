/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.SharpClock
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The minimal periodic bond dimension of the W state

Each length allows an independent pair of complex matrices. The minimum divided by
the square root of the ring length tends to one over the full sequence of lengths.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace MPSTensor

variable {N D : ℕ}

/-- The least bond dimension of an exact one-site translation-invariant periodic
representation of the unnormalized W state. -/
def periodicWBond (N : ℕ) : ℕ :=
  sInf {D : ℕ | ∃ T : MPSTensor 2 D, IsPeriodicWState T N}

/-- A periodic representation attaining the minimum exists. -/
theorem exists_isPeriodicWState_periodicWBond (hN : 0 < N) :
    ∃ T : MPSTensor 2 (periodicWBond N), IsPeriodicWState T N := by
  obtain ⟨D, _, c, hc⟩ := exists_isPeriodicWState_lt_six_mul_sqrt hN
  exact Nat.sInf_mem (s := {D : ℕ | ∃ T : MPSTensor 2 D, IsPeriodicWState T N}) ⟨D, c.tensor, hc⟩

/-- Minimality among arbitrary complex letters, including singular ones. -/
theorem periodicWBond_le {T : MPSTensor 2 D} (h : IsPeriodicWState T N) :
    periodicWBond N ≤ D := Nat.sInf_le (show ∃ T : MPSTensor 2 D, IsPeriodicWState T N from ⟨T, h⟩)

/-- All-length two-sided estimate for the minimum. -/
theorem periodicWBond_bounds (hN : 0 < N) :
    N ≤ periodicWBond N ^ 2 ∧ periodicWBond N ≤ N.sqrt + Dicke.clockOverhead N := by
  obtain ⟨T, hT⟩ := exists_isPeriodicWState_periodicWBond hN
  obtain ⟨D, hd, c, hc⟩ := exists_isPeriodicWState_le_sqrt_add_clockOverhead hN
  exact ⟨le_sq_of_isPeriodicWState T hT, (periodicWBond_le hc).trans hd⟩

/-- The optimal periodic bond dimension has leading constant one at scale
\(\sqrt N\), over all positive integer lengths. -/
theorem tendsto_periodicWBond_div_sqrt :
    Tendsto (fun N : ℕ ↦ (periodicWBond N : ℝ) / Real.sqrt N) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((k + 1) ^ 8),
    Dicke.eventually_clockOverhead_pow_le 2] with N hN hlarge he
  obtain ⟨hl, hu⟩ := periodicWBond_bounds hN
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hlo : Real.sqrt N ≤ periodicWBond N :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hl⟩
  have hhi : (N.sqrt : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' N)
  have he' : (k + 1) ^ 8 * Dicke.clockOverhead N ^ 8 ≤ N ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ' N]
    exact Nat.mul_le_mul hlarge he
  have hb : ((k : ℝ) + 1) * Dicke.clockOverhead N ≤ Real.sqrt N := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hpos.le
    rw [mul_pow, show (8 : ℕ) = 2 * 4 by decide, pow_mul (Real.sqrt _),
      Real.sq_sqrt (by positivity)]
    exact_mod_cast he'
  have hs : (Dicke.clockOverhead N : ℝ) ≤ 1 / ((k : ℝ) + 1) * Real.sqrt N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hb
  have hc : (periodicWBond N : ℝ) ≤ N.sqrt + (Dicke.clockOverhead N : ℝ) := by exact_mod_cast hu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by simpa using hlo)))]
  refine lt_of_le_of_lt ?_ hk
  rw [sub_le_iff_le_add, div_le_iff₀ hpos]
  linarith

end MPSTensor
