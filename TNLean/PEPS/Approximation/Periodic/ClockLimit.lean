/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.ClockPenalty
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The entire sequence of clock mixtures converges

Any function of two initial readings has a limiting mean. It is
the uniform average over pairs of regular phases. Starting at side
three avoids the coincident edges of smaller simple graphs.
-/

@[expose] public section

open Filter Topology

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b : ℕ}

theorem tendsto_last (hb : 0 < b) :
    Tendsto (fun n ↦ law (n + 3) (Fin.last b)) atTop (𝓝 0) := by
  have hu := tendsto_natCast_atTop_atTop.const_div_atTop (b : ℝ)
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (penalty_pos b).le (penalty_lt_one hb)
  have he := (hu.add hv).comp (tendsto_add_atTop_nat 3)
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun n ↦ law_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop (b * b)] with n hn
  exact last_le hb (by omega)

/-- The limiting phase distribution assigns no mass to the extra position. -/
noncomputable def uniform (i : Fin (b + 1)) : ℝ :=
  if i = Fin.last b then 0 else 1 / b

theorem tendsto_law (hb : 0 < b) (i : Fin (b + 1)) :
    Tendsto (fun n ↦ law (n + 3) i) atTop (𝓝 (uniform i)) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [uniform] using tendsto_last hb
  · have ht := ((tendsto_last hb).const_sub 1).div_const (b : ℝ)
    rw [sub_zero] at ht
    simp only [uniform, Fin.castSucc_ne_last, ite_false]
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (b * b)] with n hn
    exact (regular_formula (by omega) j).symm

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem uniform_mean (f : Fin (b + 1) → E) :
    ∑ i, uniform i • f i = ∑ i : Fin b, (1 / (b : ℝ)) • f i.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp [uniform]

variable [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The value can be a matrix of local density coefficients. -/
theorem tendsto_mean (hb : 0 < b) (f : Fin (b + 1) → E) :
    Tendsto (fun n ↦ ∑ i, law (n + 3) i • f i) atTop
      (𝓝 (∑ i : Fin b, (1 / (b : ℝ)) • f i.castSucc)) := by
  rw [← uniform_mean f]
  exact tendsto_finsetSum _ fun i _ ↦ (tendsto_law hb i).smul_const _

theorem tendsto_grid_mean (hb : 0 < b) (f : Fin (b + 1) → Fin (b + 1) → E) :
    Tendsto (fun n ↦ ∑ i, law (n + 3) i • ∑ j, law (n + 3) j • f i j) atTop
      (𝓝 (∑ i : Fin b, (1 / (b : ℝ)) •
        ∑ j : Fin b, (1 / (b : ℝ)) • f i.castSucc j.castSucc)) := by
  rw [← uniform_mean (fun i ↦ ∑ j : Fin b, (1 / (b : ℝ)) • f i j.castSucc)]
  exact tendsto_finsetSum _ fun i _ ↦ (tendsto_law hb i).smul (tendsto_mean hb (f i))

end Clock

end TNLean.PEPS.Approximation.Periodic
