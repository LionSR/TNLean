/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Tests
public import QICLean.Analysis.Projection.DetectabilityLemma
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Local budgets under conditioning

A contraction on a disjoint region cannot increase the unnormalized
budget. Passing to the difference of two vectors costs at most twice
the sum of their budgets.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSwap

open ContinuousLinearMap TorusSweep

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable {S T : Finset ι} {η : ℝ}

variable {P F O R : E →L[ℂ] E} {u v z w : E} {δ ε ρ α β : ℝ}

theorem budget_mono (ha : Effects a) (h : S ⊆ T) (x : E) :
    budget a S x ≤ budget a T x := by
  rw [budget_eq_sum, budget_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ energy_nonneg (ha.nonneg i) _

theorem budget_contract (ha : Effects a) (hO : ‖O‖ ≤ 1) (hc : ∀ i ∈ S, Commute O (a i))
    (x : E) : budget a S (O x) ≤ budget a S x := by
  rw [budget_eq_sum, budget_eq_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hr : Commute O (CFC.sqrt (a i)) := ((hc i hi).symm.cfcₙ_nnreal NNReal.sqrt).symm
  rw [re_inner_apply_eq_norm_sq_cfcSqrt (ha.nonneg i),
    re_inner_apply_eq_norm_sq_cfcSqrt (ha.nonneg i), ← mul_apply_eq_comp, ← hr.eq,
    mul_apply_eq_comp]
  exact pow_le_pow_left₀ (norm_nonneg _) ((O.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hO)) _

theorem budget_sub (ha : Effects a) (S : Finset ι) (x y : E) :
    budget a S (x - y) ≤ 2 * (budget a S x + budget a S y) := by
  have hz : 0 ≤ budget a S (x + y) := energy_nonneg
    (Finset.sum_nonneg fun i _ ↦ ha.nonneg i) _
  have he : budget a S (x + y) + budget a S (x - y) = 2 * (budget a S x + budget a S y) := by
    simp only [budget, map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    ring
  exact le_trans (le_add_of_nonneg_left hz) he.le

omit [CompleteSpace E] in
theorem budget_smul (a : ι → E →L[ℂ] E) (S : Finset ι) (x : E) (c : ℂ) :
    budget a S (c • x) = ‖c‖ ^ 2 * budget a S x := by
  rw [budget, budget, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.re_ofReal_mul _ _

/-- A whole physical sector has low budget, allowing unconstrained
spectator registers. -/
def Quiet [Fintype ι] (a : ι → E →L[ℂ] E) (P : E →L[ℂ] E) (η : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → budget a Finset.univ (P x) ≤ η

theorem Quiet.remove [Fintype ι] (hq : Quiet a P η) (ha : Effects a)
    (hx : ‖x‖ ≤ 1) (he : budget a S x ≤ η) :
    budget a S (x - P x) ≤ 4 * η := by
  have hp := (budget_mono ha (Finset.subset_univ S) (P x)).trans (hq x hx)
  exact (budget_sub ha _ _ _).trans (by linarith)

end TNLean.PEPS.TorusSwap
