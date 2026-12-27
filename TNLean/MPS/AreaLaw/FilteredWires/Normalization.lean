/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Wire
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalization for an array of wires

The gate variables and the clean-cell defects are independent binary
variables. An incompatible combination (a defect in a cell already hit by
a gate, for instance) contributes a zero local operator. The contact graph
can have unbounded degree, provided the sum of absolute activities in every
closed neighbourhood is at most `1/16`.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W E : Type*} [DecidableEq V] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {w : W → Wire V E} {N : V → Finset V} {B : Finset V} {a : V → ℂ}

/-- Total activity in the closed neighbourhood of any event. -/
def Weak (N : V → Finset V) (a : V → ℂ) : Prop :=
  ∀ x, ∑ y ∈ insert x (N x), ‖a y‖ ≤ 1 / 16

omit [DecidableEq V] in
private theorem price_le_exp (a : V → ℂ) (S : Finset V) :
    ∏ j ∈ S, (1 + 4 * (2 * ‖a j‖)) ≤ exp (8 * ∑ j ∈ S, ‖a j‖) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by
    linarith only [Real.add_one_le_exp (8 * ‖a j‖)]

private theorem Weak.bounds (h : Weak N a) :
    (∀ x, 2 * ‖a x‖ ≤ 1 / 2) ∧
    ∀ x, ‖a x‖ * ∏ j ∈ N x, (1 + 4 * (2 * ‖a j‖)) ≤ 2 * ‖a x‖ := by
  constructor
  · intro x
    have hx : ‖a x‖ ≤ 1 / 16 := (single_le_sum (f := fun i ↦ ‖a i‖)
      (fun i _ ↦ norm_nonneg _) (mem_insert_self x (N x))).trans (h x)
    linarith only [hx]
  · intro x
    have hx : ∑ i ∈ N x, ‖a i‖ ≤ 1 / 16 :=
      (sum_le_sum_of_subset_of_nonneg (subset_insert x (N x))
        (fun i _ _ ↦ norm_nonneg _)).trans (h x)
    have he : exp (8 * ∑ i ∈ N x, ‖a i‖) ≤ 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith only [hx, log_two_gt_d9])
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((price_le_exp _ _).trans he) (norm_nonneg _)

/-- Weights with selected pins. Each event pays its coefficient exactly once,
even if it acts on many wires. -/
def weight (w : W → Wire V E) (a : V → ℂ) (i : ∀ j, (w j).Labels) (A : Finset V) : ℂ :=
  (∏ x ∈ A, a x) * ∏ j, (w j).weight (i j) A

/-- The same activity expansion with all label projections removed. -/
def ordinary (w : W → Wire V E) (a : V → ℂ) : Finset V → ℂ :=
  weight w a (fun j ↦ (w j).free)

/-- The hypotheses on an expanded array involve incidence sets and ordered local
transfers. They contain no estimates on a partition sum. -/
structure ArrayConditions (w : W → Wire V E) (N : V → Finset V) (B : Finset V)
    (i : ∀ j, (w j).Labels) : Prop where
  contacts : ∀ j, Cell.Local N B ((w j).cells (i j))
  words : ∀ j A, Wire.Admissible (i j) A

variable {i : ∀ j, (w j).Labels}

private theorem ArrayConditions.factors (h : ArrayConditions w N B i) (a : V → ℂ) (b : Bool) :
    FactorsAway N (ordinary w a) (weight w a (if b then i else fun j ↦ (w j).free))
      (if b then B else ∅) := by
  intro A T hAT hT
  have he (j : W) := Cell.factorsAway (w j).unit (h.contacts j) b A T hAT hT
  simp only [Wire.value_eq_weight, Bool.false_eq_true, ↓reduceIte] at he
  unfold ordinary weight
  rw [prod_union hAT]
  simp only [ite_apply, he, prod_mul_distrib]
  ring

private theorem ArrayConditions.norm_ordinary (h : ArrayConditions w N B i)
    (a : V → ℂ) (A : Finset V) : ‖ordinary w a A‖ ≤ ∏ x ∈ A, ‖a x‖ := by
  rw [ordinary, weight, norm_mul, norm_prod, norm_prod]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ norm_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ Wire.norm_free_le (h.words j A)))

private theorem ArrayConditions.norm_weight (h : ArrayConditions w N B i) (a : V → ℂ)
    (A : Finset V) : ‖weight w a i A‖ ≤ (∏ j, Wire.price (i j)) * ∏ x ∈ A, ‖a x‖ := by
  rw [weight, norm_mul, norm_prod, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ Wire.norm_weight_le (h.words j A))) (prod_nonneg fun _ _ ↦ norm_nonneg _)

variable [Fintype V]

/-- Nonvanishing of the actual unmarked normalization. -/
theorem ordinary_ne_zero (h : ArrayConditions w N B i) (ha : Weak N a) :
    partition (ordinary w a) univ ≠ 0 := by
  refine partition_ne_zero (h.factors a false) ?_ (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by positivity) ha.bounds.1 ha.bounds.2 (h.norm_ordinary a) univ
  unfold ordinary weight
  rw [prod_empty, one_mul]
  refine prod_eq_one fun j _ ↦ ?_
  simpa only [Wire.value_eq_weight, Bool.false_eq_true, ↓reduceIte] using
    Cell.value_empty (w j).unit ((w j).cells (i j))

/-- The normalized estimate with up to two prescribed labels per wire.
The exponential cost depends only on activity in the neighbourhood of
the prescribed cells, independently of the total volume. -/
theorem norm_pinned_le (h : ArrayConditions w N B i) (ha : Weak N a) :
    ‖partition (weight w a i) univ‖ ≤
      (∏ j, Wire.price (i j)) * exp (8 * ∑ x ∈ B, ‖a x‖) * ‖partition (ordinary w a) univ‖ := by
  have hh := norm_partition_le (h.factors a false) (h.factors a true)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity) ha.bounds.1 ha.bounds.2
    (h.norm_ordinary a) (prod_nonneg fun j _ ↦ Wire.price_nonneg (i j)) (h.norm_weight a) univ
  simp only [↓reduceIte, inter_univ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (price_le_exp a B)
    (prod_nonneg fun j _ ↦ Wire.price_nonneg (i j))) (norm_nonneg _))

end TNLean.MPS.AreaLaw.FilteredWires

end
