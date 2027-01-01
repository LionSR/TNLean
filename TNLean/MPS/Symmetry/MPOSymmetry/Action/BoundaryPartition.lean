/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryLevelCount
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Thermal estimates from a barrier in a transfer strip

A boundary matrix, normalized by the Perron overlaps, has row averages
one. If the ratio to a reference boundary changes by a bounded factor
on changing the far end, then *all* its entries lie between constants.
This remains useful when the overlaps themselves are very small.

A barrier in half a time cylinder bounds the trace from above using
such entries. At two different times the same comparison controls the
low-energy content of states prepared by the boundary. Changing bits
on the boundary then gives a lower bound in a prescribed endpoint sector.

The crossing estimates needed to construct the comparison for the
Temperley–Lieb–Jones model are separate probability arguments.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace MPOTensor.BoundaryLevelCount

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Normalize the strip by its largest eigenvalue and the two ground
overlaps. The same ground vector occurs as a nonnegative combination
of the boundary states. A coupling comparing each row to the reference
row gives the ratio condition. -/
structure StripComparison (K : I → I → ℝ) (b : ℝ) where
  /-- The free boundary. -/
  base : I
  /-- Ground coefficients times their boundary overlaps. -/
  weight : I → ℝ
  /-- Each entry is positive. -/
  pos : ∀ i j, 0 < K i j
  /-- The transfer is symmetric. -/
  symm : ∀ i j, K i j = K j i
  /-- Positivity of the expansion. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- The ground vector has unit norm. -/
  total : ∑ i, weight i = 1
  /-- Normalization by the ground eigenvalue. -/
  average : ∀ i, ∑ j, weight j * K i j = 1
  /-- Lower probability of the barrier after changing a boundary. -/
  barrier : 0 < b
  /-- Relative comparison after changing the far end. -/
  ratio : ∀ i j k, b * K i j * K base k ≤ K i k * K base j

namespace StripComparison

variable {K : I → I → ℝ} {b : ℝ}

private theorem bounds (D : StripComparison K b) (i j : I) :
    b * K i j ≤ K D.base j ∧ b * K D.base j ≤ K i j := by
  constructor
  · calc
      _ = ∑ k, D.weight k * (b * K i j * K D.base k) := by
        simp_rw [mul_left_comm (D.weight _) (b * K i j), ← mul_sum, D.average, mul_one]
      _ ≤ ∑ k, D.weight k * (K i k * K D.base j) := by
        exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (D.ratio i j k) (D.nonneg k)
      _ = _ := by simp_rw [← mul_assoc, ← sum_mul, D.average, one_mul]
  · calc
      _ = ∑ k, D.weight k * (b * K i k * K D.base j) := by
        simp_rw [mul_assoc b, mul_left_comm (D.weight _) b, ← mul_sum,
          ← mul_assoc (D.weight _), ← sum_mul, D.average, one_mul]
      _ ≤ ∑ k, D.weight k * (K i j * K D.base k) := by
        exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (D.ratio i k j) (D.nonneg k)
      _ = _ := by simp_rw [mul_left_comm (D.weight _) (K i j), ← mul_sum, D.average, mul_one]

/-- Relative comparison against one reference row gives absolute
two-sided bounds on every normalized matrix element. -/
theorem entry (D : StripComparison K b) (i j : I) :
    b ^ 2 ≤ K i j ∧ b ^ 2 * K i j ≤ 1 := by
  have avg : ∑ k, D.weight k * K k j = 1 := by
    simpa only [fun k ↦ D.symm j k] using D.average j
  have le : b * K D.base j ≤ 1 := by
    calc
      _ = ∑ k, D.weight k * (b * K D.base j) := by rw [← sum_mul, D.total, one_mul]
      _ ≤ _ := (sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (D.bounds k j).2 (D.nonneg k)).trans_eq avg
  have ge : b ≤ K D.base j := by
    calc
      _ = ∑ k, D.weight k * (b * K k j) := by
        simp_rw [mul_left_comm (D.weight _) b, ← mul_sum, avg, mul_one]
      _ ≤ ∑ k, D.weight k * K D.base j := sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (D.bounds k j).1 (D.nonneg k)
      _ = _ := by rw [← sum_mul, D.total, one_mul]
  rw [sq, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left ge D.barrier.le).trans (D.bounds i j).2,
    (mul_le_mul_of_nonneg_left (D.bounds i j).1 D.barrier.le).trans le⟩

/-- A barrier makes the first half a sum of positive rank-one diagrams.
The weights `W` are their ground expectations. The remaining half enters
only via its normalized boundary matrix `K`. -/
theorem cylinder (D : StripComparison K b) (W : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (total : ∑ i, ∑ j, W i j ≤ 1)
    (Z : ℝ) (cut : b * Z ≤ ∑ i, ∑ j, W i j * K i j) :
    b ^ 3 * Z ≤ 1 := by
  rw [pow_succ, mul_assoc]
  refine (mul_le_mul_of_nonneg_left cut (sq_nonneg b)).trans ?_
  simp_rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_) total
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (D.entry i j).2 (hw i j)).trans_eq (mul_one _)

/-- Counting with multiplicities in a weighted thermal trace. -/
theorem count_upper (E d : J → ℝ) (hd : ∀ j, 1 ≤ d j) {t h b : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b)
    (trace_bound : b ^ 3 * (∑ j, d j * Real.exp (-t * E j)) ≤ 1) :
    b ^ 3 * (univ.filter (fun j ↦ E j ≤ h)).card ≤ Real.exp (t * h) := by
  let s := univ.filter (fun j ↦ E j ≤ h)
  have bound : (s.card : ℝ) * Real.exp (-(t * h)) ≤ ∑ j, d j * Real.exp (-t * E j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun j hj ↦ ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ s) (fun j _ _ ↦ mul_nonneg (zero_le_one.trans (hd j)) (Real.exp_pos _).le))
    calc
      _ ≤ Real.exp (-t * E j) := by
        rw [Real.exp_le_exp, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 ht)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (hd j)
  have a := (mul_le_mul_of_nonneg_left bound (pow_nonneg hb 3)).trans trace_bound
  rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at a
  exact a

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- A family of normalized states obtained at the midpoints of strips.
The two inequalities on the states only compare marked and unmarked
matrix elements. For example opening pairs of arcs keeps a fraction
between `p` and one of the diagrams, up to a common normalization.
The reference strip is needed for two different durations, with the
same Perron overlaps. The parameter `t` is the difference of durations. -/
theorem count_lower {L : I → I → ℝ}
    (D : StripComparison K b) (Q : StripComparison L b)
    (contact : (B → Bool) → I) {δ : ℝ} {w : B → B → ℝ}
    (detector : DetectsContacts (fun u v ↦ Real.log (K (contact u) (contact v))) δ w)
    (V : Matrix (B → Bool) J ℂ) (E : J → ℝ)
    {p t h : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (large : 2 ≤ p * b ^ 4 * Real.exp (t * h))
    (unit : ∀ u, ∑ j, ‖V u j‖ ^ 2 = 1)
    (mass : ∀ u, p * K (contact u) (contact u) *
        (∑ j, Real.exp (t * E j) * ‖V u j‖ ^ 2) ≤ L (contact u) (contact u))
    (cap : ∀ u v, p ^ 2 * K (contact u) (contact u) * K (contact v) (contact v) *
        ‖(V * Vᴴ) u v‖ ^ 2 ≤ K (contact u) (contact v) * K (contact v) (contact u)) :
    (2 : ℝ) ^ Fintype.card B * p ^ 2 ≤ 4 * (univ.filter (fun j ↦ E j ≤ h)).card *
      (1 + Real.exp (-δ)) ^ Fintype.card B := by
  have moment (u : B → Bool) :
      2 * (∑ j, Real.exp (t * E j) * ‖V u j‖ ^ 2) ≤ Real.exp (t * h) := by
    let m := ∑ j, Real.exp (t * E j) * ‖V u j‖ ^ 2
    have mn : 0 ≤ m := sum_nonneg fun j _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have half := (mul_le_mul_of_nonneg_left (mass u) (sq_nonneg b)).trans
      (Q.entry (contact u) (contact u)).2
    have hm : p * b ^ 4 * m ≤ 1 := calc
      _ = b ^ 2 * (p * b ^ 2 * m) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.entry (contact u) (contact u)).1 hp.le) mn)
        (sq_nonneg b)).trans half
    calc
      _ ≤ p * b ^ 4 * Real.exp (t * h) * m := mul_le_mul_of_nonneg_right large mn
      _ = Real.exp (t * h) * (p * b ^ 4 * m) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq (mul_one _)
  have gram (u v : B → Bool) : ‖(V * Vᴴ) u v‖ ^ 2 ≤ (p ^ 2)⁻¹ *
      Real.exp (Real.log (K (contact u) (contact v)) + Real.log (K (contact v) (contact u)) -
        Real.log (K (contact u) (contact u)) - Real.log (K (contact v) (contact v))) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add]
    simp_rw [Real.exp_log (D.pos _ _)]
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity),
      le_div_iff₀ (D.pos _ _), le_div_iff₀ (D.pos _ _)]
    convert cap u v using 1
    ring
  have low := detector.count_levels V E ht (by positivity) unit moment gram
  rw [mul_right_comm _ ((p ^ 2)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at low
  exact low

end StripComparison

end MPOTensor.BoundaryLevelCount
