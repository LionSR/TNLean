/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Measurement
import QICLean.ManyBody.Dynamics.GraphGrowth

/-!
# Spectral shift between two layers

A local operation touches at most one block per site of its support.
Apply the near-part bound to each term of the second layer separately.
Summing these operations does not increase their common bandwidth.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : K → Finset V} {P : Interaction X S} {s a : ℝ}

variable [Fintype K]

theorem Measurement.near_norm (hP : Measurement P) (s : ℝ) (U : Finset V) :
    ‖near P s U‖ ≤ |s| * U.card := by
  have hb (v : V) : ∑ _i ∈ Finset.univ.filter (fun i ↦ v ∈ S i), (1 : ℝ) ≤ 1 := by
    have hc : (Finset.univ.filter (fun i ↦ v ∈ S i)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      by_contra e
      exact Finset.disjoint_left.mp (hP.disjoint i j e)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    simpa using hc
  unfold near
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ ↦ hP.norm i)).trans ?_)
  exact (sum_weight_meeting_le_card_mul_budget S _ (fun _ ↦ zero_le_one) _ hb U _
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)).trans_eq (mul_one _)

theorem Measurement.shift_local (hP : Measurement P) {U : Finset V}
    {Y : Matrix (Config X) (Config X) ℂ} (hY : Y ∈ supportedOperators X U) (s a : ℝ) :
    Shift (centered P s a) Y (2 * (|s| * U.card)) :=
  shift_of_local (hP.centered_hermitian s a) (hP.near_commute s a U)
    (far_commute hY P s a) (mul_le_mul_of_nonneg_left (hP.near_norm s U) (by norm_num))

/-- The second scaling and the number of terms of the second layer
do not enter this bound. -/
theorem Measurement.shift (hP : Measurement P)
    {J : Type*} [Fintype J] {T : J → Finset V} (Q : Interaction X T)
    {R : ℕ} (hR : ∀ j, (T j).card ≤ R) (s a t b : ℝ) :
    Shift (centered P s a) (centered Q t b) (2 * (|s| * R)) := by
  refine Shift.sub ((Shift.sum ?_).smul _) ((shift_of_commute
    (hP.centered_hermitian s a) (Commute.one_right _) (by positivity)).smul _)
  intro j _
  exact (hP.shift_local (Q.mem j) s a).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hR j)) (abs_nonneg _)) (by norm_num))

end TNLean.PEPS.Approximation.Empirical
