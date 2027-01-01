/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Bandwidth
public import QICLean.ManyBody.Dynamics.Interaction

/-!
# Disjoint local measurements

A measurement here is a collection of Hermitian contractions with
pairwise disjoint supports. The scaling and centering are explicit.
Only the tensor implementation needs idempotence.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : K → Finset V} {P : Interaction X S} {s a : ℝ}

/-- A commuting layer obtained by disjoint support. -/
structure Measurement (P : Interaction X S) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  hermitian : ∀ i, (P.term i).IsHermitian
  norm : ∀ i, ‖P.term i‖ ≤ 1

theorem Measurement.commute (hP : Measurement P) (i j : K) : Commute (P.term i) (P.term j) := by
  by_cases e : i = j
  · subst j
    exact Commute.refl _
  exact commute_of_mem_supportedOperators_of_disjoint (P.mem i) (P.mem j) (hP.disjoint i j e)

variable [Fintype K]

/-- Rescale a sum and subtract a multiple of the identity. -/
noncomputable def centered (P : Interaction X S) (s a : ℝ) :
    Matrix (Config X) (Config X) ℂ := s • (∑ i, P.term i) - a • 1

theorem Measurement.centered_hermitian (hP : Measurement P) (s a : ℝ) :
    (centered P s a).IsHermitian :=
  ((Interaction.isHermitian_hamiltonian hP.hermitian).smul (isSelfAdjoint_iff.mpr rfl)).sub
    (isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl))

theorem Measurement.centered_norm (hP : Measurement P)
    (h : |s| * Fintype.card K + |a| ≤ 1) : ‖centered P s a‖ ≤ 1 := by
  have hsum : ‖∑ i, P.term i‖ ≤ (Fintype.card K : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hP.norm i)
  refine (norm_sub_le _ _).trans (le_trans ?_ h)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) (CStarRing.norm_le_one_of_mem_unitary (one_mem _)))

/-- Only these terms can fail to commute with an operation on `U`. -/
noncomputable def near (P : Interaction X S) (s : ℝ) (U : Finset V) :=
  s • ∑ i ∈ Finset.univ.filter (fun i ↦ ¬Disjoint (S i) U), P.term i

theorem Measurement.near_hermitian (hP : Measurement P) (s : ℝ) (U : Finset V) :
    (near P s U).IsHermitian :=
  (isSelfAdjoint_sum _ fun i _ ↦ (hP.hermitian i).isSelfAdjoint).isHermitian.smul
    (isSelfAdjoint_iff.mpr rfl)

theorem Measurement.near_commute (hP : Measurement P) (s a : ℝ) (U : Finset V) :
    Commute (near P s U) (centered P s a) := by
  unfold near centered
  refine Commute.sub_right (Commute.smul_right ?_ _) ((Commute.one_right _).smul_right _)
  apply Commute.smul_left
  exact Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦ hP.commute j i

theorem far_commute {U : Finset V} {Y : Matrix (Config X) (Config X) ℂ}
    (hY : Y ∈ supportedOperators X U) (P : Interaction X S) (s a : ℝ) :
    Commute (centered P s a - near P s U) Y := by
  unfold centered near
  rw [sub_right_comm, ← smul_sub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ ¬Disjoint (S i) U), add_sub_cancel_left]
  exact Commute.sub_left ((Commute.sum_left _ _ _ fun i hi ↦
    commute_of_mem_supportedOperators_of_disjoint (P.mem i) hY
      (not_not.mp (Finset.mem_filter.mp hi).2)).smul_left _) ((Commute.one_left _).smul_left _)

end TNLean.PEPS.Approximation.Empirical
