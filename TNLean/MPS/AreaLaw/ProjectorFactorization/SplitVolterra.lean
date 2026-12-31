/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.BoundaryRecursion
public import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.ManyBody.Dynamics.WeightedCommutator

/-!
# A Volterra recursion with only split terms

Project results for Hastings, arXiv:0705.2024v4, lines 96–112. To control a
commutator from a set `S` to a disjoint observable `B`, evolve `B` backwards
and compare with the evolution in `Sᶜ`. Thus a recursion step needs a term
meeting *both* sides. In particular all one-site fields drop out at every step.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.ChainInteraction

variable {L q R : ℕ} {b : ℝ} {h : ChainInteraction L q R}

local notation "Op" => Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
local notation "splitAt" => crossingTerms (fun X : ChainSupport L R ↦ X.val)
local notation "acts" => supportedOperators (fun _ : Fin L ↦ Fin q)

local notation "commNorm" => heisenbergCommutatorNorm acts

/-- Integral comparison at nonnegative time, with the terminal observable
supported on the retained side. -/
theorem norm_sub_inside_le_integral (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {D : Finset (Fin L)} {B : Op}
    (hB : B ∈ acts D) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenbergEvolution h.hamiltonian t B - heisenbergEvolution (h.inside D) t B‖ ≤
      ∑ X ∈ splitAt D, ‖h.term X‖ * ∫ s in (0 : ℝ)..t,
        commNorm h.hamiltonian B X.val (-s) := by
  let G := h.inside D + h.inside Dᶜ
  have hG : G.IsHermitian :=
    (h.isHermitian_inside hh D).add (h.isHermitian_inside hh Dᶜ)
  let f (X : ChainSupport L R) (s : ℝ) :=
    ‖h.term X‖ * commNorm h.hamiltonian B X.val (-s)
  have hf (X : ChainSupport L R) : Continuous (f X) :=
    continuous_const.mul ((continuous_heisenbergCommutatorNorm _ _ _).comp continuous_neg)
  have H := norm_sub_le_integral_of_hasDerivWithinAt_Icc (T := t)
    (fun s _ ↦ (hasDerivAt_relative_heisenberg G h.hamiltonian B s).hasDerivWithinAt)
    (continuous_finsetSum (splitAt D) (fun X _ ↦ hf X)) (fun s _ ↦ ?_) ⟨ht, le_rfl⟩
  · rw [norm_relative_heisenberg_sub_zero hG h.hamiltonian B t,
      intervalIntegral.integral_finsetSum (fun X _ ↦ (hf X).intervalIntegrable _ _)] at H
    rw [← h.heisenbergEvolution_inside_add_compl hB t]
    simpa only [f, intervalIntegral.integral_const_mul] using H
  · rw [norm_heisenbergEvolution hG, norm_smul, Complex.norm_I, one_mul]
    unfold G
    rw [h.sub_inside_add_compl, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun X _ ↦ ?_
    rw [norm_sub_rev, norm_commutator_heisenbergEvolution_neg
      (LocalInteraction.isHermitian_hamiltonian hh)]
    unfold f
    rw [mul_comm]
    exact norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ _ _ _ (h.mem X)

/-- The restricted commutator obeys the integral recursion on the
boundary of its initial support. -/
theorem commutatorNorm_le_integral_split (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y : Finset (Fin L)} {B : Op}
    (hB : B ∈ acts Y) {S : Finset (Fin L)} (hd : Disjoint S Y) {t : ℝ} (ht : 0 ≤ t) :
    commNorm h.hamiltonian B S (-t) ≤
      ∑ X ∈ splitAt S, 2 * ‖h.term X‖ * ∫ s in (0 : ℝ)..t,
        commNorm h.hamiltonian B X.val (-s) := by
  have hB' : B ∈ acts Sᶜ := supportedOperators_mono
    (fun _ hx ↦ mem_compl.mpr (disjoint_right.mp hd hx)) hB
  have hi := h.norm_sub_inside_le_integral hh hB' ht
  rw [crossingTerms_compl] at hi
  simp_rw [mul_assoc (2 : ℝ)]
  rw [← Finset.mul_sum]
  refine heisenbergCommutatorNorm_le_of_forall _ _ _ _
    (mul_nonneg zero_le_two ((norm_nonneg _).trans hi)) (fun A hA ↦ ?_)
  rw [norm_commutator_heisenbergEvolution_neg
      (LocalInteraction.isHermitian_hamiltonian hh), neg_neg]
  exact (h.norm_commutator_le_sub_inside hB' hA disjoint_compl_left t).trans
    ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring))

end ManyBody.ChainInteraction
