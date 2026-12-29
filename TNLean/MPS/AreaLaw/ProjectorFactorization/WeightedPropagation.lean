/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SplitVolterra
import QICLean.Analysis.Calculus.Volterra

/-!
# Comparing propagation to a positive evolution

Project version of the time cone in Hastings, arXiv:0705.2024v4, lines 96–112.
A time-dependent supersolution need only dominate the crossing-term recursion
on regions disjoint from the target. It can vanish on inaccessible regions.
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

private theorem split_comparison {F : ℝ → Finset (Fin L) → ℝ}
    (hF : ∀ S, Continuous (fun t ↦ F t S)) {T : ℝ} (hT : 0 ≤ T)
    (hrec : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ S,
      F t S ≤ 0 ∨ F t S ≤ ∑ X ∈ splitAt S, 2 * ‖h.term X‖ *
        ∫ s in (0 : ℝ)..t, F s X.val) (D : Finset (Fin L)) : F T D ≤ 0 := by
  let p (t : ℝ) (S : Finset (Fin L)) := max (F t S) 0
  let c (S : Finset (Fin L)) := ∑ X ∈ splitAt S, 2 * ‖h.term X‖
  have hc (S) : 0 ≤ c S := sum_nonneg (fun _ _ ↦ by positivity)
  let M (t : ℝ) := ∑ S, p t S
  have hM : Continuous M := continuous_finsetSum _ fun S _ ↦ (hF S).max continuous_const
  have hp (t S) : 0 ≤ p t S := le_max_right _ _
  have hle (t S) : F t S ≤ M t :=
    (le_max_left _ _).trans (single_le_sum (fun U _ ↦ hp t U) (mem_univ S))
  have hn (t) : 0 ≤ M t := sum_nonneg (fun S _ ↦ hp t S)
  refine (hle T D).trans ?_
  suffices H : M T ≤ 0 * Real.exp ((∑ S, c S) * T) by simpa using H
  refine le_mul_exp_of_le_const_add_integral M hM _ _ T le_rfl
    (sum_nonneg fun S _ ↦ hc S) (fun t _ ↦ hn t) ?_ T ⟨hT, le_rfl⟩
  intro t ht
  rw [zero_add, Finset.sum_mul]
  have hint := intervalIntegral.integral_nonneg_of_forall
    (μ := MeasureTheory.volume) ht.1 hn
  refine sum_le_sum fun S _ ↦ max_le ?_ (mul_nonneg (hc S) hint)
  rcases hrec t ht S with h | h
  · exact h.trans (mul_nonneg (hc S) hint)
  unfold c
  rw [Finset.sum_mul]
  exact h.trans (sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ht.1 ((hF X.val).intervalIntegrable _ _)
      (hM.intervalIntegrable _ _) (fun s _ ↦ hle s X.val)) (by positivity))

/-- A time-dependent supersolution to the split recursion bounds the
restricted commutator. On supports meeting the target it suffices to use
the elementary norm bound. -/
theorem commutatorNorm_le_of_split (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y : Finset (Fin L)} {B : Op}
    (hB : B ∈ acts Y) {t : ℝ} (ht : 0 ≤ t) {w : ℝ → Finset (Fin L) → ℝ}
    (hw : ∀ S, Continuous (fun s ↦ w s S))
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ S, ¬Disjoint S Y → 1 ≤ w s S)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ S, Disjoint S Y →
      ∑ X ∈ splitAt S, 2 * ‖h.term X‖ * (∫ r in (0 : ℝ)..s, w r X.val) ≤ w s S)
    (S : Finset (Fin L)) :
    commNorm h.hamiltonian B S (-t) ≤ 2 * ‖B‖ * w t S := by
  let C (s : ℝ) (D : Finset (Fin L)) := commNorm h.hamiltonian B D (-s)
  have hC (D) : Continuous (fun s ↦ C s D) :=
    (continuous_heisenbergCommutatorNorm _ _ _).comp continuous_neg
  rw [← sub_nonpos]
  refine split_comparison (h := h) (F := fun s D ↦ C s D - 2 * ‖B‖ * w s D)
    (fun D ↦ (hC D).sub (continuous_const.mul (hw D))) ht ?_ S
  intro s hr D
  by_cases hd : Disjoint D Y
  · right
    refine (sub_le_sub (h.commutatorNorm_le_integral_split hh hB hd hr.1)
      (mul_le_mul_of_nonneg_left (hs s hr D hd) (by positivity))).trans_eq ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun X _ ↦ ?_
    have hc : Continuous (fun s ↦ 2 * ‖B‖ * w s X.val) := continuous_const.mul (hw X.val)
    rw [intervalIntegral.integral_sub ((hC X.val).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    unfold C
    ring
  · exact Or.inl (sub_nonpos.mpr ((heisenbergCommutatorNorm_le_two_mul
      (LocalInteraction.isHermitian_hamiltonian hh) B D (-s)).trans
        (le_mul_of_one_le_right (by positivity) (hy s hr D hd))))

/-- Changing the time direction preserves every weight inequality. -/
theorem norm_commutator_le_of_split (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (t : ℝ) {w : ℝ → Finset (Fin L) → ℝ}
    (hw : ∀ D, Continuous (fun s ↦ w s D))
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) |t|, ∀ D, ¬Disjoint D Y → 1 ≤ w s D)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) |t|, ∀ D, Disjoint D Y →
      ∑ X ∈ splitAt D, 2 * ‖h.term X‖ * (∫ r in (0 : ℝ)..s, w r X.val) ≤ w s D) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * w |t| S := by
  have hnorm : commNorm h.hamiltonian B S t ≤ 2 * ‖B‖ * w |t| S := by
    rcases le_total t 0 with ht | ht
    · simpa only [abs_of_nonpos ht, neg_neg] using
        h.commutatorNorm_le_of_split hh hB (abs_nonneg t) hw hy hs S
    · have hm (X : ChainSupport L R) : ((-h).term X).IsHermitian := (hh X).neg
      have h' := (-h).commutatorNorm_le_of_split hm hB (abs_nonneg t) hw hy (by
        simpa only [LocalInteraction.neg_term, norm_neg] using hs) S
      simpa only [LocalInteraction.hamiltonian_neg, heisenbergCommutatorNorm_neg_time,
        neg_neg, abs_of_nonneg ht] using h'
  exact (norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ _ _ _ hA).trans
    ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (by ring))

private theorem exp_integral_mul (v t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (v * s)) * v = Real.exp (v * t) - 1 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hv, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp

/-- A nonnegative weight satisfying the boundary inequality controls
propagation. Strict positivity and irreducibility are unnecessary. -/
theorem norm_commutator_le_of_split_weight (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (hd : Disjoint S Y)
    {w : Finset (Fin L) → ℝ} (hw : ∀ D, 0 ≤ w D)
    (hy : ∀ D, ¬Disjoint D Y → 1 ≤ w D)
    (hb : 0 ≤ b) (hs : ∀ D, Disjoint D Y →
      ∑ X ∈ splitAt D, ‖h.term X‖ * w X.val ≤ b * w D) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (w S * (Real.exp (2 * b * |t|) - 1)) := by
  let u (s : ℝ) (D : Finset (Fin L)) :=
    w D * (Real.exp (2 * b * s) - if Disjoint D Y then 1 else 0)
  have hu (D) : Continuous (fun s ↦ u s D) := by unfold u; fun_prop
  refine (h.norm_commutator_le_of_split hh hA hB t (w := u) hu ?_ ?_).trans_eq (by simp [u, hd])
  · intro s hr D hn
    simpa only [u, hn, ite_false, sub_zero] using
      one_le_mul_of_one_le_of_one_le (hy D hn)
        (Real.one_le_exp (mul_nonneg (by positivity) hr.1))
  · intro s hr D hd'
    let I := ∫ r in (0 : ℝ)..s, Real.exp (2 * b * r)
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hr.1
      (fun _ ↦ (Real.exp_pos _).le)
    have hi (X : ChainSupport L R) :
        (∫ r in (0 : ℝ)..s, u r X.val) ≤ w X.val * I := by
      unfold I
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.1 ((hu _).intervalIntegrable _ _)
        ((show Continuous (fun r ↦ w X.val * Real.exp (2 * b * r)) by
          fun_prop).intervalIntegrable _ _) (fun r _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num)) (hw _)
    calc
      _ ≤ ∑ X ∈ splitAt D, 2 * ‖h.term X‖ * (w X.val * I) :=
        sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hi X) (by positivity)
      _ = 2 * (∑ X ∈ splitAt D, ‖h.term X‖ * w X.val) * I := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (b * w D) * I := by gcongr; exact hs D hd'
      _ = u s D := by
        simp only [u, hd', ite_true, ← exp_integral_mul]
        unfold I
        ring

end ManyBody.ChainInteraction
