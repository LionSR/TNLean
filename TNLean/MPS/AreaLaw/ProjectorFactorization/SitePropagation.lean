/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.WeightedPropagation

/-!
# Site estimates for propagation without on-site fields

Project results for the setting of Hastings, arXiv:0705.2024v4, lines 96–112.
A positive matrix on the sites records the weight of each interaction between
a pair of sites, with all singleton terms omitted. A site supersolution lifts
to a supersolution on arbitrary regions by summation.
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

/-- Supports containing `i` and at least one other site. -/
def multiAt (R : ℕ) (i : Fin L) : Finset (ChainSupport L R) :=
  univ.filter fun X ↦ i ∈ X.val ∧ 1 < X.val.card

/-- The incidence matrix of the non-singleton terms, weighted by their
norms. The diagonal counts each such incident term once. -/
def couplingMatrix (h : ChainInteraction L q R) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ ∑ X ∈ multiAt R i, if j ∈ X.val then ‖h.term X‖ else 0

/-- Each entry is nonnegative. -/
theorem couplingMatrix_nonneg (h : ChainInteraction L q R) (i j : Fin L) :
    0 ≤ h.couplingMatrix i j := by
  rw [couplingMatrix, Matrix.of_apply]
  exact sum_nonneg fun _ _ ↦ by split <;> positivity

/-- One row applied to a vector, grouped by interaction support. -/
theorem couplingMatrix_row (h : ChainInteraction L q R) (i : Fin L) (v : Fin L → ℝ) :
    ∑ j, h.couplingMatrix i j * v j =
      ∑ X ∈ multiAt R i, ‖h.term X‖ * ∑ j ∈ X.val, v j := by
  simp only [couplingMatrix, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, Finset.mul_sum]

/-- Site rows pay for every split term at least once. Extra interior terms
or extra sites in the intersection only enlarge the estimate. -/
theorem sum_split_le_site_rows (h : ChainInteraction L q R) (D : Finset (Fin L))
    {v : Fin L → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ X ∈ splitAt D, ‖h.term X‖ * (∑ j ∈ X.val, v j) ≤
      ∑ i ∈ D, ∑ j, h.couplingMatrix i j * v j := by
  let F (X : ChainSupport L R) := ‖h.term X‖ * ∑ j ∈ X.val, v j
  have hf (X) : 0 ≤ F X := mul_nonneg (norm_nonneg _) (sum_nonneg fun j _ ↦ hv j)
  have he (X) (hX : X ∈ splitAt D) : ∃ i ∈ D, X ∈ multiAt R i := by
    obtain ⟨⟨i, hi, hiD⟩, j, hj, hjD⟩ := mem_crossingTerms.mp hX
    exact ⟨i, hiD, mem_filter.mpr ⟨mem_univ _, hi, one_lt_card.mpr
      ⟨i, hi, j, hj, fun h ↦ hjD (h ▸ hiD)⟩⟩⟩
  calc
    _ ≤ ∑ X ∈ splitAt D, ∑ i ∈ D, if X ∈ multiAt R i then F X else 0 := by
      refine sum_le_sum fun X hX ↦ ?_
      obtain ⟨i, hi, hmem⟩ := he X hX
      rw [← sum_filter]
      exact single_le_sum (fun _ _ ↦ hf X) (mem_filter.mpr ⟨hi, hmem⟩)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← sum_filter, couplingMatrix_row]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (mem_filter.mp hx).2) (fun X _ _ ↦ hf X)

private theorem sum_one_le {v : Fin L → ℝ} (hv : ∀ i, 0 ≤ v i)
    {Y D : Finset (Fin L)} (hy : ∀ i ∈ Y, 1 ≤ v i) (hd : ¬Disjoint D Y) :
    1 ≤ ∑ i ∈ D, v i := by
  obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hd
  exact (hy i hi').trans (single_le_sum (fun j _ ↦ hv j) hi)

/-- A scalar weight at each site suffices. A zero weight can express exact
separation, and a row bound at the target sites is unnecessary. -/
theorem norm_commutator_le_of_site_weight (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (hd : Disjoint S Y)
    {v : Fin L → ℝ} (hv : ∀ i, 0 ≤ v i) (hy : ∀ i ∈ Y, 1 ≤ v i)
    (hb : 0 ≤ b) (hs : ∀ i ∉ Y, ∑ j, h.couplingMatrix i j * v j ≤ b * v i) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((∑ i ∈ S, v i) * (Real.exp (2 * b * |t|) - 1)) := by
  refine h.norm_commutator_le_of_split_weight hh hA hB hd (w := fun D ↦ ∑ i ∈ D, v i)
    (fun D ↦ sum_nonneg fun i _ ↦ hv i) (fun D ↦ sum_one_le hv hy) hb ?_ t
  intro D hD
  rw [Finset.mul_sum]
  exact (h.sum_split_le_site_rows D hv).trans
    (sum_le_sum fun i hi ↦ hs i (disjoint_left.mp hD hi))

/-- Integrating a time-dependent site supersolution gives a bound which
can keep every matrix element of the interaction graph. -/
theorem norm_commutator_le_of_site_evolution (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (t : ℝ)
    {v : ℝ → Fin L → ℝ} (hc : ∀ i, Continuous (fun s ↦ v s i))
    (hv : ∀ s, 0 ≤ s → ∀ i, 0 ≤ v s i)
    (hy : ∀ s, 0 ≤ s → ∀ i ∈ Y, 1 ≤ v s i)
    (hs : ∀ s, 0 ≤ s → ∀ i ∉ Y,
      (∫ r in (0 : ℝ)..s, 2 * (∑ j, h.couplingMatrix i j * v r j)) ≤ v s i) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (∑ i ∈ S, v |t| i) := by
  refine h.norm_commutator_le_of_split hh hA hB t (w := fun s D ↦ ∑ i ∈ D, v s i)
    (fun D ↦ continuous_finsetSum _ fun i _ ↦ hc i)
    (fun s hr D ↦ sum_one_le (hv s hr.1) (hy s hr.1)) ?_
  intro s hr D hd
  let F (X : ChainSupport L R) (r : ℝ) := 2 * ‖h.term X‖ * ∑ j ∈ X.val, v r j
  let G (i : Fin L) (r : ℝ) := 2 * (∑ j, h.couplingMatrix i j * v r j)
  have hF (X) : Continuous (F X) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hc i)
  have hG (i) : Continuous (G i) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hc j))
  calc
    _ = ∫ r in (0 : ℝ)..s, ∑ X ∈ splitAt D, F X r := by
      rw [intervalIntegral.integral_finsetSum (fun X _ ↦ (hF X).intervalIntegrable _ _)]
      simp only [F, intervalIntegral.integral_const_mul]
    _ ≤ ∫ r in (0 : ℝ)..s, ∑ i ∈ D, G i r := by
      refine intervalIntegral.integral_mono_on hr.1
        ((continuous_finsetSum _ fun X _ ↦ hF X).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun i _ ↦ hG i).intervalIntegrable _ _) ?_
      intro r hrt
      simpa only [F, G, Finset.mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (h.sum_split_le_site_rows D (hv r hrt.1)) zero_le_two
    _ ≤ _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hG i).intervalIntegrable _ _)]
      exact sum_le_sum fun i hi ↦ hs s hr.1 i (disjoint_left.mp hd hi)

end ManyBody.ChainInteraction
