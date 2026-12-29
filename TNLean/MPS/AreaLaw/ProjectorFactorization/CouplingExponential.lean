/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SitePropagation
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.BlockExpectation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Propagation by an absorbing matrix exponential

Project estimate in the setting of Hastings, arXiv:0705.2024v4, lines 96–112.
The positive comparison lives on the `L` sites. Rows on the target can be set
to zero, so each path stops as soon as it reaches the target.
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

open NormedSpace

section Exponential

open scoped Matrix.Norms.Operator

private theorem exp_nonneg {M : Matrix (Fin L) (Fin L) ℝ}
    (hm : ∀ i j, 0 ≤ M i j) (i j : Fin L) : 0 ≤ exp M i j := by
  have hp (k : ℕ) (a b : Fin L) : 0 ≤ (M ^ k) a b := by
    induction k generalizing a b with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun x _ ↦ mul_nonneg (ih a x) (hm x b)
  have hs := exp_series_hasSum_exp' (𝕂 := ℝ) M
  refine (Pi.hasSum.mp (Pi.hasSum.mp hs i) j).nonneg fun n ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hp _ _ _)

private theorem hasDerivAt_exp_sum (M : Matrix (Fin L) (Fin L) ℝ)
    (Y : Finset (Fin L)) (i : Fin L) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∑ j ∈ Y, exp (r • M) i j)
      (∑ k, M i k * ∑ j ∈ Y, exp (s • M) k j) s := by
  have hd (j : Fin L) :
      HasDerivAt (fun r : ℝ ↦ exp (r • M) i j) ((M * exp (s • M)) i j) s :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' M s)
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simpa only [Matrix.mul_apply] using HasDerivAt.fun_sum (u := Y) (fun j _ ↦ hd j)

end Exponential

/-- Matrix comparison for arbitrary nonnegative row majorants. Only the
rows off `Y` need to dominate twice the coupling matrix. -/
theorem norm_commutator_le_matrix_exp (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) {M : Matrix (Fin L) (Fin L) ℝ}
    (hm : ∀ i j, 0 ≤ M i j) (hc : ∀ i ∉ Y, ∀ j, 2 * h.couplingMatrix i j ≤ M i j)
    (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (∑ i ∈ S, ∑ j ∈ Y, exp (|t| • M) i j) := by
  let v (s : ℝ) (i : Fin L) := ∑ j ∈ Y, exp (s • M) i j
  let f (s : ℝ) (i : Fin L) := ∑ k, M i k * v s k
  have hd (i : Fin L) (s : ℝ) : HasDerivAt (fun r ↦ v r i) (f s i) s :=
    hasDerivAt_exp_sum M Y i s
  have hv (i) : Continuous (fun s ↦ v s i) := continuous_iff_continuousAt.mpr
    fun s ↦ (hd i s).continuousAt
  have hn (s) (hs : 0 ≤ s) (i) : 0 ≤ v s i := by
    refine sum_nonneg fun j _ ↦ exp_nonneg (fun a b ↦ ?_) i j
    exact mul_nonneg hs (hm _ _)
  have hf (i) : Continuous (fun s ↦ f s i) :=
    continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (hv j))
  have hi (s : ℝ) (i) : (∫ r in (0 : ℝ)..s, f r i) = v s i - v 0 i :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd i r)
      ((hf i).intervalIntegrable _ _)
  refine h.norm_commutator_le_of_site_evolution hh hA hB t hv hn ?_ ?_
  · intro s hs i hy
    have he : v 0 i = 1 := by simp [v, Matrix.one_apply, hy]
    have hp : 0 ≤ ∫ r in (0 : ℝ)..s, f r i :=
      intervalIntegral.integral_nonneg hs fun r hr ↦
        sum_nonneg fun j _ ↦ mul_nonneg (hm _ _) (hn r hr.1 _)
    rwa [hi, he, sub_nonneg] at hp
  · intro s hs i hy
    have he : v 0 i = 0 := by simp [v, Matrix.one_apply, hy]
    have hi' := hi s i
    rw [he, sub_zero] at hi'
    refine le_trans ?_ hi'.le
    have hcont : Continuous (fun r ↦ 2 * (∑ j, h.couplingMatrix i j * v r j)) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hv j))
    refine intervalIntegral.integral_mono_on hs (hcont.intervalIntegrable _ _)
      ((hf i).intervalIntegrable _ _) fun r hr ↦ ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc i hy j) (hn r hr.1 _)

/-- Twice the coupling matrix with target rows set to zero. -/
def hittingMatrix (h : ChainInteraction L q R) (Y : Finset (Fin L)) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ if i ∈ Y then 0 else 2 * h.couplingMatrix i j

/-- A sum over weighted site walks, stopped on first entry into the target. -/
theorem norm_commutator_le_hitting_exp (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {Y S : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (∑ i ∈ S, ∑ j ∈ Y, exp (|t| • h.hittingMatrix Y) i j) := by
  refine h.norm_commutator_le_matrix_exp hh hA hB ?_ ?_ t
  · intro i j
    rw [hittingMatrix, Matrix.of_apply]
    split
    · exact le_rfl
    · exact mul_nonneg zero_le_two (h.couplingMatrix_nonneg _ _)
  · exact fun i hi j ↦ by simp [hittingMatrix, hi]

/-- Localization outside `D` is controlled by the same walk sum as a
single commutator with the full complement. -/
theorem norm_sub_regionExpectation_le_hitting_exp (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) (D : Finset (Fin L)) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation D (heisenbergEvolution h.hamiltonian t A)‖ ≤
      2 * ‖A‖ * (∑ i ∈ S, ∑ j ∈ Dᶜ, exp (|t| • h.hittingMatrix Dᶜ) i j) := by
  refine norm_sub_regionExpectation_le_of_complement D _ fun U hU hu ↦ ?_
  refine (h.norm_commutator_le_hitting_exp hh hA hU t).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (CStarRing.norm_le_one_of_mem_unitary hu)) ?_)
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ exp_nonneg (fun x y ↦ ?_) i j
  rw [Matrix.smul_apply, smul_eq_mul, hittingMatrix, Matrix.of_apply]
  refine mul_nonneg (abs_nonneg _) ?_
  split
  · exact le_rfl
  · exact mul_nonneg zero_le_two (h.couplingMatrix_nonneg _ _)

/-- A weight on the sites that is at least one outside a region controls
the error of projection onto that region. -/
theorem norm_sub_regionExpectation_le_of_site_weight (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {S D : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) (hd : S ⊆ D)
    {v : Fin L → ℝ} (hv : ∀ i, 0 ≤ v i) (hy : ∀ i ∉ D, 1 ≤ v i)
    (hb : 0 ≤ b) (hs : ∀ i ∈ D, ∑ j, h.couplingMatrix i j * v j ≤ b * v i) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation D (heisenbergEvolution h.hamiltonian t A)‖ ≤
      2 * ‖A‖ * ((∑ i ∈ S, v i) * (Real.exp (2 * b * |t|) - 1)) := by
  refine norm_sub_regionExpectation_le_of_complement D _ fun U hU hu ↦ ?_
  refine (h.norm_commutator_le_of_site_weight hh hA hU (disjoint_left.mpr
    (fun i hi hn ↦ mem_compl.mp hn (hd hi))) hv (fun i hi ↦ hy i (mem_compl.mp hi)) hb
    (fun i hi ↦ hs i (by simpa using hi)) t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (CStarRing.norm_le_one_of_mem_unitary hu))
    (mul_nonneg (sum_nonneg fun i _ ↦ hv i) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))

end ManyBody.ChainInteraction
