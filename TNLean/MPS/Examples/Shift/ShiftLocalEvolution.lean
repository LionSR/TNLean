/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.ManyBody.Dynamics.Interaction
public import TNLean.MPS.Examples.Shift.Shift
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Dynamics.DisjointRelativeEvolution
import QICLean.ManyBody.Dynamics.GraphGrowth
import QICLean.ManyBody.Sites.Lattice.Ring
import TNLean.MPS.AreaLaw.LocalSolution.DegeneratePhysicalHierarchyTTN
import TNLean.MPS.Examples.Shift.ShiftFactorizationBound
import QICLean.ManyBody.Dynamics.CutPropagatorDecay
import QICLean.ManyBody.Dynamics.GraphLocalization

/-!
# The shift is not approximated by the evolution of a local Hamiltonian

The review Cirac, Pérez-García, Schuch and Verstraete, arXiv:2011.12127, Section II
(`TN-Review-main.tex`, line 401) and Appendix (line 2609), states that the shift cannot be
obtained, or even approximated, by the evolution of a local Hamiltonian in finite time. Here
this is proved on the ring with a bound that does not depend on the system size: for a fixed
interaction range, a fixed bound on the strength of the terms meeting a site and a fixed time,
the operator-norm distance of the shift from the evolution, multiplied by any phase, is at least
any given `δ < 1/4` on all sufficiently long rings.

The ring is cut at two distant bonds. By the Lieb–Robinson bound the evolution is close to
`P W₁ W₂`, where `P` is the evolution without the terms that cross the cuts and `W₁`, `W₂` are
unitaries near the first and the second cut. The operator `P` transports nothing across the
cuts, and `MPOTensor.quarter_le_norm_sub_mul_mul` applies.

## Main results

* `MPOTensor.exists_forall_le_norm_rightShift_sub_evolution`,
  `MPOTensor.exists_forall_le_norm_leftShift_sub_evolution` — the uniform lower bounds.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Nat
open ManyBody Matrix

namespace MPOTensor

section Ring

open Fin.CommRing

variable {N : ℕ} [NeZero N]

/-- The representative of a site moved by at most `N` steps. -/
private theorem val_of_eq_add {x y : Fin N} {m : ℤ} (h : x = y + (m : Fin N))
    (hm : |m| ≤ N) : (x.val : ℤ) = y.val + m ∨ (x.val : ℤ) = y.val + m + N ∨
      (x.val : ℤ) = y.val + m - N := by
  have h1 : ((x.val : ℤ) : Fin N) = ((y.val + m : ℤ) : Fin N) := by
    push_cast
    simpa using h
  obtain ⟨k, hk⟩ := ((CharP.intCast_eq_intCast (Fin N) N).mp h1).dvd
  have hx := x.isLt
  have hy := y.isLt
  have hm' := abs_le.mp hm
  have hk1 : k < 2 := by nlinarith
  have hk2 : -2 < k := by nlinarith
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  all_goals omega

private theorem eq_add_of_val {x y : Fin N} {m : ℤ} (h : (x.val : ℤ) = y.val + m) :
    x = y + (m : Fin N) := by
  have := congrArg (fun a : ℤ ↦ (a : Fin N)) h
  simpa using this

private theorem card_ringNeighborhood_le (a : Fin N) (r : ℕ) :
    (graphNeighborhood (SimpleGraph.cycleGraph N) {a} r).card ≤ 2 * r + 1 := by
  have hsub : graphNeighborhood (SimpleGraph.cycleGraph N) {a} r ⊆
      (Finset.Icc (-(r : ℤ)) r).image fun m : ℤ ↦ a + (m : Fin N) := by
    intro x hx
    obtain ⟨y, hy, m, hm, rfl⟩ := mem_graphNeighborhood_cycleGraph.mp hx
    rw [Finset.mem_singleton.mp hy]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (abs_le.mp hm))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- The half ring `{0, …, ⌊N/2⌋ - 1}`. -/
private def halfRing (N : ℕ) : Finset (Fin N) := Finset.univ.filter fun i ↦ i.val < N / 2

omit [NeZero N] in
private theorem mem_halfRing {i : Fin N} : i ∈ halfRing N ↔ i.val < N / 2 := by
  simp [halfRing]

/-- The first site after the half ring. -/
private def midSite (N : ℕ) [NeZero N] : Fin N :=
  ⟨N / 2, Nat.div_lt_self (Nat.pos_of_neZero N) one_lt_two⟩

/-- A set of diameter `R` that meets the half ring and its complement is near one of the two
cuts. -/
private theorem crossing_subset {R : ℕ} (hN : 2 * R + 2 ≤ N) {Y : Finset (Fin N)}
    (hY : ∀ x ∈ Y, ∀ z ∈ Y, (SimpleGraph.cycleGraph N).edist x z ≤ R)
    (h1 : ∃ x ∈ Y, x ∈ halfRing N) (h2 : ∃ y ∈ Y, y ∉ halfRing N) :
    Y ⊆ graphNeighborhood (SimpleGraph.cycleGraph N) {0} (2 * R) ∨
      Y ⊆ graphNeighborhood (SimpleGraph.cycleGraph N) {midSite N} (2 * R) := by
  obtain ⟨x, hxY, hx⟩ := h1
  obtain ⟨y, hyY, hy⟩ := h2
  rw [mem_halfRing] at hx hy
  have hstep {w : Fin N} (hw : w ∈ Y) : ∃ m : ℤ, |m| ≤ R ∧ w = x + (m : Fin N) := by
    obtain ⟨x', hx', h⟩ := mem_graphNeighborhood_cycleGraph.mp
      (mem_graphNeighborhood.mpr ⟨x, Finset.mem_singleton_self x, hY x hxY w hw⟩)
    rwa [Finset.mem_singleton.mp hx'] at h
  obtain ⟨d, hd, hyd⟩ := hstep hyY
  have hd' := abs_le.mp hd
  have hval := val_of_eq_add hyd (hd.trans (by omega))
  have hylt := y.isLt
  have hor : x.val ≤ R ∨ N / 2 ≤ x.val + R := by omega
  refine hor.imp (fun h w hw ↦ ?_) fun h w hw ↦ ?_
  all_goals
    obtain ⟨e, he, hwe⟩ := hstep hw
    have he' := abs_le.mp he
    rw [mem_graphNeighborhood_cycleGraph]
  · refine ⟨0, Finset.mem_singleton_self _, x.val + e, abs_le.mpr (by omega), ?_⟩
    rw [hwe]; push_cast; simp
  · refine ⟨midSite N, Finset.mem_singleton_self _, x.val - (N / 2 : ℕ) + e,
      abs_le.mpr (by omega), ?_⟩
    have h0 : x = midSite N + ((x.val - (N / 2 : ℕ) : ℤ) : Fin N) :=
      eq_add_of_val (by simp only [midSite]; ring)
    rw [hwe, Int.cast_add, ← add_assoc, ← h0]

/-- The neighbourhoods of the two cuts are disjoint on a long ring. -/
private theorem disjoint_cut_neighborhoods {L : ℕ} (hN : 4 * L + 4 ≤ N) :
    Disjoint (graphNeighborhood (SimpleGraph.cycleGraph N) {0} L)
      (graphNeighborhood (SimpleGraph.cycleGraph N) {midSite N} L) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  obtain ⟨x, hx, a, ha, hia⟩ := mem_graphNeighborhood_cycleGraph.mp h1
  obtain ⟨y, hy, b, hb, hib⟩ := mem_graphNeighborhood_cycleGraph.mp h2
  rw [Finset.mem_singleton.mp hx] at hia
  rw [Finset.mem_singleton.mp hy] at hib
  have h3 := val_of_eq_add hia (ha.trans (by omega))
  have h4 := val_of_eq_add hib (hb.trans (by omega))
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  simp only [midSite, Fin.val_zero] at h3 h4
  have := i.isLt
  omega

/-- On a long ring, the sites of the half ring near the first cut, together with the site
before the cut, form a region near the cut with one more site that the translation by one site
sends into the half ring. -/
private theorem exists_transported_region {L : ℕ} (hL : 1 ≤ L) (hN : 4 * L + 4 ≤ N) :
    ∃ D ⊆ graphNeighborhood (SimpleGraph.cycleGraph N) {0} L,
      (halfRing N ∩ graphNeighborhood (SimpleGraph.cycleGraph N) {0} L).card < D.card ∧
      D.image (finRotate N) ⊆ halfRing N := by
  set K := graphNeighborhood (SimpleGraph.cycleGraph N) {0} L
  let u : Fin N := ⟨N - 1, by omega⟩
  have hu : u = 0 + ((-1 : ℤ) : Fin N) := by
    have h : (0 : Fin N) = u + ((1 : ℤ) : Fin N) := by
      rw [← sub_eq_iff_eq_add]
      have h2 : ((N : ℤ) : Fin N) = 0 := by simp
      have h1 : ((u.val : ℤ) : Fin N) = u := by simp
      have h3 : ((u.val : ℤ) : Fin N) = ((N : ℤ) : Fin N) - ((1 : ℤ) : Fin N) := by
        rw [← Int.cast_sub]; congr 1; simp only [u]; omega
      rw [← h1, h3, h2]
    rw [h]; push_cast; ring
  have huK : u ∈ K := mem_graphNeighborhood_cycleGraph.mpr
    ⟨0, Finset.mem_singleton_self _, -1, by simpa using hL, hu⟩
  have huA : u ∉ halfRing N := by rw [mem_halfRing]; simp only [u]; omega
  refine ⟨insert u (halfRing N ∩ K), Finset.insert_subset huK Finset.inter_subset_right, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fun h ↦ huA (Finset.mem_inter.mp h).1]
    exact Nat.lt_succ_self _
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [mem_halfRing, finRotate_apply]
    have h1 : i + 1 = i + ((1 : ℤ) : Fin N) := by simp
    have hval := val_of_eq_add h1 (by rw [abs_one]; omega)
    have hlt := (i + 1).isLt
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have huv : u.val = N - 1 := rfl
      omega
    · obtain ⟨hiA, hiK⟩ := Finset.mem_inter.mp hi
      rw [mem_halfRing] at hiA
      obtain ⟨x, hx, a, ha, hia⟩ := mem_graphNeighborhood_cycleGraph.mp hiK
      rw [Finset.mem_singleton.mp hx] at hia
      have h3 := val_of_eq_add hia (ha.trans (by omega))
      have ha' := abs_le.mp ha
      simp only [Fin.val_zero] at h3
      omega

end Ring

section Evolution

/-- The bound on the localization error of the terms crossing one cut. -/
private noncomputable def cutError (R : ℕ) (b T : ℝ) (l : ℕ) : ℝ :=
  (2 + 4 * |b| * Real.exp (2 * R)) * (4 * R + 1) ^ 2 * ((4 * R + 1) * |b|) * 2 *
    (2 ^ 0 * 0 ! * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) *
    Real.exp ((2 * (2 * R + 1 : ℕ) * |b| * Real.exp (2 * R) + 1) * T - l / 2)

private theorem one_sub_exp_pos : 0 < 1 - Real.exp (-(1 / 2)) := by
  have : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private theorem cutError_mono (R : ℕ) (b : ℝ) (l : ℕ) {s T : ℝ} (h : s ≤ T) :
    cutError R b s l ≤ cutError R b T l := by
  have := one_sub_exp_pos
  unfold cutError
  gcongr

private theorem tendsto_cutError (R : ℕ) (b T : ℝ) :
    Filter.Tendsto (cutError R b T) Filter.atTop (nhds 0) := by
  unfold cutError
  rw [show nhds (0 : ℝ) = nhds (_ * 0) from congrArg nhds (mul_zero _).symm]
  refine Filter.Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  refine Filter.tendsto_atBot_add_const_left _ _ (Filter.tendsto_neg_atTop_atBot.comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_div_const two_pos

variable {N q : ℕ} [NeZero N] {κ : Type*} [Fintype κ] {Y : κ → Finset (Fin N)}

omit [NeZero N] [Fintype κ] in
/-- A partial sum of the interaction over supports inside a set is supported on that set. -/
private theorem sum_term_mem (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y) {s : Finset κ}
    {Z : Finset (Fin N)} (hs : ∀ k ∈ s, Y k ⊆ Z) :
    ∑ k ∈ s, Φ.term k ∈ supportedOperators (fun _ : Fin N ↦ Fin q) Z :=
  sum_mem fun k hk ↦ supportedOperators_mono (hs k hk) (Φ.mem k)

omit [NeZero N] [Fintype κ] in
private theorem isHermitian_sum_term (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y)
    (hHerm : ∀ k, (Φ.term k).IsHermitian) (s : Finset κ) :
    (∑ k ∈ s, Φ.term k).IsHermitian :=
  (isSelfAdjoint_sum s fun k _ ↦ (hHerm k).isSelfAdjoint).isHermitian

/-- Localization of the terms near one cut under the evolution. -/
private theorem norm_heisenberg_sub_regionExpectation_cut_le {R : ℕ}
    (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y)
    (hDiam : ∀ k, ∀ x ∈ Y k, ∀ z ∈ Y k, (SimpleGraph.cycleGraph N).edist x z ≤ R)
    (hHerm : ∀ k, (Φ.term k).IsHermitian) {b : ℝ}
    (hBudget : ∀ x, ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ Y k), ‖Φ.term k‖ ≤ b)
    (a : Fin N) {s : Finset κ}
    (hs : ∀ k ∈ s, Y k ⊆ graphNeighborhood (SimpleGraph.cycleGraph N) {a} (2 * R))
    (hne : ∀ k ∈ s, (Y k).Nonempty) (l : ℕ) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t (∑ k ∈ s, Φ.term k) -
      regionExpectation (graphNeighborhood (SimpleGraph.cycleGraph N)
        (graphNeighborhood (SimpleGraph.cycleGraph N) {a} (2 * R)) l)
        (heisenbergEvolution Φ.hamiltonian t (∑ k ∈ s, Φ.term k))‖ ≤ cutError R b |t| l := by
  classical
  set Z := graphNeighborhood (SimpleGraph.cycleGraph N) {a} (2 * R)
  have hZ : (Z.card : ℝ) ≤ 4 * R + 1 := by
    have h : Z.card ≤ 4 * R + 1 := (card_ringNeighborhood_le a (2 * R)).trans_eq (by ring)
    exact_mod_cast h
  have hb : 0 ≤ b := (Finset.sum_nonneg fun k _ ↦ norm_nonneg _).trans (hBudget a)
  have hB : ‖∑ k ∈ s, Φ.term k‖ ≤ (4 * R + 1) * |b| := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_weight_meeting_le_card_mul_budget Y (fun k ↦ ‖Φ.term k‖)
      (fun k ↦ norm_nonneg _) b hBudget Z s fun k hk hdis ↦ ?_).trans ?_
    · exact (hne k hk).ne_empty (Finset.disjoint_self_iff_empty _ |>.mp
        (Finset.disjoint_of_subset_right (hs k hk) hdis))
    · rw [abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_right hZ hb
  have hCard (k : κ) : (Y k).card ≤ 2 * R + 1 := by
    rcases (Y k).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · refine (Finset.card_le_card fun z hz ↦ ?_).trans (card_ringNeighborhood_le x R)
      exact mem_graphNeighborhood.mpr ⟨x, Finset.mem_singleton_self x, hDiam k x hx z hz⟩
  have h := norm_heisenberg_sub_regionExpectation_graphNeighborhood_le
    (SimpleGraph.cycleGraph N) Φ hHerm R hDiam (2 * R + 1) hCard b hBudget 2 0
    (fun x d ↦ by
      rw [pow_zero, mul_one]
      exact_mod_cast TNLean.MPS.AreaLaw.LocalSolution.card_sphere_cycleGraph_le_two N x d)
    Z (sum_term_mem Φ hs) l t
  refine h.trans ?_
  have := one_sub_exp_pos
  unfold cutError
  gcongr

/-- **Cutting the evolution on the ring at two bonds.** The evolution of a local Hamiltonian is
approximated by `P W₁ W₂`, where `P` preserves the operators supported on the half ring and
`W₁`, `W₂` are unitaries near the two cuts. -/
private theorem exists_cut_factorization {R : ℕ}
    (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y)
    (hDiam : ∀ k, ∀ x ∈ Y k, ∀ z ∈ Y k, (SimpleGraph.cycleGraph N).edist x z ≤ R)
    (hHerm : ∀ k, (Φ.term k).IsHermitian) {b : ℝ}
    (hBudget : ∀ x, ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ Y k), ‖Φ.term k‖ ≤ b)
    (l : ℕ) (hN : 4 * (2 * R + l) + 4 ≤ N) (t : ℝ) :
    ∃ P ∈ Matrix.unitaryGroup (Fin N → Fin q) ℂ, ∃ W₁ ∈ Matrix.unitaryGroup (Fin N → Fin q) ℂ,
      ∃ W₂ ∈ Matrix.unitaryGroup (Fin N → Fin q) ℂ,
      (∀ z ∈ supportedOperators (fun _ : Fin N ↦ Fin q) (halfRing N),
        Pᴴ * z * P ∈ supportedOperators (fun _ : Fin N ↦ Fin q) (halfRing N)) ∧
      W₁ ∈ supportedOperators (fun _ : Fin N ↦ Fin q)
        (graphNeighborhood (SimpleGraph.cycleGraph N) {0} (2 * R + l)) ∧
      W₂ ∈ supportedOperators (fun _ : Fin N ↦ Fin q)
        (graphNeighborhood (SimpleGraph.cycleGraph N) {midSite N} (2 * R + l)) ∧
      ‖hermitianUnitaryPath Φ.hamiltonian t - P * W₁ * W₂‖ ≤ 2 * cutError R b |t| l * |t| := by
  classical
  set G := SimpleGraph.cycleGraph N
  set A := halfRing N
  let c : Fin 2 → Fin N := ![0, midSite N]
  let K : Fin 2 → Finset (Fin N) := fun j ↦
    graphNeighborhood G (graphNeighborhood G {c j} (2 * R)) l
  have hKsub (j : Fin 2) : K j ⊆ graphNeighborhood G {c j} (2 * R + l) :=
    graphNeighborhood_graphNeighborhood_subset
  have hdisj : Disjoint (K 0) (K 1) :=
    (disjoint_cut_neighborhoods hN).mono (hKsub 0) (hKsub 1)
  have hK : Pairwise fun j k ↦ Disjoint (K j) (K k) := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    exacts [(hjk rfl).elim, hdisj, hdisj.symm, (hjk rfl).elim]
  -- the terms crossing the cuts
  let cross : κ → Prop := fun k ↦ (∃ x ∈ Y k, x ∈ A) ∧ ∃ y ∈ Y k, y ∉ A
  let near : κ → Prop := fun k ↦ Y k ⊆ graphNeighborhood G {0} (2 * R)
  let s : Fin 2 → Finset κ :=
    ![Finset.univ.filter fun k ↦ cross k ∧ near k, Finset.univ.filter fun k ↦ cross k ∧ ¬near k]
  let B : Fin 2 → Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ := fun j ↦ ∑ k ∈ s j, Φ.term k
  have hs (j : Fin 2) : ∀ k ∈ s j, cross k ∧ Y k ⊆ graphNeighborhood G {c j} (2 * R) := by
    intro k hk
    fin_cases j
    · exact (Finset.mem_filter.mp hk).2
    · have h := (Finset.mem_filter.mp hk).2
      exact ⟨h.1, (crossing_subset (by omega) (hDiam k) h.1.1 h.1.2).resolve_left h.2⟩
  have hBH (j : Fin 2) : (B j).IsHermitian := isHermitian_sum_term Φ hHerm _
  have hH : Φ.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hHerm
  -- the terms inside the half ring and outside it
  let HA := ∑ k ∈ Finset.univ.filter (fun k ↦ ¬cross k ∧ Y k ⊆ A), Φ.term k
  let HC := ∑ k ∈ Finset.univ.filter (fun k ↦ ¬cross k ∧ ¬Y k ⊆ A), Φ.term k
  have hHA : HA ∈ supportedOperators (fun _ : Fin N ↦ Fin q) A :=
    sum_term_mem Φ fun k hk ↦ (Finset.mem_filter.mp hk).2.2
  have hHC : HC ∈ supportedOperators (fun _ : Fin N ↦ Fin q) Aᶜ := by
    refine sum_term_mem Φ fun k hk x hx ↦ ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨y, hy, hyA⟩ := Finset.not_subset.mp h2
    exact Finset.mem_compl.mpr fun hxA ↦ h1 ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩
  have hsplit : Φ.hamiltonian - ∑ j, B j = HA + HC := by
    have h1 : Φ.hamiltonian = (B 0 + B 1) + (HA + HC) := by
      have e1 := Finset.sum_filter_add_sum_filter_not Finset.univ cross Φ.term
      have e2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter cross) near Φ.term
      have e3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun k ↦ ¬cross k)
        (fun k ↦ Y k ⊆ A) Φ.term
      simp only [Finset.filter_filter] at e2 e3
      rw [Interaction.hamiltonian, ← e1, ← e2, ← e3]
      rfl
    rw [h1, Fin.sum_univ_two, add_sub_cancel_left]
  have hcomm : Commute HA HC :=
    commute_of_mem_supportedOperators_of_disjoint hHA hHC disjoint_compl_right
  set P := hermitianUnitaryPath (Φ.hamiltonian - ∑ j, B j) t
  have hPH : (Φ.hamiltonian - ∑ j, B j).IsHermitian :=
    hH.sub (isSelfAdjoint_sum _ fun j _ ↦ (hBH j).isSelfAdjoint).isHermitian
  have hPu : P ∈ Matrix.unitaryGroup (Fin N → Fin q) ℂ :=
    SpectralFilter.hermitianUnitaryPath_mem_unitary hPH t
  obtain ⟨-, -, hU, hUK, hUerr⟩ := disjointProjectedPropagator_spec K hK hH B hBH
  set U := disjointProjectedPropagator K hH B hBH
  have herr := hUerr (-t) (fun _ ↦ cutError R b |t| l) fun j r hr ↦ by
    refine (norm_heisenberg_sub_regionExpectation_cut_le Φ hDiam hHerm hBudget (c j)
      (fun k hk ↦ (hs j k hk).2) (fun k hk ↦ ?_) l r).trans (cutError_mono R b l ?_)
    · obtain ⟨x, hx, -⟩ := (hs j k hk).1.1
      exact ⟨x, hx⟩
    · rcases Set.mem_uIcc.mp hr with h | h <;> rw [abs_le] <;>
        constructor <;> linarith [neg_abs_le t, le_abs_self t]
  rw [neg_neg, abs_neg, Fin.sum_univ_two (fun _ ↦ cutError R b |t| l), ← two_mul] at herr
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one] at herr
  have hU0 := hU 0 (-t)
  have hU1 := hU 1 (-t)
  refine ⟨P, hPu, (U 0 (-t))ᴴ, Unitary.star_mem hU0, (U 1 (-t))ᴴ, Unitary.star_mem hU1, ?_,
    supportedOperators_mono (hKsub 0) (star_mem (hUK 0 _)),
    supportedOperators_mono (hKsub 1) (star_mem (hUK 1 _)), ?_⟩
  · intro z hz
    have hPeq (r : ℝ) : hermitianUnitaryPath (Φ.hamiltonian - ∑ j, B j) r =
        hermitianUnitaryPath HA r * hermitianUnitaryPath HC r := by
      rw [hsplit, hermitianUnitaryPath_add_of_commute _ _ hcomm]
    have hCz := (commute_of_mem_supportedOperators_of_disjoint hz
      (hermitianUnitaryPath_mem_supportedOperators hHC t) disjoint_compl_right).eq
    have hAz (r : ℝ) := hermitianUnitaryPath_mem_supportedOperators hHA r
    have hAC := (commute_of_mem_supportedOperators_of_disjoint (hAz (-t))
      (hermitianUnitaryPath_mem_supportedOperators hHC (-t)) disjoint_compl_right).eq
    have hAC' := (commute_of_mem_supportedOperators_of_disjoint (mul_mem hz (hAz t))
      (hermitianUnitaryPath_mem_supportedOperators hHC t) disjoint_compl_right).eq
    have hcan : hermitianUnitaryPath HC (-t) * hermitianUnitaryPath HC t = 1 := by
      simpa using SpectralFilter.hermitianUnitaryPath_mul_neg HC (-t)
    have hfin : Pᴴ * z * P =
        hermitianUnitaryPath HA (-t) * (z * hermitianUnitaryPath HA t) := by
      rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hPH, hPeq (-t),
        show P = _ from hPeq t]
      calc _ = hermitianUnitaryPath HA (-t) * (hermitianUnitaryPath HC (-t) *
              ((z * hermitianUnitaryPath HA t) * hermitianUnitaryPath HC t)) := by
            simp only [Matrix.mul_assoc]
        _ = hermitianUnitaryPath HA (-t) * ((hermitianUnitaryPath HC (-t) *
              hermitianUnitaryPath HC t) * (z * hermitianUnitaryPath HA t)) := by
            rw [hAC']; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcan, Matrix.one_mul]
    rw [hfin]
    exact mul_mem (hAz _) (mul_mem hz (hAz _))
  · have hUU : U 0 (-t) * U 1 (-t) ∈ unitary (Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :=
      mul_mem hU0 hU1
    have hc : (U 0 (-t))ᴴ * (U 1 (-t))ᴴ = (U 0 (-t) * U 1 (-t))ᴴ := by
      rw [(commute_of_mem_supportedOperators_of_disjoint (hUK 0 (-t)) (hUK 1 (-t)) hdisj).eq,
        Matrix.conjTranspose_mul]
    have hc' : (U 0 (-t) * U 1 (-t))ᴴ * (U 0 (-t) * U 1 (-t)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hUU
    have h : (hermitianUnitaryPath Φ.hamiltonian t - P * (U 0 (-t))ᴴ * (U 1 (-t))ᴴ) *
        (U 0 (-t) * U 1 (-t)) =
        -(P - hermitianUnitaryPath Φ.hamiltonian t * (U 0 (-t) * U 1 (-t))) := by
      rw [Matrix.mul_assoc P, hc, Matrix.sub_mul, Matrix.mul_assoc P, hc', Matrix.mul_one, neg_sub]
    rw [← CStarRing.norm_mul_mem_unitary _ hUU, h, norm_neg]
    exact herr

/-- **The right shift is not approximated by the evolution of a local Hamiltonian**
(arXiv:2011.12127, `TN-Review-main.tex`, lines 401 and 2609). Fix the local dimension `q ≥ 2`,
the range `R`, a bound `b` on the total norm of the terms meeting a site, a time `T`, and
`δ < 1/4`. On every sufficiently long ring, for every Hamiltonian with these bounds, every time
`|t| ≤ T` and every phase `ζ`, the operator-norm distance between the right shift and
`ζ e^{itH}` is at least `δ`. -/
theorem exists_forall_le_norm_rightShift_sub_evolution (hq : 2 ≤ q) (R : ℕ) (b T : ℝ) {δ : ℝ}
    (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ {κ : Type*} [Fintype κ] {Y : κ → Finset (Fin N)}
      (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y),
      (∀ k, ∀ x ∈ Y k, ∀ z ∈ Y k, (SimpleGraph.cycleGraph N).edist x z ≤ R) →
      (∀ k, (Φ.term k).IsHermitian) →
      (∀ x, ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ Y k), ‖Φ.term k‖ ≤ b) →
      ∀ t : ℝ, |t| ≤ T → ∀ ζ : ℂ, ‖ζ‖ = 1 →
        δ ≤ ‖mpo (rightShiftTensor q) N - ζ • hermitianUnitaryPath Φ.hamiltonian t‖ := by
  have hlim : Filter.Tendsto (fun l ↦ 2 * cutError R b T l * T) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_cutError R b T).const_mul 2).mul_const T
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (sub_pos.mpr hδ)))
  set l := l₀ + 1
  refine ⟨4 * (2 * R + l) + 4, fun N _ hN κ _ Y Φ hDiam hHerm hBudget t ht ζ hζ ↦ ?_⟩
  obtain ⟨P, hP, W₁, hW₁, W₂, hW₂, hPA, hK, hK', herr⟩ :=
    exists_cut_factorization Φ hDiam hHerm hBudget l hN t
  have hsmall : ‖hermitianUnitaryPath Φ.hamiltonian t - P * W₁ * W₂‖ ≤ 1 / 4 - δ := by
    refine herr.trans (le_trans ?_ (hl₀ l (by omega)).le)
    have h0 : 0 ≤ cutError R b |t| l := by
      have := one_sub_exp_pos
      unfold cutError
      positivity
    have h1 := cutError_mono R b l ht
    have h2 := h0.trans h1
    gcongr
  obtain ⟨D, hDK, hcard, hDA⟩ := exists_transported_region (L := 2 * R + l) (by omega) hN
  have hζζ : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]; simp
  set S := mpo (rightShiftTensor q) N
  have hSu : S ∈ Matrix.unitaryGroup (Fin N → Fin q) ℂ := by
    simp only [S, mpo_rightShiftTensor]
    exact Equiv.Perm.permMatrix_mem_unitaryGroup _
  have hζS : (star ζ • S) * (star ζ • S)ᴴ = S * Sᴴ := by
    rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζζ,
      one_smul]
  have h := quarter_le_norm_sub_mul_mul hq hDK (disjoint_cut_neighborhoods hN) hcard
    (S := star ζ • S) (Matrix.mem_unitaryGroup_iff.mpr
      (hζS.trans (Matrix.mem_unitaryGroup_iff.mp hSu))) hP hW₁ hW₂ (fun x hx ↦ by
      rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hζζ, one_smul]
      exact supportedOperators_mono hDA (rightShift_conj_mem_supportedOperators hx)) hPA hK hK'
  have hrot : ‖star ζ • S - hermitianUnitaryPath Φ.hamiltonian t‖ =
      ‖S - ζ • hermitianUnitaryPath Φ.hamiltonian t‖ := by
    have : star ζ • S - hermitianUnitaryPath Φ.hamiltonian t =
        star ζ • (S - ζ • hermitianUnitaryPath Φ.hamiltonian t) := by
      rw [smul_sub, smul_smul, hζζ, one_smul]
    rw [this, norm_smul, norm_star, hζ, one_mul]
  have htri := norm_sub_le_norm_sub_add_norm_sub (star ζ • S)
    (hermitianUnitaryPath Φ.hamiltonian t) (P * W₁ * W₂)
  rw [hrot] at htri
  linarith

/-- **The left shift is not approximated by the evolution of a local Hamiltonian**
(arXiv:2011.12127, `TN-Review-main.tex`, lines 401 and 2609), with the same uniform bound as for
the right shift. -/
theorem exists_forall_le_norm_leftShift_sub_evolution (hq : 2 ≤ q) (R : ℕ) (b T : ℝ) {δ : ℝ}
    (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ {κ : Type*} [Fintype κ] {Y : κ → Finset (Fin N)}
      (Φ : Interaction (fun _ : Fin N ↦ Fin q) Y),
      (∀ k, ∀ x ∈ Y k, ∀ z ∈ Y k, (SimpleGraph.cycleGraph N).edist x z ≤ R) →
      (∀ k, (Φ.term k).IsHermitian) →
      (∀ x, ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ Y k), ‖Φ.term k‖ ≤ b) →
      ∀ t : ℝ, |t| ≤ T → ∀ ζ : ℂ, ‖ζ‖ = 1 →
        δ ≤ ‖mpo (leftShiftTensor q) N - ζ • hermitianUnitaryPath Φ.hamiltonian t‖ := by
  obtain ⟨N₀, h⟩ := exists_forall_le_norm_rightShift_sub_evolution hq R b T hδ
  refine ⟨N₀, fun N _ hN κ _ Y Φ hDiam hHerm hBudget t ht ζ hζ ↦ ?_⟩
  have h1 := h N hN Φ hDiam hHerm hBudget (-t) (by rwa [abs_neg]) (star ζ) (by rwa [norm_star])
  rwa [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    star_star, SpectralFilter.hermitianUnitaryPath_conjTranspose
      (Interaction.isHermitian_hamiltonian hHerm), neg_neg, mpo_rightShiftTensor,
    ← mpo_leftShiftTensor] at h1

end Evolution

end MPOTensor
