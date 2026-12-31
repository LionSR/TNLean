/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainDuhamel
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Dynamics.WeightedCommutator

/-!
# Factorial propagation along a chain

Project estimate strengthening the chain bound used in Hastings,
arXiv:0705.2024v4, lines 96–112. At each step remove just the terms
straddling the next cut. After the first step each directed path only pays
for one boundary, independently of the width of the interactions.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.ChainInteraction

variable {L q R : ℕ} {b : ℝ} {h : ChainInteraction L q R}

local notation "Op" => Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
local notation "splitAt" => crossingTerms (fun X : ChainSupport L R ↦ X.val)
local notation "acts" => supportedOperators (fun _ : Fin L ↦ Fin q)

/-- A cut bound is always nonnegative, including on an empty chain. -/
theorem HasCutBound.nonneg (hb : h.HasCutBound b) : 0 ≤ b :=
  (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hb 0)

/-- Every term split by an interval straddles at least one of its endpoints. -/
theorem HasCutBound.interval_le (hb : h.HasCutBound b) (a z : ℕ) :
    ∑ X ∈ splitAt (interval L a z), ‖h.term X‖ ≤ 2 * b := by
  let U := ChainSupport.crossing L R a
  let V := ChainSupport.crossing L R z
  have hsub : splitAt (interval L a z) ⊆ U ∪ V := by
    intro X hX
    obtain ⟨⟨x, hx, hi⟩, y, hy, ho⟩ := mem_crossingTerms.mp hX
    rw [mem_interval] at hi ho
    rw [mem_union]
    by_cases hy' : y.val < a
    · exact Or.inl (ChainSupport.mem_crossing.mpr ⟨⟨y, hy, hy'⟩, x, hx, hi.1⟩)
    · exact Or.inr (ChainSupport.mem_crossing.mpr ⟨⟨x, hx, hi.2⟩, y, hy, by omega⟩)
  rw [two_mul]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)).trans ?_
  refine le_trans ?_ (add_le_add (hb a) (hb z))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The total split weight for a union of intervals costs at most two cuts
per interval, even if the intervals overlap. -/
theorem HasCutBound.union_le (hb : h.HasCutBound b)
    {ι : Type*} (I : Finset ι) (a z : ι → ℕ) {D : Finset (Fin L)}
    (hD : ∀ x, x ∈ D ↔ ∃ i ∈ I, x ∈ interval L (a i) (z i)) :
    ∑ X ∈ splitAt D, ‖h.term X‖ ≤ 2 * I.card * b := by
  classical
  let V := fun i ↦ splitAt (interval L (a i) (z i))
  calc
    _ ≤ ∑ X ∈ splitAt D, ∑ i ∈ I, if X ∈ V i then ‖h.term X‖ else 0 := by
      refine sum_le_sum fun X hX ↦ ?_
      obtain ⟨⟨x, hx, hi⟩, y, hy, ho⟩ := mem_crossingTerms.mp hX
      obtain ⟨i, hi, hxi⟩ := (hD x).mp hi
      have hxv : X ∈ V i :=
        mem_crossingTerms.mpr ⟨⟨x, hx, hxi⟩, y, hy, fun e ↦ ho ((hD y).mpr ⟨i, hi, e⟩)⟩
      apply le_trans _ (single_le_sum (f := fun i ↦ if X ∈ V i then ‖h.term X‖ else 0)
        (fun _ _ ↦ by split <;> simp) hi)
      simp [hxv]
    _ ≤ ∑ _i ∈ I, 2 * b := by
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ le_trans ?_ (hb.interval_le (a i) (z i))
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun X hx ↦ (mem_filter.mp hx).2)
        (fun _ _ _ ↦ norm_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Outside the retained region, only the truncation error contributes to
a commutator. -/
theorem norm_commutator_le_sub_inside (h : ChainInteraction L q R)
    {D Y : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts D) (hB : B ∈ acts Y) (hd : Disjoint D Y) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖B‖ * ‖heisenbergEvolution h.hamiltonian t A -
        heisenbergEvolution (h.inside D) t A‖ := by
  have he := commute_of_mem_supportedOperators_of_disjoint (h.inside_supported hA t) hB hd
  simpa only [sub_mul, mul_sub, he.eq, sub_sub_sub_cancel_right] using
    norm_commutator_le (heisenbergEvolution h.hamiltonian t A -
      heisenbergEvolution (h.inside D) t A) B

private theorem mem_prefix {S : Finset (Fin L)} {A : Op} (hA : A ∈ acts S)
    {j p : ℕ} (hd : ∀ x ∈ S, x.val + p < j) : A ∈ acts (interval L 0 j) :=
  supportedOperators_mono (fun x hx ↦ mem_interval_zero_iff.mpr (by
    have := hd x hx; omega)) hA

variable (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasCutBound b)

include hh hb

/-- One-sided truncation. A distance strictly greater than `n R` requires
at least `n+1` steps across successive cuts. -/
theorem HasCutBound.norm_sub_prefix (n j : ℕ) {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) (hd : ∀ x ∈ S, x.val + n * R < j) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
      heisenbergEvolution (h.inside (interval L 0 j)) t A‖ ≤
        ‖A‖ * propagationWeight b t (n + 1) := by
  induction n generalizing j t with
  | zero =>
    have ha := mem_prefix hA hd
    refine le_trans (h.norm_sub_inside_succ hh ha hb.nonneg (norm_nonneg A) (m := 1)
      (by rw [one_mul]; exact hb j) 0 ?_ t) (by simp)
    intro X _ s
    rw [propagationWeight_zero, mul_one]
    simpa only [norm_heisenbergEvolution (LocalInteraction.isHermitian_hamiltonian hh)] using
      norm_commutator_le (heisenbergEvolution h.hamiltonian s A) (h.term X)
  | succ n ih =>
    have hd' (x : Fin L) (hx : x ∈ S) : x.val + n * R < j - R := by
      have := hd x hx
      rw [Nat.succ_mul] at this
      omega
    have ha := mem_prefix hA hd
    refine le_trans (h.norm_sub_inside_succ hh ha hb.nonneg (norm_nonneg A) (m := 1)
      (by rw [one_mul]; exact hb j) (n + 1) ?_ t) (by simp)
    intro X hX s
    obtain ⟨y, hy, hyj⟩ := (ChainSupport.mem_crossing.mp hX).2
    have he : Disjoint (interval L 0 (j - R)) X.val := by
      refine disjoint_left.mpr fun z hz hzX ↦ ?_
      have := X.property.2 _ hzX _ hy
      rw [mem_interval_zero_iff] at hz
      omega
    have ha' := mem_prefix hA hd'
    rw [mul_assoc (2 * _)]
    exact (h.norm_commutator_le_sub_inside ha' (h.mem X) he s).trans
      (mul_le_mul_of_nonneg_left (ih _ hd' s) (by positivity))

/-- Propagation between ordered supports. There is no factor counting sites. -/
theorem HasCutBound.norm_commutator_ordered (n j : ℕ) {S Y : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y)
    (hs : ∀ x ∈ S, x.val + n * R < j) (hy : ∀ y ∈ Y, j ≤ y.val) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖B‖ * ‖A‖ * propagationWeight b t (n + 1) := by
  have ha := mem_prefix hA hs
  have hd : Disjoint (interval L 0 j) Y :=
    disjoint_left.mpr fun y h₁ h₂ ↦ (mem_interval_zero_iff.mp h₁).not_ge (hy y h₂)
  rw [mul_assoc (2 * _)]
  exact (h.norm_commutator_le_sub_inside ha hB hd t).trans
    (mul_le_mul_of_nonneg_left (HasCutBound.norm_sub_prefix hh hb n j hA hs t)
      (by positivity))


/-- Truncation on a finite interval pays for two cuts in the first step and
one per step thereafter. There is no dependence on the interval length. -/
theorem HasCutBound.norm_sub_interval (n a z : ℕ) {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S)
    (hd : ∀ x ∈ S, (a = 0 ∨ a + n * R ≤ x.val) ∧ x.val + n * R < z) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
      heisenbergEvolution (h.inside (interval L a z)) t A‖ ≤
        2 * ‖A‖ * propagationWeight b t (n + 1) := by
  have ha : A ∈ acts (interval L a z) :=
    supportedOperators_mono (fun x hx ↦ mem_interval.mpr (by have := hd x hx; omega)) hA
  refine h.norm_sub_inside_succ hh ha hb.nonneg (norm_nonneg A) (hb.interval_le a z) n ?_ t
  intro X hX s
  cases n with
  | zero =>
    rw [propagationWeight_zero, mul_one]
    simpa only [norm_heisenbergEvolution (LocalInteraction.isHermitian_hamiltonian hh)] using
      norm_commutator_le (heisenbergEvolution h.hamiltonian s A) (h.term X)
  | succ n =>
    obtain ⟨y, hy, hy'⟩ := (mem_crossingTerms.mp hX).2
    rw [mem_interval] at hy'
    simp only [Nat.succ_mul] at hd
    by_cases hya : y.val < a
    · rw [norm_commutator_heisenbergEvolution_neg (LocalInteraction.isHermitian_hamiltonian hh)]
      have hs (x : Fin L) (hx : x ∈ X.val) : x.val + n * R < a + (n * R + R) := by
        have := X.property.2 _ hy _ hx
        omega
      have he := HasCutBound.norm_commutator_ordered hh hb n _ (h.mem X) hA hs
        (fun x hx ↦ (hd x hx).1.resolve_left (by omega)) (-s)
      rwa [propagationWeight_neg, mul_right_comm 2] at he
    · exact HasCutBound.norm_commutator_ordered hh hb n (z - R) hA (h.mem X)
        (fun x hx ↦ by have := hd x hx; omega)
        (fun x hx ↦ by have := X.property.2 _ hx _ hy; omega) s

/-- A term reaching beyond the `n R`-neighbourhood has an `n`-step
commutator bound, even if the initial set has several components. -/
theorem HasCutBound.norm_commutator_term (n : ℕ) {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) (X : ChainSupport L R) {y : Fin L} (hy : y ∈ X.val)
    (hd : ∀ x ∈ S, n * R < Nat.dist x.val y.val) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * h.term X -
        h.term X * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖h.term X‖ * (2 * ‖A‖) * propagationWeight b t n := by
  cases n with
  | zero =>
    refine (norm_commutator_le _ _).trans ?_
    rw [norm_heisenbergEvolution (LocalInteraction.isHermitian_hamiltonian hh),
      propagationWeight_zero, mul_one]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  | succ n =>
    -- Positions near an end require clipping the interval but no actual cut there.
    let a := y.val - (n + 1) * R
    let z := y.val + (n + 1) * R + 1
    have he : Disjoint (interval L a z) S := by
      refine disjoint_left.mpr fun x hx hxS ↦ ?_
      have := hd x hxS
      simp only [mem_interval, a, z, Nat.dist] at hx this
      omega
    have hs (x : Fin L) (hx : x ∈ X.val) : a ≤ x.val ∧ x.val + n * R < z := by
      have := X.property.2 _ hx _ hy
      have := X.property.2 _ hy _ hx
      simp only [a, z, Nat.succ_mul]
      omega
    have ha : h.term X ∈ acts (interval L a z) :=
      supportedOperators_mono (fun x hx ↦ mem_interval.mpr (by have := hs x hx; omega)) (h.mem X)
    rw [norm_commutator_heisenbergEvolution_neg (LocalInteraction.isHermitian_hamiltonian hh)]
    refine (h.norm_commutator_le_sub_inside ha hA he (-t)).trans ?_
    have hb' := HasCutBound.norm_sub_interval hh hb n a z (h.mem X) (fun x hx ↦ by
      refine ⟨?_, (hs x hx).2⟩
      have := X.property.2 _ hx _ hy
      simp only [a, Nat.succ_mul]
      omega) (-t)
    rw [propagationWeight_neg] at hb'
    refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2 * ‖A‖)).trans_eq ?_
    ring

end ManyBody.ChainInteraction
