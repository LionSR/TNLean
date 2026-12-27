/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Gram

/-!
# Ordered complex gates with several alternatives

A gate is an identity plus a sum of product operators. Each summand has
its own binary variable. Selecting two alternatives of one gate kills the
word in a single incident cell. This permits exactly the same deletion
estimate as for elementary one-summand gates.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.FilteredWires

/-- At fixed gate size the sum of absolute coefficients is at most the
square of the local Hilbert dimension times the distance to the identity.
Each matrix unit is a product of site matrix units. -/
theorem local_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (K : Matrix (∀ j, D j) (∀ j, D j) ℂ) :
    K = 1 + ∑ x, ∑ y, (K - 1) x y •
      piKronecker (fun j ↦ Matrix.single (x j) (y j) (1 : ℂ)) ∧
    ∑ x, ∑ y, ‖(K - 1) x y‖ ≤ (Fintype.card (∀ j, D j) : ℝ) ^ 2 * ‖K - 1‖ := by
  constructor
  · have hs : K - 1 = ∑ x, ∑ y, (K - 1) x y •
        piKronecker (fun j ↦ Matrix.single (x j) (y j) (1 : ℂ)) := by
      simpa only [← Matrix.single_eq_piKronecker, Matrix.smul_single, smul_eq_mul, mul_one]
        using (K - 1).matrix_eq_sum_single
    rw [← hs, add_sub_cancel]
  · refine (sum_le_sum (s := univ) (fun x _ ↦ sum_le_sum (s := univ)
      (fun y _ ↦ norm_apply_le_l2_opNorm (K - 1) x y))).trans_eq ?_
    simp [sq, mul_assoc]

variable {V : Type*} [DecidableEq V]

/-- Alternatives of a gate are exclusive. -/
def choice {M : Type*} [AddCommMonoid M] [One M] (X : V → M) (S : Finset V) : M :=
  if S = ∅ then 1 else if S.card = 1 then ∑ x ∈ S, X x else 0

/-- The gate variables of a list of gates, each given by its alternatives. -/
def events (l : List (Finset V)) := l.toFinset.biUnion id

private theorem sum_split {M : Type*} [AddCommMonoid M] {s t : Finset V}
    (h : Disjoint s t) (f : Finset V → M) :
    ∑ A ∈ (s ∪ t).powerset, f A = ∑ S ∈ s.powerset, ∑ T ∈ t.powerset, f (S ∪ T) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x s hx ih =>
    obtain ⟨ht, hs⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_powerset_insert (by simp [hx, ht]), sum_powerset_insert hx,
      ih hs, ih hs]
    simp only [insert_union]

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
private theorem sum_choice (s : Finset V) (a : V → ℂ) (X : V → Matrix m m ℂ) :
    1 + ∑ x ∈ s, a x • X x = ∑ A ∈ s.powerset, (∏ x ∈ A, a x) • choice X A := by
  let f (x : V) : Finset V := {x}
  have h : insert ∅ (s.image f) ⊆ s.powerset := by
    simp [insert_subset_iff, image_subset_iff, f]
  have he : ∅ ∉ s.image f := by simp [f]
  have hi : Function.Injective f := by intro x y; simp [f]
  rw [← sum_subset h, sum_insert he, sum_image hi.injOn]
  · simp [choice, f]
  · intro A hA hn
    have h0 : A ≠ ∅ := (not_or.mp (mt mem_insert.mpr hn)).1
    have h1 : A.card ≠ 1 := by
      intro hc
      obtain ⟨x, rfl⟩ := card_eq_one.mp hc
      exact hn (mem_insert_of_mem (mem_image.mpr
        ⟨x, mem_powerset.mp hA (mem_singleton_self x), rfl⟩))
    simp [choice, h0, h1]

/-- The exact binary expansion of an ordered product of gates. No two
operators within a product are interchanged. -/
theorem prod_gates (l : List (Finset V)) (h : l.Pairwise Disjoint)
    (a : V → ℂ) (X : V → Matrix m m ℂ) :
    (l.map fun s ↦ 1 + ∑ x ∈ s, a x • X x).prod =
      ∑ A ∈ (events l).powerset, (∏ x ∈ A, a x) •
        (l.map fun s ↦ choice X (A ∩ s)).prod := by
  induction l with
  | nil => simp [events]
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := List.pairwise_cons.mp h
    have hd : Disjoint s (events l) := by
      refine disjoint_left.mpr fun x hx he ↦ ?_
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (hs t (List.mem_toFinset.mp ht)) hx hxt
    have he : events (s :: l) = s ∪ events l := by simp [events]
    rw [he, sum_split hd, List.map_cons, List.prod_cons, sum_choice, ih hl, sum_mul]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    have hS' := mem_powerset.mp hS
    have hT' := mem_powerset.mp hT
    have hs' : (S ∪ T) ∩ s = S := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hS',
        disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hT'), union_empty]
    have ht' : (l.map fun t ↦ choice X ((S ∪ T) ∩ t)) =
        l.map fun t ↦ choice X (T ∩ t) := by
      refine List.map_congr_left fun t ht ↦ ?_
      rw [union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp ((hs t ht).mono_left hS'), empty_union]
    rw [List.map_cons, List.prod_cons, hs', ht', prod_union (hd.mono hS' hT'),
      smul_mul_assoc, mul_smul_comm, mul_smul]

variable {W H n : Type*} [Fintype W] [Fintype H] [DecidableEq H]
  [Fintype n] [DecidableEq n] (e : m × n ≃ (W → H))

local notation "𝓗" => EuclideanSpace ℂ H

omit [Fintype m] [Fintype n] in
private theorem onWires_one : onWires e (fun _ ↦ 1) = 1 := by
  classical
  simp only [onWires, map_one, piKronecker_one, submatrix_one_equiv]

omit [DecidableEq m] [DecidableEq n] in
private theorem onWires_mul (X Y : W → 𝓗 →L[ℂ] 𝓗) :
    onWires e X * onWires e Y = onWires e (fun j ↦ X j * Y j) := by
  classical
  simp only [onWires, submatrix_mul_equiv, piKronecker_mul, map_mul]

private theorem onWires_choice (X : V → W → 𝓗 →L[ℂ] 𝓗) (A : Finset V)
    (l : List (Finset V)) (h : ∀ s ∈ l, (A ∩ s).card ≤ 1) :
    (l.map fun s ↦ choice (fun x ↦ onWires e (X x)) (A ∩ s)).prod =
      onWires e (fun j ↦ (l.map fun s ↦ choice (fun x ↦ X x j) (A ∩ s)).prod) := by
  induction l with
  | nil => simp [onWires_one]
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons, ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))]
    rcases (A ∩ s).eq_empty_or_nonempty with he | he
    · simp [choice, he]
    obtain ⟨x, hx⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr he))
    simp [choice, hx, onWires_mul]

variable [Fintype V] {w : W → Wire V (EuclideanSpace ℂ H)}
  {e : m × n ≃ (W → H)} {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}

/-- Build the Gram expansion from local gates. For a legal selection,
`grouped` says only that the factors on each wire have been collected in
physical cell order. An illegal selection must set at least one local word
to zero. A gate and its adjoint use separate sets of variables. -/
def GateExpansion.ofGates (l : List (Finset V)) (h : l.Pairwise Disjoint)
    (X : V → W → 𝓗 →L[ℂ] 𝓗)
    (key : W → Block V 𝓗 → V)
    (physical : Finset V → W → Block V 𝓗 → 𝓗 →L[ℂ] 𝓗)
    (hp : Private w (events l) key)
    (hg : Kᴴ * K = (l.map fun s ↦ 1 + ∑ x ∈ s, a x • onWires e (X x)).prod)
    (grouped : ∀ A ⊆ events l, (∀ s ∈ l, (A ∩ s).card ≤ 1) → ∀ j,
      (w j).physical (physical A j) =
        (l.map fun s ↦ choice (fun x ↦ X x j) (A ∩ s)).prod)
    (conflict : ∀ A ⊆ events l, ∀ s ∈ l, 1 < (A ∩ s).card →
      ∃ j, (w j).physical (physical A j) = 0) : GateExpansion w a e K where
  G := events l
  key := key
  physical := physical
  privateCells := hp
  gram := by
    rw [hg, prod_gates l h a (fun x ↦ onWires e (X x))]
    refine sum_congr rfl fun A hA ↦ ?_
    have hsub := mem_powerset.mp hA
    by_cases hc : ∀ s ∈ l, (A ∩ s).card ≤ 1
    · rw [onWires_choice e X A l hc]
      simp_rw [grouped A hsub hc]
    push Not at hc
    obtain ⟨s, hs, hc⟩ := hc
    obtain ⟨j, hj⟩ := conflict A hsub s hs hc
    have hz : (l.map fun t ↦ choice (fun x ↦ onWires e (X x)) (A ∩ t)).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.mpr ⟨s, hs, ?_⟩)
      simp [choice, (card_pos.mp (by omega : 0 < (A ∩ s).card)).ne_empty, hc.ne']
    have hw : onWires e (fun i ↦ (w i).physical (physical A i)) = 0 := by
      unfold onWires
      rw [(piKronecker_eq_zero_iff _).mpr ⟨j, by simp only [hj, map_zero]⟩]
      rfl
    rw [hz, hw]

end TNLean.MPS.AreaLaw.FilteredWires

end
