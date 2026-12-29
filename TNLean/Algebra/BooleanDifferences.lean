/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite differences of set functions on a Boolean lattice

A function supported on a set of coordinates has zero alternating sum
on every cube involving another coordinate. A bound on the order of
nonzero differences permits downward interpolation from a band of
consecutive Hamming layers. The final estimate bounds the sum of
mixed differences in terms of averages of the original function on
the successive layers.
-/

@[expose] public section

noncomputable section

namespace Finset

variable {V ι : Type*} {D S : Finset V} {F : Finset V → ℝ}

/-- Local dependence of a real set function. -/
def IsLocalOn (F : Finset V → ℝ) (D : Finset V) : Prop :=
  ∀ A B, (∀ i ∈ D, i ∈ A ↔ i ∈ B) → F A = F B

/-- Alternating sum over a Boolean cube, with sign positive at the
empty set. -/
def alternatingSum (F : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ A ∈ S.powerset, (-1) ^ A.card * F A

theorem alternatingSum_sum [Fintype ι] (f : ι → Finset V → ℝ) (S : Finset V) :
    alternatingSum (fun A ↦ ∑ t, f t A) S = ∑ t, alternatingSum (f t) S := by
  simp only [alternatingSum, mul_sum]
  rw [sum_comm]

variable [DecidableEq V] {i j : V}

/-- Cancellation along one coordinate of the cube. -/
theorem alternatingSum_eq_zero_of_insert (hi : i ∈ S)
    (h : ∀ A, i ∉ A → F (insert i A) = F A) : alternatingSum F S = 0 := by
  unfold alternatingSum
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun A hA ↦ ?_
  have ha : i ∉ A := fun hi ↦ notMem_erase _ _ (mem_powerset.mp hA hi)
  rw [h A ha, card_insert_of_notMem ha, pow_succ]
  ring

theorem IsLocalOn.insert_eq (h : IsLocalOn F D) (hi : i ∉ D) (A : Finset V) :
    F (insert i A) = F A := by
  apply h
  intro x hx
  simp [ne_of_mem_of_not_mem hx hi]

omit [DecidableEq V] in
theorem IsLocalOn.alternatingSum_eq_zero (h : IsLocalOn F D) (hs : ¬S ⊆ D) :
    alternatingSum F S = 0 := by
  classical
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hs
  exact alternatingSum_eq_zero_of_insert hi (fun A _ ↦ h.insert_eq hi' A)

/-- A set function of degree less than `d` which vanishes on layers
`a,…,r`, a band of at least `d` layers, vanishes below them too. -/
theorem eq_zero_below_layers {a d r : ℕ} (h₁ : a + d ≤ D.card + 1) (h₂ : a + d ≤ r + 1)
    (hdeg : ∀ A ⊆ D, ∀ S ⊆ D \ A, S.card = d → alternatingSum (fun B ↦ F (B ∪ A)) S = 0)
    (hzero : ∀ A ⊆ D, a ≤ A.card → A.card ≤ r → F A = 0)
    (A : Finset V) (hA : A ⊆ D) (hr : A.card ≤ r) : F A = 0 := by
  by_cases h : a ≤ A.card
  · exact hzero A hA h hr
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr
    (show d ≤ (D \ A).card by rw [card_sdiff_of_subset hA]; omega)
  obtain ⟨hs, hd⟩ := mem_powersetCard.mp hS
  have he := hdeg A hA S hs hd
  unfold alternatingSum at he
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset S))] at he
  · simpa using he
  · intro B hB hb
    have ht := (mem_powerset.mp hB).trans hs
    have hsub : B ⊆ D := ht.trans sdiff_subset
    have hc := card_union_of_disjoint (disjoint_sdiff_self_left.mono_left ht)
    have hbc := card_le_card (mem_powerset.mp hB)
    have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp hb)
    dsimp only
    rw [eq_zero_below_layers h₁ h₂ hdeg hzero (B ∪ A) (union_subset hsub hA) (by omega),
      mul_zero]
termination_by D.card - A.card
decreasing_by
  have := card_le_card (union_subset hsub hA)
  omega

/-- The second difference in two coordinates. -/
def mixedDifference (F : Finset V → ℝ) (i j : V) (A : Finset V) : ℝ :=
  F (insert i (insert j A)) + F A - F (insert i A) - F (insert j A)

theorem mixedDifference_sum [Fintype ι] (f : ι → Finset V → ℝ) (i j : V) (A : Finset V) :
    mixedDifference (fun B ↦ ∑ t, f t B) i j A = ∑ t, mixedDifference (f t) i j A := by
  simp [mixedDifference, sum_add_distrib, sum_sub_distrib]

theorem IsLocalOn.mixedDifference_eq_zero (h : IsLocalOn F D) (hi : ¬(i ∈ D ∧ j ∈ D))
    (A : Finset V) : mixedDifference F i j A = 0 := by
  unfold mixedDifference
  by_cases hu : i ∈ D
  · have hj : j ∉ D := fun hj ↦ hi ⟨hu, hj⟩
    rw [insert_comm, h.insert_eq hj, h.insert_eq hj]
    ring
  · rw [h.insert_eq hu, h.insert_eq hu]
    ring

theorem IsLocalOn.mixedDifference (h : IsLocalOn F D) (i j : V) :
    IsLocalOn (mixedDifference F i j) D := by
  intro A B he
  have hi (x : V) (hx : x ∈ D) := he x hx
  unfold Finset.mixedDifference
  rw [h (insert i (insert j A)) (insert i (insert j B)) (by
    intro x hx; simp only [mem_insert, hi x hx]), h A B he,
    h (insert i A) (insert i B) (by intro x hx; simp only [mem_insert, hi x hx]),
    h (insert j A) (insert j B) (by intro x hx; simp only [mem_insert, hi x hx])]

omit [DecidableEq V] in
/-- Sum the alternating differences at fixed order using only layer sums. -/
theorem sum_alternatingSum_powersetCard (F : Finset V → ℝ) (D : Finset V) (p : ℕ) :
    ∑ S ∈ D.powersetCard p, alternatingSum F S =
      ∑ j ∈ range (p + 1), (-1 : ℝ) ^ j * (D.card - j).choose (p - j) *
        ∑ A ∈ D.powersetCard j, F A := by
  classical
  have h (S : Finset V) (hs : S ∈ D.powersetCard p) :
      alternatingSum F S = ∑ j ∈ range (p + 1), ∑ A ∈ D.powersetCard j,
        if A ⊆ S then (-1 : ℝ) ^ j * F A else 0 := by
    obtain ⟨ht, hp⟩ := mem_powersetCard.mp hs
    rw [alternatingSum, sum_powerset, hp]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun A hA ↦ by rw [(mem_powersetCard.mp (mem_filter.mp hA).1).2]
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨ha.trans ht, hb⟩, ha⟩, fun ⟨⟨_, hb⟩, ha⟩ ↦ ⟨ha, hb⟩⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  obtain ⟨ha, he⟩ := mem_powersetCard.mp hA
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_powersetCard_subset A D p ha (he ▸ Nat.le_of_lt_succ (mem_range.mp hj)), he]
  ring

omit [DecidableEq V] in
/-- A uniform bound `J` on layer averages controls the *sum* of all
order-`p` differences. No pointwise bound on the function is needed. -/
theorem abs_sum_alternatingSum_le {J : ℝ} (p : ℕ)
    (h : ∀ j, |∑ A ∈ D.powersetCard j, F A| ≤ (D.card.choose j : ℝ) * J) :
    |∑ S ∈ D.powersetCard p, alternatingSum F S| ≤
      2 ^ p * (D.card.choose p : ℝ) * J := by
  rw [sum_alternatingSum_powersetCard]
  apply (abs_sum_le_sum_abs _ _).trans
  have hsum : (2 : ℝ) ^ p = ∑ j ∈ range (p + 1), (p.choose j : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose p).symm
  rw [hsum, sum_mul, sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)).trans_eq ?_
  have he : (D.card.choose p : ℝ) * p.choose j =
      D.card.choose j * ((D.card - j).choose (p - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [mul_comm (p.choose j : ℝ), he]
  ring

omit [DecidableEq V] in
private theorem alternatingSum_affine (a b : ℝ) (hS : 2 ≤ S.card) :
    alternatingSum (fun A ↦ b + A.card * a) S = 0 := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hcard := card_erase_add_one hi
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
  refine Eq.trans ?_ (alternatingSum_eq_zero_of_insert (F := fun _ ↦ -a) hj (by simp))
  unfold alternatingSum
  conv_lhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_congr rfl fun A hA ↦ ?_
  have hiA : i ∉ A := fun h ↦ notMem_erase _ _ (mem_powerset.mp hA h)
  dsimp only
  rw [card_insert_of_notMem hiA, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

omit [DecidableEq V] in
/-- If all proper subsets have the same affine law, the first possible
deviation is the top difference, up to sign. -/
theorem alternatingSum_eq_of_affine_on_ssubsets (a b : ℝ) (hS : 2 ≤ S.card)
    (h : ∀ A ⊂ S, F A = b + A.card * a) :
    alternatingSum F S = (-1) ^ S.card * (F S - (b + S.card * a)) := by
  classical
  rw [← sub_zero (alternatingSum F S), ← alternatingSum_affine a b hS]
  simp only [alternatingSum, ← sum_sub_distrib, ← mul_sub]
  refine sum_eq_single_of_mem S (mem_powerset_self _) fun A hA he ↦ ?_
  have hs := mem_powerset.mp hA
  rw [h A ⟨hs, fun h' ↦ he (Subset.antisymm hs h')⟩, sub_self, mul_zero]

end Finset
