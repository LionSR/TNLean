/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Edit
public import QICLean.Entropy.Classical.TailEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Sym.Card

/-!
# Entropy and counting for records of words

An edit specifies an end of the word and either an inserted letter or a deletion.
Thus a word at distance `k` from a given word has a description by `k` choices from
an alphabet of size `2 * (Fintype.card α + 1)`. Grouping tuples by the distances of
their individual words gives both the cardinality bound and the entropy estimate.
-/

@[expose] public section

open Finset

namespace WordRecord

variable {X I α : Type*}

private def edit (x : List α) : Bool × Option α → List α
  | (false, some a) => a :: x
  | (true, some a) => x ++ [a]
  | (false, none) => x.tail
  | (true, none) => x.dropLast

private theorem exists_edit {x y : List α} (h : (graph α).Adj x y) :
    ∃ j, edit x j = y := by
  obtain ⟨a, h | h | h | h⟩ := h
  · exact ⟨(false, some a), h.symm⟩
  · exact ⟨(true, some a), h.symm⟩
  · exact ⟨(false, none), by rw [h]; rfl⟩
  · exact ⟨(true, none), by simp [h, edit]⟩

variable [Fintype α]

/-- At positive radius a ball with its centre removed has at most `D ^ r` words,
where `D` counts the possible edits. In a ball about a neighbour, the omitted word
can be exchanged for the centre. This saves one place for the empty sequence of edits. -/
theorem card_ball_le (x : List α) (r : ℕ) (s : Finset (List α))
    (hs : ∀ y ∈ s, dist x y ≤ r) (h0 : 0 < r → x ∉ s) :
    s.card ≤ (2 * (Fintype.card α + 1)) ^ r := by
  classical
  induction r generalizing x s with
  | zero =>
    rw [pow_zero]
    refine card_le_one.mpr fun y hy z hz ↦ ?_
    have he (a) (ha : a ∈ s) := (reachable x a).dist_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (hs a ha))
    exact (he _ hy).symm.trans (he _ hz)
  | succ r ih =>
    let T (j) := s.filter fun y ↦ (graph α).Adj x (edit x j) ∧ dist (edit x j) y ≤ r
    have hc : s ⊆ univ.biUnion T := by
      intro y hy
      obtain ⟨p, hp⟩ := (reachable x y).exists_walk_length_eq_dist
      cases p with
      | nil => exact (h0 (by omega) hy).elim
      | cons h p =>
        obtain ⟨j, hj⟩ := exists_edit h
        refine mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hy, ?_⟩⟩
        rw [hj]
        exact ⟨h, (SimpleGraph.dist_le p).trans
          (Nat.le_of_succ_le_succ (hp.le.trans (hs _ hy)))⟩
    have ht (j) : (T j).card ≤ (2 * (Fintype.card α + 1)) ^ r := by
      by_cases hr : 0 < r
      · rcases (T j).eq_empty_or_nonempty with h | ⟨u, hu⟩
        · simp [h]
        have hx : x ∉ T j := fun h ↦ h0 (by omega) (mem_filter.mp h).1
        have hcard : (T j).card ≤ ((insert x (T j)).erase (edit x j)).card := by
          simpa [hx] using pred_card_le_card_erase (s := insert x (T j)) (a := edit x j)
        refine hcard.trans (ih (edit x j) _ ?_ (fun _ ↦ notMem_erase _ _))
        intro y hy
        rcases mem_insert.mp (mem_erase.mp hy).2 with rfl | h
        · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (mem_filter.mp hu).2.1.symm).le.trans hr
        · exact (mem_filter.mp h).2.2
      · exact ih (edit x j) (T j) (fun _ h ↦ (mem_filter.mp h).2.2) (fun h ↦ (hr h).elim)
    rw [pow_succ']
    simpa using (card_le_card hc).trans (card_biUnion_le_card_mul univ T _ (fun j _ ↦ ht j))

variable [DecidableEq α] [Fintype I] {F : ℕ}

private theorem card_distances_le (s : Finset X) (w : X → I → List α)
    (hf : ∀ v, (s.filter fun x ↦ w x = v).card ≤ F) (c : I → List α) (t : I → ℕ) :
    (s.filter fun x ↦ (fun i ↦ dist (c i) (w x i)) = t).card ≤
      F * (2 * (Fintype.card α + 1)) ^ (∑ i, t i) := by
  classical
  let B (i : I) := (s.image fun x ↦ w x i).filter fun y ↦ dist (c i) y = t i
  have hc : (Fintype.piFinset B).card ≤ (2 * (Fintype.card α + 1)) ^ (∑ i, t i) := by
    rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    refine prod_le_prod fun i _ ↦ card_ball_le (c i) _ _ (fun y hy ↦ (mem_filter.mp hy).2.le) ?_
    intro h hi
    exact h.ne ((dist_self _).symm.trans (mem_filter.mp hi).2)
  refine le_trans ?_ (Nat.mul_le_mul_left F hc)
  apply card_le_mul_card_image_of_maps_to (f := w)
  · intro x hx
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1, congrFun (mem_filter.mp hx).2 i⟩
  · intro v _
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hf v)

private theorem sum_weights_le (s : Finset X) (w : X → I → List α)
    (hf : ∀ v, (s.filter fun x ↦ w x = v).card ≤ F) (c : I → List α) :
    ∑ x ∈ s, (4 * (Fintype.card α + 1 : ℝ))⁻¹ ^ (∑ i, dist (c i) (w x i)) ≤
      F * (2 : ℝ) ^ Fintype.card I := by
  classical
  let L (x : X) (i : I) := dist (c i) (w x i)
  let m := s.sup fun x ↦ ∑ i, L x i
  let T := Fintype.piFinset fun _ : I ↦ range (m + 1)
  have hL : ∀ x ∈ s, L x ∈ T := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (single_le_sum (f := L x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
      (le_sup (f := fun z ↦ ∑ j, L z j) hx)
  let r := (4 * (Fintype.card α + 1 : ℝ))⁻¹
  have hr : 2 * (Fintype.card α + 1 : ℝ) * r = 1 / 2 := by
    unfold r
    field_simp
    ring
  rw [← sum_fiberwise_of_maps_to' hL (fun t ↦ r ^ (∑ i, t i))]
  calc
    _ ≤ ∑ t ∈ T, (F : ℝ) * ∏ i, (1 / 2 : ℝ) ^ t i := by
      refine sum_le_sum fun t _ ↦ ?_
      rw [sum_const, nsmul_eq_mul, prod_pow_eq_pow_sum, ← hr, mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold r; positivity)
      exact_mod_cast card_distances_le s w hf c t
    _ ≤ _ := by
      rw [← mul_sum, sum_prod_piFinset (range (m + 1)) (fun (_ : I) j ↦ (1 / 2 : ℝ) ^ j),
        prod_const, card_univ]
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num [Nat.Ico_zero_eq_range] at h
      gcongr

/-- The entropy in nats of a finite distribution on records of words, allowing at most
`F` positive-probability outcomes for each record. The centre of each word is arbitrary. -/
theorem probabilityEntropy_le_of_dist [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (w : X → I → List α) (hF : 0 < F)
    (hf : ∀ v, (univ.filter fun x ↦ 0 < p x ∧ w x = v).card ≤ F) (c : I → List α) :
    Entropy.probabilityEntropy p ≤ Real.log F + Fintype.card I * Real.log 2 +
      Real.log (4 * (Fintype.card α + 1 : ℝ)) *
        ∑ i, ∑ x, p x * (dist (c i) (w x i) : ℝ) := by
  let s := univ.filter fun x ↦ 0 < p x
  have supp (f : X → ℝ) (h : ∀ x, p x = 0 → f x = 0) : ∑ x : s, f x = ∑ x, f x := by
    rw [sum_coe_sort]
    refine sum_subset (subset_univ s) fun x hx hx' ↦ h x ?_
    exact le_antisymm (not_lt.mp fun h ↦ hx' (mem_filter.mpr ⟨hx, h⟩)) (hp x)
  let a := 4 * (Fintype.card α + 1 : ℝ)
  let q (x : X) := a⁻¹ ^ (∑ i, dist (c i) (w x i)) / (F * (2 : ℝ) ^ Fintype.card I)
  have ha : 0 < a := by unfold a; positivity
  have hq : ∑ x : s, q x ≤ 1 := by
    rw [sum_coe_sort]
    unfold q
    rw [← sum_div, div_le_one (by positivity)]
    exact sum_weights_le s w (fun v ↦ by simpa only [s, filter_filter] using hf v) c
  have h := Entropy.probabilityEntropy_le_sum_mul_neg_log (fun x : s ↦ p x)
    (fun x ↦ q x) (fun x ↦ hp x) ((supp p (fun _ h ↦ h)).trans hs)
    (fun x ↦ by unfold q; positivity) hq
  rw [Entropy.probabilityEntropy, supp (fun x ↦ Real.negMulLog (p x)) (fun x hx ↦ by simp [hx]),
    supp (fun x ↦ p x * -Real.log (q x)) (fun x hx ↦ by simp [hx])] at h
  refine h.trans_eq ?_
  have hlog (x : X) : -Real.log (q x) = Real.log F + Fintype.card I * Real.log 2 +
      Real.log a * ∑ i, (dist (c i) (w x i) : ℝ) := by
    unfold q
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_inv, Nat.cast_sum]
    ring
  simp_rw [hlog, mul_add (p _) (_ + _), mul_left_comm (p _) (Real.log a), mul_sum]
  rw [sum_add_distrib, ← sum_mul, hs, one_mul, sum_comm]

/-- The number of outcomes of total distance at most `M`. One extra coordinate for
unused distance turns the distance vectors into weak compositions of `M`. -/
theorem card_cost_le (s : Finset X) (w : X → I → List α)
    (hf : ∀ v, (s.filter fun x ↦ w x = v).card ≤ F) (c : I → List α) (M : ℕ) :
    (s.filter fun x ↦ (∑ i, dist (c i) (w x i)) ≤ M).card ≤
      F * (M + Fintype.card I).choose (Fintype.card I) * (2 * (Fintype.card α + 1)) ^ M := by
  classical
  let S := s.filter fun x ↦ (∑ i, dist (c i) (w x i)) ≤ M
  let T := piAntidiag (univ : Finset (Option I)) M
  let L (x : X) (i : I) := dist (c i) (w x i)
  let t (x : X) (j : Option I) := j.elim (M - ∑ i, L x i) (L x)
  have ht : ∀ x ∈ S, t x ∈ T := by
    intro x hx
    refine mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ mem_univ _⟩
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (mem_filter.mp hx).2
  have hc : T.card = (M + Fintype.card I).choose (Fintype.card I) := by
    unfold T
    rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose,
      Fintype.card_option, show Fintype.card I + 1 + M - 1 = M + Fintype.card I by omega]
    exact Nat.choose_symm_add
  rw [← hc, mul_right_comm]
  apply card_le_mul_card_image_of_maps_to ht
  intro u hu
  have hm := (mem_piAntidiag.mp hu).1
  rw [Fintype.sum_option] at hm
  have hsum : (∑ i, u (some i)) ≤ M := by omega
  calc
    _ ≤ (s.filter fun x ↦ L x = fun i ↦ u (some i)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, funext fun i ↦ congrFun he (some i)⟩
    _ ≤ _ := (card_distances_le s w hf c (fun i ↦ u (some i))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hsum))

end WordRecord
