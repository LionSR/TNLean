/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.HeadAction
import QICLean.Kraus.Wielandt.Shitov.BasicLanguage
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Counting and assembling the persistent heads

Let `h` be the first deterministic position and `p` the number of
persistent heads of length `h`. The preceding branching forces `h < p`.
The observation ranks sum to at most `D`, by the ordered column
filtration. Thus at most `D²-p` further steps suffice, and adjoining
the heads costs only `h` steps.

Project improvement to the exact-length estimate of Shitov (2026),
doi:10.1007/s00023-026-01728-6.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

open WordLanguage

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable {A : ι → End F V} {N h : ℕ}

/-- The states of the finite transition system at depth `h`. -/
abbrev Head (A : ι → End F V) (h : ℕ) :=
  {w : List ι // w.length = h ∧ IsPersistentPrefix A w}

omit [WellFoundedLT ι] in
private theorem finrank_headMap (A : ι → End F V) (w : List ι) :
    finrank F (range (headMap A w)) + finrank F (earlierColumns A w) =
      finrank F ↥(earlierColumns A w ⊔ range (wordEval A w) : Submodule F V) := by
  let U := earlierColumns A w
  let T := range (wordEval A w)
  have he := (U.mkQ.comp T.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype] at he
  have hh := Submodule.finrank_sup_add_finrank_inf_eq T U
  rw [sup_comm] at hh
  rw [headMap, range_comp]
  change finrank F (T.map U.mkQ) + finrank F U = finrank F ↥(U ⊔ T : Submodule F V)
  omega

omit [WellFoundedLT ι] in
/-- Successive column quotients use disjoint increments of the ambient dimension. -/
theorem sum_rank_headMap_le (s : Finset (Head A h)) :
    ∑ i ∈ s, finrank F (range (headMap A i.val)) ≤ finrank F V := by
  suffices ∀ T : Submodule F V, (∀ i ∈ s,
      earlierColumns A i.val ⊔ range (wordEval A i.val) ≤ T) →
      ∑ i ∈ s, finrank F (range (headMap A i.val)) ≤ finrank F T by
    exact (this ⊤ (fun _ _ ↦ le_top)).trans (Submodule.finrank_le _)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro T ht
    have hn : i ∉ s := fun h ↦ lt_irrefl i (hi i h)
    have hle := ih (earlierColumns A i.val) (fun j hj ↦
      earlierColumns_sup_le (j.property.1.trans i.property.1.symm) (hi j hj))
    rw [Finset.sum_insert hn]
    refine (Nat.add_le_add_left hle _).trans ?_
    rw [finrank_headMap]
    exact Submodule.finrank_mono (ht i (Finset.mem_insert_self _ _))

omit [WellFoundedLT ι] in
private theorem finite_heads (A : ι → End F V) (h : ℕ) : Finite (Head A h) := by
  let f (w : Head A h) : Fin (finrank F V + 1) :=
    ⟨finrank F (earlierColumns A w.val), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  have hf : StrictMono f := by
    intro u v huv
    refine Submodule.finrank_lt_finrank_of_lt ?_
    have hle := earlierColumns_sup_le (A := A) (u.property.1.trans v.property.1.symm) huv
    exact lt_of_le_of_ne (le_sup_left.trans hle)
      (fun he ↦ u.property.2 (he.symm ▸ le_sup_right.trans hle))
  exact Finite.of_injective f hf.injective

private theorem steady_of_card (he : (⨆ a, range (A a)) = ⊤)
    (hle : Nat.card (Head A (h + 1)) ≤ Nat.card (Head A h)) :
    Steady {w | IsPersistentPrefix A w} h (h + 1) := by
  classical
  let := finite_heads A h
  let := Fintype.ofFinite (Head A h)
  let := finite_heads A (h + 1)
  let := Fintype.ofFinite (Head A (h + 1))
  choose a ha using fun w : Head A h ↦ extend_head he w.property.2
  let e (w : Head A h) : Head A (h + 1) := ⟨w.val ++ [a w], by simp [w.property.1], ha w⟩
  have ht (w : Head A h) : (e w).val.take h = w.val := by
    exact (congrArg (fun n ↦ (e w).val.take n) w.property.1.symm).trans List.take_left
  have hi : Function.Injective e := by
    intro u v huv
    exact Subtype.ext (by rw [← ht u, ← ht v, huv])
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  have hs := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective e hi) hle⟩).2
  apply steady_iff.mpr
  intro u hu v hv huv
  obtain ⟨x, hx⟩ := hs ⟨u, hu⟩
  obtain ⟨y, hy⟩ := hs ⟨v, hv⟩
  have hx' : (e x).val = u := congrArg Subtype.val hx
  have hy' : (e y).val = v := congrArg Subtype.val hy
  rw [← hx', ← hy', ht, ht] at huv
  rw [← hx', ← hy', Subtype.ext huv]

/-- At the first deterministic position there are strictly more heads
than letters in a head. This uses only spanning columns, so it applies
also when no power spans the entire algebra. -/
theorem exists_steady_heads (hd : 0 < finrank F V)
    (he : (⨆ a, range (A a)) = ⊤) :
    ∃ h : ℕ, Finite (Head A h) ∧ h < Nat.card (Head A h) ∧
      Steady {w | IsPersistentPrefix A w} h (h + 1) := by
  by_contra hc
  have hg (h : ℕ) : h < Nat.card (Head A h) := by
    induction h with
    | succ h ih =>
      have hlt : Nat.card (Head A h) < Nat.card (Head A (h + 1)) :=
        lt_of_not_ge fun hle ↦ hc ⟨h, finite_heads A h, ih, steady_of_card he hle⟩
      exact lt_of_le_of_lt ih hlt
    | zero =>
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
      refine Nat.card_pos_iff.mpr ⟨⟨⟨[], rfl, ?_⟩⟩, finite_heads A 0⟩
      intro he'
      have hz : earlierColumns A [] = ⊥ := by
        apply bot_unique
        refine iSup_le fun v ↦ ?_
        exact (v.property.2.ne (List.length_eq_zero_iff.mp v.property.1)).elim
      rw [hz] at he'
      simp [wordEval, Module.End.one_eq_id] at he'
  exact (hg (finrank F V)).not_ge (card_persistentPrefixes_le A _)

omit [Module.Finite F V] in
/-- A letter and successor head may be chosen at every deterministic head. -/
theorem exists_head_transition (he : (⨆ a, range (A a)) = ⊤)
    (hs : Steady {w | IsPersistentPrefix A w} h (h + 1)) (w : Head A h) :
    ∃ (a : ι) (v : Head A h), v.val = (w.val ++ [a]).drop 1 ∧
      IsPersistentPrefix A (w.val ++ [a]) ∧
      Follows (headMap A w.val) (A a) (headMap A v.val) := by
  obtain ⟨a, ha⟩ := extend_head he w.property.2
  have ht := follows_drop he ha (by simpa [w.property.1] using hs)
  let v := (w.val ++ [a]).drop 1
  refine ⟨a, ⟨v, by simp [v, w.property.1], ?_⟩, rfl, ha, ht⟩
  intro hv
  have hz : headMap A v = 0 := by
    rwa [headMap, ← range_le_ker_iff, Submodule.ker_mkQ]
  have hk := ht.2
  rw [show headMap A ((w.val ++ [a]).drop 1) = 0 from hz, ker_zero] at hk
  apply headMap_ne_zero w.property.2
  rw [← range_eq_bot, ← ht.1, ker_eq_top.mp (top_unique hk), range_zero]

/-- Full observations after the chosen heads imply full matrix span at the total length. -/
theorem full_of_heads (hN : 0 < N)
    (he : Submodule.span F (Set.range A) ^ N = ⊤) {k : ℕ}
    (hs : ∀ i : Head A h,
      (Submodule.span F (Set.range A) ^ k).map (postcomp V (headMap A i.val)) =
        range (postcomp V (headMap A i.val))) :
    Submodule.span F (Set.range A) ^ (h + k) = ⊤ := by
  apply pow_eq_top_of_spanning_head_quotients (h := h) hN he
  intro w hw hp
  rw [← show _ = range (postcomp V ((earlierColumns A w).mkQ.comp (wordEval A w))) from
    hs ⟨w, hw, hp⟩]
  rintro _ ⟨Y, hy, rfl⟩
  refine ⟨wordEval A w * Y, ?_, rfl⟩
  rw [← hw, pow_add]
  exact Submodule.mul_mem_mul (wordEval_mem_pow A w) hy

/-- The head-dependent length `h + k` suffices when the remaining `k`
steps cover the sum of observed dimensions minus the number of heads. -/
theorem full_of_steady_heads (hd : 2 ≤ finrank F V) (hN : 0 < N)
    (he : Submodule.span F (Set.range A) ^ N = ⊤)
    (hs : Steady {w | IsPersistentPrefix A w} h (h + 1))
    [Fintype (Head A h)] {k : ℕ}
    (hk : finrank F V * (∑ i : Head A h, finrank F (range (headMap A i.val))) ≤
      Fintype.card (Head A h) + k) :
    Submodule.span F (Set.range A) ^ (h + k) = ⊤ := by
  classical
  choose a f hf ha ht using exists_head_transition (columns_of_one hN (he.ge Submodule.mem_top)) hs
  refine full_of_heads (h := h) hN he fun i ↦ ?_
  exact full_of_transitions (fun j : Head A h ↦ headMap A j.val)
    (fun j ↦ headMap_ne_zero j.property.2) f (fun j ↦ A (a j))
    (fun j ↦ Submodule.subset_span (Set.mem_range_self (a j))) ht hd hN he Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) k (by simpa using hk) i (Finset.mem_univ _)

end MPSTensor.WordGrowth
