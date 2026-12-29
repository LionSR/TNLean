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
import Mathlib.Data.Set.Card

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

/-- At the first deterministic position there are strictly more heads
than letters in a head. -/
theorem exists_steady_heads (hd : 0 < finrank F V)
    (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤) :
    ∃ h : ℕ, Finite (Head A h) ∧ h < Nat.card (Head A h) ∧
      Steady {w | IsPersistentPrefix A w} h (h + 1) := by
  classical
  let q := N + finrank F V
  let L := {w | IsBasicWord (F := F) A w}
  obtain ⟨i, hi, hh⟩ := exists_steady_near_head (A := A) hd he
  have hsome : ∃ i, Steady L i q := ⟨i, hh⟩
  let p := Nat.find hsome
  have hp : p < finrank F V := (Nat.find_min' hsome hh).trans_lt hi
  have hlen : p + 1 ≤ q := by dsimp [q]; omega
  have hspan := submodule_pow_eq_top_of_le hN he (n := q - (p + 1)) (by dsimp [q]; omega)
  have hset : heads L q p = {w | w.length = p ∧ IsPersistentPrefix A w} :=
    heads_basicWords_eq (by omega) (submodule_pow_eq_top_of_le hN he (by omega))
  have hfin : (wordsAt L q).Finite := finite_wordsAt_basicWords A q
  have hf : (heads L q p).Finite := hfin.image _
  rw [hset] at hf
  refine ⟨p, hf, ?_, (steady_basicWords_iff_persistent hlen hspan).mp (Nat.find_spec hsome)⟩
  change p < Nat.card {w : List ι | w.length = p ∧ IsPersistentPrefix A w}
  rw [Nat.card_coe_set_eq]
  by_cases hz : 0 < p
  · rw [← hset]
    by_contra! hc
    obtain ⟨j, hj, hss⟩ := exists_steady_of_ncard_heads_le hfin hz hc
    exact Nat.find_min hsome hj hss
  have h0 : p = 0 := Nat.eq_zero_of_not_pos hz
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  apply lt_of_eq_of_lt h0
  apply (Set.ncard_pos hf).mpr
  refine ⟨[], h0.symm, ?_⟩
  intro he'
  have hz' : earlierColumns A [] = ⊥ := by
    apply bot_unique
    refine iSup_le fun v ↦ ?_
    exact (v.property.2.ne (List.length_eq_zero_iff.mp v.property.1)).elim
  rw [hz'] at he'
  simp [wordEval, Module.End.one_eq_id] at he'

/-- A letter and successor head may be chosen at every deterministic head. -/
theorem exists_head_transition (hN : 0 < N)
    (he : Submodule.span F (Set.range A) ^ N = ⊤)
    (hs : Steady {w | IsPersistentPrefix A w} h (h + 1)) (w : Head A h) :
    ∃ (a : ι) (v : Head A h), v.val = (w.val ++ [a]).drop 1 ∧
      IsPersistentPrefix A (w.val ++ [a]) ∧
      Follows (headMap A w.val) (A a) (headMap A v.val) := by
  obtain ⟨a, ha⟩ := w.property.2.exists_persistent_snoc hN he
  have hv := (factorClosed_persistentPrefixes hN he).drop ha 1
  exact ⟨a, ⟨_, by simp [w.property.1], hv⟩, rfl, ha,
    follows_drop hN he ha (by simpa [w.property.1] using hs)⟩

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
  choose a f hf ha ht using exists_head_transition hN he hs
  refine full_of_heads (h := h) hN he fun i ↦ ?_
  exact full_of_transitions (fun j : Head A h ↦ headMap A j.val)
    (fun j ↦ headMap_ne_zero j.property.2) f (fun j ↦ A (a j))
    (fun j ↦ Submodule.subset_span (Set.mem_range_self (a j))) ht hd hN he Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) k (by simpa using hk) i (Finset.mem_univ _)

end MPSTensor.WordGrowth
