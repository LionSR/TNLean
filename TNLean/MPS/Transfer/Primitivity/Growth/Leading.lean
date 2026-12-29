/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Assembly
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Leading continuations detect the joint kernel

At a deterministic position, follow the selected transitions for `h` steps.
The resulting head is lexicographically first among those seen by the
initial observation, and already has full observed range. When the
transition is a permutation this makes the observations triangular:
their ranks plus the dimension of any common kernel sum to at most `D`.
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

variable {ι : Type*} [LinearOrder ι] {h : ℕ} {A : ι → End F V}

omit [Module.Finite F V] in
private theorem range_step {P : V →ₗ[F] W} {Q : V →ₗ[F] Z} {X Y : End F V}
    (ht : Follows P X Q) (hy : range (Q.comp Y) = range Q) :
    range ((P.comp X).comp Y) = range P := by
  refine le_antisymm ((range_comp_le_range _ _).trans_eq ht.1) ?_
  rw [← ht.1]
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := (show Q v ∈ range (Q.comp Y) from hy.symm ▸ mem_range_self _ _)
  refine ⟨u, ?_⟩
  have h : Y u - v ∈ ker Q := mem_ker.mpr (by rw [map_sub, ← comp_apply, hu, sub_self])
  exact sub_eq_zero.mp (by rw [comp_apply, ← map_sub]; exact mem_ker.mp (ht.2 h))

omit [Module.Finite F V] in
private theorem leading_word (a : Head A h → ι) (f : Head A h → Head A h)
    (hf : ∀ i, (f i).val = (i.val ++ [a i]).drop 1)
    (ht : ∀ i, Follows (headMap A i.val) (A (a i)) (headMap A (f i).val))
    (hl : ∀ i b, b < a i → (headMap A i.val).comp (A b) = 0)
    (n : ℕ) (i : Head A h) :
    ∃ w : List ι, w.length = n ∧ (f^[n] i).val = (i.val ++ w).drop n ∧
      range ((headMap A i.val).comp (wordEval A w)) = range (headMap A i.val) ∧
      ∀ u : List ι, u.length = n → u < w → (headMap A i.val).comp (wordEval A u) = 0 := by
  induction n generalizing i with
  | zero =>
    refine ⟨[], rfl, by simp, ?_, ?_⟩
    · simp [wordEval, End.one_eq_id]
    · intro u hu he
      exact (he.ne (List.length_eq_zero_iff.mp hu)).elim
  | succ n ih =>
    obtain ⟨w, hw, he, hr, hk⟩ := ih (f i)
    refine ⟨a i :: w, by simp [hw], ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, he, hf, ← List.drop_append_of_le_length
        (show 1 ≤ (i.val ++ [a i]).length by simp), List.drop_drop, List.append_assoc,
        Nat.add_comm 1]
      rfl
    · have h := range_step (ht i) hr
      simpa only [wordEval, List.map_cons, List.prod_cons, End.mul_eq_comp, comp_assoc] using h
    · rintro (_ | ⟨b, u⟩) hu hut
      · simp at hu
      have hcons : (headMap A i.val).comp (wordEval A (b :: u)) =
          ((headMap A i.val).comp (A b)).comp (wordEval A u) := by
        simp only [wordEval, List.map_cons, List.prod_cons, End.mul_eq_comp, comp_assoc]
      rw [hcons]
      rcases List.cons_lt_cons_iff.mp hut with hb | ⟨rfl, hub⟩
      · rw [hl i b hb, zero_comp]
      · exact range_le_ker_iff.mp
          ((range_le_ker_iff.mpr (hk u (by simpa using hu) hub)).trans (ht i).2)

/-- Each observation sees its full range on the head reached after
`h` steps and kills every earlier word of length `h`. -/
theorem leading_head [WellFoundedLT ι] {N : ℕ} (hN : 0 < N)
    (he : Submodule.span F (Set.range A) ^ N = ⊤)
    (hs : Steady {w | IsPersistentPrefix A w} h (h + 1))
    (a : Head A h → ι) (f : Head A h → Head A h)
    (hf : ∀ i, (f i).val = (i.val ++ [a i]).drop 1)
    (ha : ∀ i, IsPersistentPrefix A (i.val ++ [a i]))
    (ht : ∀ i, Follows (headMap A i.val) (A (a i)) (headMap A (f i).val))
    (i : Head A h) :
    range ((headMap A i.val).comp (wordEval A (f^[h] i).val)) = range (headMap A i.val) ∧
    ∀ j : Head A h, j < f^[h] i → (headMap A i.val).comp (wordEval A j.val) = 0 := by
  obtain ⟨w, _, hw, hr, hk⟩ := leading_word a f hf ht (fun i _ ↦
    headMap_comp_of_lt hN he (ha i) (by simpa [i.property.1] using hs)) h i
  rw [show List.drop h (i.val ++ w) = w from
    (congrArg (fun n ↦ List.drop n (i.val ++ w)) i.property.1.symm).trans List.drop_left] at hw
  refine ⟨by rw [hw]; exact hr, fun j hj ↦ hk _ j.property.1 ?_⟩
  rw [← hw]
  exact hj

variable {I : Type*} [LinearOrder I] {U : I → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]

/-- A family of observations with triangular witnesses is jointly
surjective. In particular their ranks cannot use any of the dimensions
in their common kernel. -/
theorem sum_rank_add_le_of_triangular (P : ∀ i, V →ₗ[F] U i) (M : I → End F V)
    (hM : ∀ i, range ((P i).comp (M i)) = range (P i))
    (hl : ∀ i j, j < i → (P i).comp (M j) = 0)
    (K : Submodule F V) (hK : ∀ i, K ≤ ker (P i)) (s : Finset I) :
    ∑ i ∈ s, finrank F (range (P i)) + finrank F K ≤ finrank F V := by
  suffices ∀ T : Submodule F V, K ≤ T → (∀ i ∈ s, range (M i) ≤ T) →
      ∑ i ∈ s, finrank F (range (P i)) + finrank F K ≤ finrank F T by
    exact (this ⊤ le_top (fun _ _ ↦ le_top)).trans (Submodule.finrank_le _)
  induction s using Finset.induction_on_max with
  | empty =>
    intro T hT _
    simpa using Submodule.finrank_mono hT
  | insert i s hi ih =>
    intro T hT hm
    have hn : i ∉ s := fun h ↦ lt_irrefl i (hi i h)
    have hle := ih (T ⊓ ker (P i)) (le_inf hT (hK i)) (fun j hj ↦
      le_inf (hm j (Finset.mem_insert_of_mem hj)) (range_le_ker_iff.mpr (hl i j (hi j hj))))
    have he := ((P i).comp T.subtype).finrank_range_add_finrank_ker
    rw [range_comp, Submodule.range_subtype, ker_comp, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_eq, Submodule.range_subtype] at he
    have hsub : range (P i) ≤ T.map (P i) := by
      nth_rw 1 [← hM i]
      rw [range_comp]
      exact Submodule.map_mono (hm i (Finset.mem_insert_self _ _))
    have := Submodule.finrank_mono hsub
    rw [Finset.sum_insert hn]
    omega

end MPSTensor.WordGrowth
