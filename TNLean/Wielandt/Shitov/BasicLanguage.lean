/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TNLean.Wielandt.Shitov.Prefixes
import TNLean.Wielandt.Shitov.WordLanguage

/-!
# Deterministic positions of basic words

Once words of a fixed length span the algebra, persistent prefixes
describe the heads of the basic words at all sufficiently large lengths.
The finite-dimensional bounds on heads and on full words give the two
deterministic positions used in Shitov's proof.
-/

namespace Wielandt

open WordLanguage

variable {F V ι : Type*} [Field F] [LinearOrder ι] [WellFoundedLT ι]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {A : ι → Module.End F V}

omit [WellFoundedLT ι] [Module.Finite F V] in
/-- The language of basic words is closed under taking contiguous factors. -/
theorem factorClosed_basicWords (A : ι → Module.End F V) :
    FactorClosed {w | IsBasicWord (F := F) A w} :=
  fun _ _ _ h => IsBasicWord.of_factor h

omit [WellFoundedLT ι] in
/-- The set of basic words of each length is finite. -/
theorem finite_wordsAt_basicWords (A : ι → Module.End F V) (q : ℕ) :
    (wordsAt {w | IsBasicWord (F := F) A w} q).Finite := by
  exact Set.finite_coe_iff.mp (linearIndepOn_basicWords (F := F) A q).finite

/-- For a length at which all suffixes together span the algebra, the heads
of the basic words are exactly the persistent prefixes. -/
theorem heads_basicWords_eq {q g : ℕ} (hgq : g ≤ q)
    (hfull : Submodule.span F (Set.range A) ^ (q - g) = ⊤) :
    heads {w | IsBasicWord (F := F) A w} q g =
      {w | w.length = g ∧ IsPersistentPrefix A w} := by
  ext w
  constructor
  · rintro ⟨u, ⟨hlen, hu⟩, rfl⟩
    refine ⟨by simp [hlen, Nat.min_eq_left hgq], ?_⟩
    have hb : IsBasicWord (F := F) A (u.take g ++ u.drop g) := by
      simpa only [List.take_append_drop, Set.mem_ofPred_eq] using hu
    exact hb.persistentPrefix_of_full_suffix (by simpa [hlen] using hfull)
  · rintro ⟨hwlen, hw⟩
    obtain ⟨t, htlen, hb⟩ := hw.exists_basic_append hfull
    exact ⟨w ++ t, ⟨by simp [hwlen, htlen, Nat.add_sub_of_le hgq], hb⟩,
      by simp [← hwlen]⟩

/-- Persistent prefixes are closed under taking contiguous factors. -/
theorem factorClosed_persistentPrefixes {N : ℕ} (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    FactorClosed {w | IsPersistentPrefix A w} := by
  intro u v w hp
  obtain ⟨t, ht, hb⟩ := IsPersistentPrefix.exists_basic_append hp hfull
  have hvt : IsBasicWord (F := F) A (v ++ (w ++ t)) :=
    IsBasicWord.of_factor (u := u) (w := []) (by simpa [List.append_assoc] using hb)
  apply hvt.persistentPrefix_of_full_suffix
  apply submodule_pow_eq_top_of_le hN hfull
  simp [ht]

/-- A persistent prefix can be extended by one letter and remain persistent. -/
theorem IsPersistentPrefix.exists_persistent_snoc {w : List ι} {N : ℕ}
    (hw : IsPersistentPrefix A w) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    ∃ a : ι, IsPersistentPrefix A (w ++ [a]) := by
  obtain ⟨t, ht, hb⟩ := hw.exists_basic_append
    (submodule_pow_eq_top_of_le hN hfull (n := N + 1) (by omega))
  cases t with
  | nil => simp at ht
  | cons a t =>
    refine ⟨a, ?_⟩
    have hb' : IsBasicWord (F := F) A ((w ++ [a]) ++ t) := by
      simpa [List.append_assoc] using hb
    apply hb'.persistentPrefix_of_full_suffix
    simpa using (show t.length = N by simpa using ht) ▸ hfull

/-- There is a deterministic position among the first `dim V` positions
at length `N + dim V` when words of length `N` already span. -/
theorem exists_steady_near_head {N : ℕ} (hd : 0 < Module.finrank F V)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    ∃ h < Module.finrank F V,
      Steady {w | IsBasicWord (F := F) A w} h (N + Module.finrank F V) := by
  apply exists_steady_of_ncard_heads_le (finite_wordsAt_basicWords A _) hd
  rw [heads_basicWords_eq (by omega) (by simpa using hfull)]
  change Nat.card {w : List ι // w.length = Module.finrank F V ∧ IsPersistentPrefix A w} ≤ _
  exact card_persistentPrefixes_le A _

/-- There is a deterministic position in the basic words of length
`(dim V)^2`, by linear independence. -/
theorem exists_steady_near_tail (A : ι → Module.End F V) (hd : 0 < Module.finrank F V) :
    ∃ p < Module.finrank F V ^ 2,
      Steady {w | IsBasicWord (F := F) A w} p (Module.finrank F V ^ 2) := by
  let q := Module.finrank F V ^ 2
  change ∃ p < q, Steady _ p q
  apply exists_steady_of_ncard_heads_le (finite_wordsAt_basicWords A q) (pow_pos hd _)
  have hh : heads {w | IsBasicWord (F := F) A w} q q =
      wordsAt {w | IsBasicWord (F := F) A w} q := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [List.take_of_length_le (show v.length ≤ q from hv.1.le)]
    · intro hw
      exact ⟨w, hw, List.take_of_length_le hw.1.le⟩
  rw [hh]
  change Nat.card {w : List ι // w.length = q ∧ IsBasicWord (F := F) A w} ≤ q
  rw [card_basicWords]
  apply (Submodule.finrank_le _).trans
  simp [q, Module.finrank_linearMap, pow_two]

end Wielandt
