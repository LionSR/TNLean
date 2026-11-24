/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.Wielandt.Shitov.BasicLanguage
import TNLean.Wielandt.Shitov.Periodicity

/-!
# A bounded periodic middle in long basic words

The first deterministic position of long basic words bounds the number of
heads needed to describe their periodic continuations. The deterministic
position at length `(dim V)^2` bounds the length of the remaining suffix.
-/

namespace Wielandt

open WordLanguage

variable {F V ι : Type*} [Field F] [LinearOrder ι] [WellFoundedLT ι]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {A : ι → Module.End F V}

/-- A persistent prefix has basic extensions by any number of letters. -/
theorem IsPersistentPrefix.exists_basic_extension {w : List ι} {N m : ℕ}
    (hw : IsPersistentPrefix A w) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    ∃ t : List ι, t.length = m ∧ IsBasicWord (F := F) A (w ++ t) := by
  obtain ⟨v, hv, hb⟩ := hw.exists_basic_append
    (submodule_pow_eq_top_of_le hN hfull (n := N + m) (by omega))
  refine ⟨v.take m, by simp [hv], ?_⟩
  have ht := (factorClosed_basicWords A).take hb (w.length + m)
  simpa [List.take_length_add_append] using ht

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem heads_at_length (L : Set (List ι)) (q : ℕ) : heads L q q = wordsAt L q := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [List.take_of_length_le (show v.length ≤ q from hv.1.le)]
  · intro hw
    exact ⟨w, hw, List.take_of_length_le hw.1.le⟩

/-- At sufficiently large lengths, determinism at a position is equivalent
to determinism of the persistent prefixes at the same position. -/
theorem steady_basicWords_iff_persistent {i q : ℕ} (hiq : i + 1 ≤ q)
    (hfull : Submodule.span F (Set.range A) ^ (q - (i + 1)) = ⊤) :
    Steady {w | IsBasicWord (F := F) A w} i q ↔
      Steady {w | IsPersistentPrefix A w} i (i + 1) := by
  unfold Steady
  rw [heads_at_length, heads_basicWords_eq hiq hfull]
  rfl

/-- The two positions used to bound the transient and the terminal part
of a long basic word. -/
structure BasicPositions (A : ι → Module.End F V) (N : ℕ) where
  head : ℕ
  tail : ℕ
  head_lt : head < Module.finrank F V
  tail_lt : tail < Module.finrank F V ^ 2
  steady_head : Steady {w | IsBasicWord (F := F) A w} head (N + Module.finrank F V)
  head_min : ∀ i < head, ¬ Steady {w | IsBasicWord (F := F) A w} i (N + Module.finrank F V)
  steady_tail : Steady {w | IsBasicWord (F := F) A w} tail (Module.finrank F V ^ 2)

/-- Deterministic positions exist whenever a fixed length already spans the algebra. -/
theorem exists_basicPositions {N : ℕ} (hd : 0 < Module.finrank F V)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    Nonempty (BasicPositions A N) := by
  classical
  obtain ⟨p, hp, hps⟩ := exists_steady_near_tail A hd
  let H (i : ℕ) := Steady {w | IsBasicWord (F := F) A w} i (N + Module.finrank F V)
  have he : ∃ i, H i := (exists_steady_near_head (A := A) hd hfull).imp fun _ h => h.2
  have hb : Nat.find he < Module.finrank F V := by
    obtain ⟨i, hi, hs⟩ := exists_steady_near_head (A := A) hd hfull
    exact (Nat.find_min' he hs).trans_lt hi
  exact ⟨⟨Nat.find he, p, hb, hp, Nat.find_spec he, fun _ hi => Nat.find_min he hi, hps⟩⟩

namespace BasicPositions

variable {N : ℕ} (B : BasicPositions A N)

/-- The length left after propagating the second deterministic position. -/
noncomputable def suffixLength : ℕ := Module.finrank F V ^ 2 - (B.tail + 1)

/-- The first deterministic position of the persistent prefixes is no
later than the second position. -/
theorem head_le_tail (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    B.head ≤ B.tail := by
  by_contra! h
  let d := Module.finrank F V
  let q := N + d + d ^ 2
  have ht := B.tail_lt
  have hs := B.steady_tail.of_length_le (factorClosed_basicWords A) ht (q' := q)
    (by dsimp [q, d]; omega)
  have hh := B.head_lt
  have hq : B.tail + 1 ≤ q := by dsimp [q]; omega
  have hspan : Submodule.span F (Set.range A) ^ (q - (B.tail + 1)) = ⊤ :=
    submodule_pow_eq_top_of_le hN hfull (by dsimp [q, d]; omega)
  have hp := (steady_basicWords_iff_persistent hq hspan).mp hs
  have hq' : B.tail + 1 ≤ N + d := by dsimp [d]; omega
  have hspan' : Submodule.span F (Set.range A) ^ (N + d - (B.tail + 1)) = ⊤ :=
    submodule_pow_eq_top_of_le hN hfull (by dsimp [d]; omega)
  exact B.head_min B.tail h ((steady_basicWords_iff_persistent hq' hspan').mpr hp)

omit [WellFoundedLT ι] [Module.Finite F V] in
/-- Among long basic words, the head determines every letter except
possibly those in the last `suffixLength` positions. -/
theorem take_eq_of_head_eq {q : ℕ} {u v : List ι}
    (hq : N + Module.finrank F V + Module.finrank F V ^ 2 ≤ q)
    (hu : u ∈ wordsAt {w | IsBasicWord (F := F) A w} q)
    (hv : v ∈ wordsAt {w | IsBasicWord (F := F) A w} q)
    (hhead : u.take B.head = v.take B.head) :
    u.take (q - B.suffixLength) = v.take (q - B.suffixLength) := by
  have hh := B.head_lt
  have ht := B.tail_lt
  have hf := factorClosed_basicWords A
  have htail : q - B.suffixLength = q + (B.tail + 1) - Module.finrank F V ^ 2 := by
    unfold suffixLength
    omega
  apply take_eq_of_steady_interval hu hv (p := B.head)
  · omega
  · intro i hi hr
    by_cases hti : B.tail ≤ i
    · exact B.steady_tail.propagate hf ht hti (by omega)
    · exact B.steady_head.propagate hf (by omega) hi (by omega)
  · exact hhead

/-- A persistent prefix of the prescribed length can be used to read off
the determined part of a long basic word. -/
theorem take_eq_of_persistent {q : ℕ} {u z : List ι}
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hq : N + Module.finrank F V + Module.finrank F V ^ 2 ≤ q)
    (hu : u ∈ wordsAt {w | IsBasicWord (F := F) A w} q)
    (hz : IsPersistentPrefix A z) (hzlen : z.length ≤ q - B.suffixLength)
    (hhead : u.take B.head = z.take B.head) :
    u.take z.length = z := by
  obtain ⟨v, hv, hb⟩ := hz.exists_basic_extension (m := q - z.length) hN hfull
  have hlen : z.length + v.length = q := by omega
  have hh : B.head ≤ z.length := by
    have hp := B.head_lt
    by_contra! h
    have huLen : u.length = q := hu.1
    have he := congrArg List.length hhead
    simp [List.length_take, huLen, Nat.min_eq_left (show B.head ≤ q by omega),
      Nat.min_eq_right h.le] at he
    omega
  have htake := B.take_eq_of_head_eq hq hu (v := z ++ v) ⟨by simpa using hlen, hb⟩
    (by rwa [List.take_append_of_le_length hh])
  have h := congrArg (List.take z.length) htake
  simpa only [List.take_take, Nat.min_eq_left hzlen, List.take_append_length] using h

/-- Each persistent head gives a continuation with bounded transient
and period, and with arbitrarily many repetitions. -/
theorem exists_periodic_prefix (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) {w : List ι}
    (hwlen : w.length = B.head) (hw : IsPersistentPrefix A w) :
    ∃ u ρ : List ι, u.take B.head = w ∧ B.head ≤ u.length ∧ 0 < ρ.length ∧
      u.length + ρ.length ≤ B.head + Module.finrank F V ∧
      ∀ m : ℕ, IsPersistentPrefix A (u ++ repeatWord ρ m) := by
  have hh := B.head_lt
  have hq : B.head + 1 ≤ N + Module.finrank F V := by omega
  have hspan : Submodule.span F (Set.range A) ^ (N + Module.finrank F V - (B.head + 1)) = ⊤ :=
    submodule_pow_eq_top_of_le hN hfull (by omega)
  have hs := (steady_basicWords_iff_persistent hq hspan).1 B.steady_head
  have hset := heads_basicWords_eq (A := A) (q := N + Module.finrank F V)
    (g := B.head) (by omega) (submodule_pow_eq_top_of_le hN hfull (by omega))
  have hfinite := (finite_wordsAt_basicWords A (N + Module.finrank F V)).image (List.take B.head)
  change (heads {x | IsBasicWord (F := F) A x} (N + Module.finrank F V) B.head).Finite at hfinite
  rw [hset] at hfinite
  let : Finite (State {x | IsPersistentPrefix A x} B.head) := hfinite
  obtain ⟨u, ρ, hu, hhu, hρ, hr, hm⟩ := exists_periodic_continuation
    (factorClosed_persistentPrefixes hN hfull) hs
    (fun _ hx => IsPersistentPrefix.exists_persistent_snoc hx hN hfull)
    (⟨w, hwlen, hw⟩ : State {x | IsPersistentPrefix A x} B.head)
  exact ⟨u, ρ, hu, hhu, hρ, hr.trans (Nat.add_le_add_left (card_persistentPrefixes_le A _) _), hm⟩

end BasicPositions

end Wielandt
