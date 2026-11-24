/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card

/-!
# Deterministic positions in a language closed under factors

A position is deterministic at a given length if the prefix preceding it
determines the letter at that position. This property propagates to the
left and right inside longer words. Counting prefixes gives a deterministic
position whenever the number of available prefixes is sufficiently small.
-/

namespace Wielandt.WordLanguage

variable {ι : Type*} {L : Set (List ι)}

/-- A language is closed under contiguous factors. -/
def FactorClosed (L : Set (List ι)) : Prop :=
  ∀ u v w : List ι, u ++ v ++ w ∈ L → v ∈ L

theorem FactorClosed.take (hL : FactorClosed L) {w : List ι} (hw : w ∈ L) (n : ℕ) :
    w.take n ∈ L :=
  hL [] _ (w.drop n) (by simpa [List.take_append_drop] using hw)

theorem FactorClosed.drop (hL : FactorClosed L) {w : List ι} (hw : w ∈ L) (n : ℕ) :
    w.drop n ∈ L :=
  hL (w.take n) _ [] (by simpa [List.take_append_drop] using hw)

/-- The words in a language of a specified length. -/
def wordsAt (L : Set (List ι)) (q : ℕ) : Set (List ι) :=
  {w | w.length = q ∧ w ∈ L}

/-- The prefixes of length `p` of the words of length `q`. -/
def heads (L : Set (List ι)) (q p : ℕ) : Set (List ι) :=
  List.take p '' wordsAt L q

/-- At length `q`, the first `p` letters determine the next letter. -/
def Steady (L : Set (List ι)) (p q : ℕ) : Prop :=
  Set.InjOn (List.take p) (heads L q (p + 1))

theorem steady_iff {p q : ℕ} :
    Steady L p q ↔
      ∀ u ∈ wordsAt L q, ∀ v ∈ wordsAt L q,
        u.take p = v.take p → u.take (p + 1) = v.take (p + 1) := by
  constructor
  · intro hs u hu v hv h
    apply hs ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    simpa [List.take_take] using h
  · rintro hs _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    apply hs u hu v hv
    simpa [List.take_take] using h

theorem Steady.step_left (hL : FactorClosed L) {p q : ℕ} (hs : Steady L p q)
    (hpq : p < q) : Steady L p (q + 1) := by
  apply steady_iff.mpr
  rintro u ⟨hu, huL⟩ v ⟨hv, hvL⟩ huv
  have h := steady_iff.mp hs (u.take q) ⟨by simp [hu], hL.take huL q⟩
    (v.take q) ⟨by simp [hv], hL.take hvL q⟩
  simp only [List.take_take, Nat.min_eq_left hpq.le, Nat.min_eq_left (Nat.succ_le_of_lt hpq)] at h
  exact h huv

theorem Steady.step_right (hL : FactorClosed L) {p q : ℕ} (hs : Steady L p q)
    (_hpq : p < q) : Steady L (p + 1) (q + 1) := by
  apply steady_iff.mpr
  rintro u ⟨hu, huL⟩ v ⟨hv, hvL⟩ huv
  have h := steady_iff.mp hs (u.drop 1) ⟨by simp [hu], hL.drop huL 1⟩
    (v.drop 1) ⟨by simp [hv], hL.drop hvL 1⟩
  have htail : (u.drop 1).take p = (v.drop 1).take p := by
    simpa [List.drop_take] using congrArg (List.drop 1) huv
  have hhead : u.take 1 = v.take 1 := by
    simpa [List.take_take] using congrArg (List.take 1) huv
  have hext := h htail
  rw [show p + 1 + 1 = 1 + (p + 1) by omega, List.take_add (l := u) (i := 1),
    List.take_add (l := v) (i := 1), hhead, hext]

theorem Steady.shift (hL : FactorClosed L) {p q : ℕ} (hs : Steady L p q) (hpq : p < q)
    (a : ℕ) : Steady L (p + a) (q + a) := by
  induction a with
  | zero => simpa using hs
  | succ a ih => exact ih.step_right hL (by omega)

theorem Steady.of_length_le (hL : FactorClosed L) {p q q' : ℕ} (hs : Steady L p q)
    (hpq : p < q) (hqq : q ≤ q') : Steady L p q' := by
  induction q', hqq using Nat.le_induction with
  | base => exact hs
  | succ _ _ ih => exact ih.step_left hL (by omega)

theorem Steady.propagate (hL : FactorClosed L) {p q p' q' : ℕ} (hs : Steady L p q)
    (hpq : p < q) (hp : p ≤ p') (hq : q + p' ≤ q' + p) : Steady L p' q' := by
  have h := (hs.shift hL hpq (p' - p)).of_length_le hL (by omega) (q' := q') (by omega)
  simpa [show p + (p' - p) = p' by omega] using h

theorem take_eq_of_steady_interval {p r q : ℕ} {u v : List ι}
    (hu : u ∈ wordsAt L q) (hv : v ∈ wordsAt L q) (hp : p ≤ r)
    (hs : ∀ i, p ≤ i → i < r → Steady L i q) (h : u.take p = v.take p) :
    u.take r = v.take r := by
  induction r, hp using Nat.le_induction with
  | base => exact h
  | succ r hpr ih =>
    exact steady_iff.mp (hs r hpr (by omega)) u hu v hv (ih fun i hi hir => hs i hi (by omega))

private theorem take_image_heads {p q : ℕ} :
    List.take p '' heads L q (p + 1) = heads L q p := by
  rw [heads, Set.image_image]
  simp [heads, List.take_take]

/-- A non-deterministic position strictly increases the number of prefixes. -/
theorem ncard_heads_lt_of_not_steady {p q : ℕ} (hfin : (wordsAt L q).Finite)
    (h : ¬ Steady L p q) : (heads L q p).ncard < (heads L q (p + 1)).ncard := by
  have hf : (heads L q (p + 1)).Finite := hfin.image _
  apply lt_of_le_of_ne
  · simpa only [take_image_heads] using Set.ncard_image_le (f := List.take p) hf
  · intro heq
    apply h
    apply Set.injOn_of_ncard_image_eq _ hf
    simpa only [take_image_heads] using heq

/-- If the length-`p` prefixes number at most `p`, some one of the first
`p` positions is deterministic. -/
theorem exists_steady_of_ncard_heads_le {p q : ℕ} (hfin : (wordsAt L q).Finite)
    (hpos : 0 < p) (hc : (heads L q p).ncard ≤ p) : ∃ i < p, Steady L i q := by
  by_contra! hn
  have hlt := ncard_heads_lt_of_not_steady hfin (hn 0 hpos)
  have hne : (wordsAt L q).Nonempty := by
    by_contra! h
    simp [heads, h] at hlt
  have hzero : 0 < (heads L q 0).ncard :=
    Set.ncard_pos (hfin.image _) |>.mpr (hne.image _)
  have hinc (k : ℕ) (hk : k ≤ p) : k < (heads L q k).ncard := by
    induction k with
    | zero => exact hzero
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := ncard_heads_lt_of_not_steady hfin (hn k (by omega))
      omega
  exact (not_lt_of_ge hc) (hinc p le_rfl)

end Wielandt.WordLanguage
