/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Ring windows and cuts

A cut outside a ring window gives ordinary integer coordinates on it.
A second window of the same length which contains an interior point
must reach at least one of any two positions bracketing that point.
In particular at most two points of a subset in a given window can
be isolated by any translates of the window.
-/

@[expose] public section

open Finset Fin.CommRing

namespace ManyBody

variable {N L : ℕ} [NeZero N] {a b y : Fin N} {l i r j : Fin L}

/-- Coordinates relative to an exterior point have no wrap inside the window. -/
theorem val_ringWindow_sub (hL : L ≤ N) (hy : ∀ k, ringWindow hL a k ≠ y) (i : Fin L) :
    (ringWindow hL a i - y).val = N - (y - a).val + i.val := by
  have hu : L ≤ (y - a).val := by
    by_contra! h
    obtain he := hy ⟨(y - a).val, h⟩
    rw [ringWindow_apply, show Fin.castLE hL ⟨(y - a).val, h⟩ = y - a from rfl,
      add_sub_cancel] at he
    exact he rfl
  rw [ringWindow_apply, show a + Fin.castLE hL i - y = Fin.castLE hL i - (y - a) by abel,
    Fin.val_sub, Fin.val_castLE, Nat.mod_eq_of_lt (by omega)]

private theorem shift_window (hL : L ≤ N) (h : ringWindow hL a i = ringWindow hL b j)
    (k p : Fin L) (he : j.val + k.val = i.val + p.val) :
    ringWindow hL a k = ringWindow hL b p := by
  have hv : Fin.castLE hL j + Fin.castLE hL k = Fin.castLE hL i + Fin.castLE hL p := by
    ext
    simp [Fin.val_add, he]
  rw [ringWindow_apply, ringWindow_apply]
  rw [ringWindow_apply, ringWindow_apply] at h
  exact add_right_cancel (calc
    a + Fin.castLE hL k + Fin.castLE hL i = a + Fin.castLE hL i + Fin.castLE hL k := by abel
    _ = b + Fin.castLE hL p + Fin.castLE hL i := by rw [h, add_assoc, hv]; abel)

/-- A window cannot isolate a point between two others already
covered by a window of the same length. -/
theorem ringWindow_bracket (hL : L ≤ N) (h : ringWindow hL a i = ringWindow hL b j)
    (hl : l ≤ i) (hr : i ≤ r) :
    (∃ k, ringWindow hL a l = ringWindow hL b k) ∨
    (∃ k, ringWindow hL a r = ringWindow hL b k) := by
  rcases le_total i.val j.val with ht | ht
  · exact Or.inl ⟨⟨j.val + l.val - i.val, by omega⟩, shift_window hL h _ _ (by simp; omega)⟩
  exact Or.inr ⟨⟨j.val + r.val - i.val, by omega⟩, shift_window hL h _ _ (by simp; omega)⟩

/-- Windows of fixed length covering a given point vary continuously
in the discrete offset. Every site in an intermediate window belongs
to one of the two extreme windows. -/
theorem ringWindow_between (hL : L ≤ N) {c : Fin N}
    (hl : ringWindow hL a i = ringWindow hL b l)
    (hr : ringWindow hL a i = ringWindow hL c r) (hu : l ≤ i) (hv : i ≤ r) (k : Fin L) :
    (∃ j, ringWindow hL a k = ringWindow hL b j) ∨
    (∃ j, ringWindow hL a k = ringWindow hL c j) := by
  rcases le_total i k with h | h
  · exact Or.inl ⟨⟨l.val + k.val - i.val, by omega⟩, shift_window hL hl _ _ (by simp; omega)⟩
  exact Or.inr ⟨⟨r.val + k.val - i.val, by omega⟩, shift_window hL hr _ _ (by simp; omega)⟩

/-- A site of a set isolated by some length-`L` window. -/
def WindowIsolated (hL : L ≤ N) (S : Finset (Fin N)) (x : Fin N) : Prop :=
  x ∈ S ∧ ∃ b : Fin N, ∃ j, ringWindow hL b j = x ∧
    ∀ k, ringWindow hL b k ∈ S → k = j

instance (hL : L ≤ N) (S : Finset (Fin N)) (x : Fin N) : Decidable (WindowIsolated hL S x) := by
  unfold WindowIsolated
  infer_instance

/-- Sharp bound on the number of isolated sites in any one window. -/
theorem card_windowIsolated_le_two (hL : L ≤ N) (S : Finset (Fin N)) (a : Fin N) :
    #{i | WindowIsolated hL S (ringWindow hL a i)} ≤ 2 := by
  let T := univ.filter (fun i ↦ ringWindow hL a i ∈ S)
  rcases T.eq_empty_or_nonempty with he | ht
  · have hs : univ.filter (fun i ↦ WindowIsolated hL S (ringWindow hL a i)) ⊆ T := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    exact (card_le_card hs).trans (by simp [he])
  refine (card_le_card (t := {T.min' ht, T.max' ht}) ?_).trans card_le_two
  intro i hi
  obtain ⟨hm, b, j, hj, hu⟩ := (mem_filter.mp hi).2
  have hi' : i ∈ T := mem_filter.mpr ⟨mem_univ _, hm⟩
  have h (k : Fin L) (hk : k ∈ T) (hp : ∃ p, ringWindow hL a k = ringWindow hL b p) :
      i = k := by
    obtain ⟨p, he⟩ := hp
    have he' := hu p (by rw [← he]; exact (mem_filter.mp hk).2)
    exact (ringWindow hL a).injective (by rw [he, he', hj])
  rw [mem_insert, mem_singleton]
  exact (ringWindow_bracket hL hj.symm (T.min'_le _ hi') (T.le_max' _ hi')).imp
    (h _ (T.min'_mem ht)) (h _ (T.max'_mem ht))

/-- Reorder the double sum over windows and offsets by the site
covered at that offset. -/
theorem sum_ringWindow_offsets {M : Type*} [AddCommMonoid M] (hL : L ≤ N)
    (f : Fin N → Fin L → M) :
    ∑ a, ∑ i, f (ringWindow hL a i) i = ∑ x, ∑ i, f x i := by
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ Equiv.sum_comp (Equiv.addRight (Fin.castLE hL i)) (f · i)

end ManyBody
