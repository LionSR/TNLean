/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Slabs

/-!
# Numbering a partition of the vertical axis

Given a list of widths, number the cells consecutively. At the two
physical ends zero widths are allowed. Every site is in a unique cell,
and every cell has at most three neighbours counting itself.
-/

@[expose] public section

open Finset ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires.Slabs

variable {L n r z t : ℕ}

private theorem run (f : ℕ → ℕ) (i k : ℕ) (h : i + k ≤ n) :
    Consecutive (fun c : Fin n ↦ f c.val) (fun c ↦ f (c.val + 1)) (f i) (f (i + k))
      (((List.finRange n).drop i).take k) := by
  induction k generalizing i with
  | zero => rw [List.take_zero, Nat.add_zero]; exact .nil _
  | succ k ih =>
    have hi : i < (List.finRange n).length := by rw [List.length_finRange]; omega
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.getElem_finRange,
      show i + (k + 1) = i + 1 + k by omega]
    exact Consecutive.cons (lo := fun c : Fin n ↦ f c.val) (hi := fun c ↦ f (c.val + 1))
      (c := ⟨i, by omega⟩) (ih (i + 1) (by omega))

private def around (i : Fin n) : Finset (Fin n) :=
  univ.filter fun k ↦ k.val ≤ i.val + 1 ∧ i.val ≤ k.val + 1

private theorem around_card (i : Fin n) : (around i).card ≤ 3 := by
  refine le_trans (card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn))
    (card_le_three (a := i.val - 1) (b := i.val) (c := i.val + 1))
  intro x hx
  obtain ⟨hl, hr⟩ := (mem_filter.mp hx).2
  simp only [SetLike.mem_coe, mem_insert, mem_singleton]
  omega

private theorem around_chain (n : ℕ) :
    (List.finRange n).IsChain fun c e ↦ e ∈ around c ∧ c ∈ around e := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp only [List.getElem_finRange, around, mem_filter, mem_univ, true_and, Fin.val_cast]
  omega

private theorem locate (f : ℕ → ℕ) (h0 : f 0 = 0) (hn : f n = L) (hm : Monotone f)
    (x : Fin L) :
    ∃ c : Fin n, ∀ e : Fin n, x ∈ interval L (f e.val) (f (e.val + 1)) ↔ c = e := by
  have hex : ∃ k, x.val < f k := ⟨n, hn.symm ▸ x.isLt⟩
  let k := Nat.find hex
  have hk : x.val < f k := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex (by rw [hn]; exact x.isLt)
  have hk0 : k ≠ 0 := by intro h; rw [h, h0] at hk; omega
  refine ⟨⟨k - 1, by omega⟩, fun e ↦ ?_⟩
  rw [mem_interval, Fin.ext_iff]
  dsimp only
  constructor
  · rintro ⟨h, h'⟩
    have hu : k ≤ e.val + 1 := Nat.find_min' hex h'
    have hl : ¬k ≤ e.val := fun he ↦ hk.not_ge ((hm he).trans h)
    omega
  · intro he
    have hpred : e.val < k := by omega
    rw [show e.val + 1 = k by omega]
    exact ⟨le_of_not_gt (Nat.find_min hex hpred), hk⟩

private theorem of_heights (f : ℕ → ℕ) (h0 : f 0 = 0) (hn : f n = L) (hm : Monotone f)
    (hr : 0 < r) (hrz : r ≤ z) (hz : z < n)
    (hwidth : ∀ i < n, f (i + 1) - f i ≤ 2 * (t + 1))
    (hlen : ∀ i < n, f i + t + 1 ≤ f (i + 1) ∨ f i = 0 ∨ f (i + 1) = L) :
    ∃ o : Slabs (Fin n) L t, o.b = f r ∧ o.d = f z := by
  let xs := List.finRange n
  let before := xs.take (r - 1)
  let middle := (xs.drop r).take (z - r)
  let after := xs.drop (z + 1)
  let lower : Fin n := ⟨r - 1, by omega⟩
  let upper : Fin n := ⟨z, hz⟩
  have h₁ : before ++ [lower] = xs.take r := by
    have h : r - 1 < (List.finRange n).length := by rw [List.length_finRange]; omega
    have he := List.take_succ_eq_append_getElem h
    rw [Nat.sub_add_cancel hr, List.getElem_finRange] at he
    exact he.symm
  have h₂ : before ++ [lower] ++ middle = xs.take z := by
    rw [h₁]
    exact (List.take_add (l := xs) (i := r) (j := z - r)).symm.trans
      (by rw [Nat.add_sub_of_le hrz])
  have h₃ : upper :: after = xs.drop z := by
    have h : z < (List.finRange n).length := by rwa [List.length_finRange]
    have he := List.drop_eq_getElem_cons h
    rw [List.getElem_finRange] at he
    exact he.symm
  have hall : before ++ [lower] ++ middle ++ [upper] ++ after = xs := by
    rw [h₂, List.append_assoc, List.singleton_append, h₃, List.take_append_drop]
  choose owner ho using locate f h0 hn hm
  let o : Slabs (Fin n) L t :=
    { lo := fun i ↦ f i.val
      hi := fun i ↦ f (i.val + 1)
      ordered := fun _ ↦ hm (Nat.le_succ _)
      length := fun i ↦ hlen _ i.isLt
      width := fun i ↦ hwidth _ i.isLt
      b := f r
      d := f z
      before := before
      lower := lower
      middle := middle
      upper := upper
      after := after
      first := by
        rw [h₁]
        simpa only [h0, Nat.zero_add, List.drop_zero] using run (n := n) f 0 r (by omega)
      second := by
        simpa only [Nat.add_sub_of_le hrz] using run (n := n) f r (z - r) (by omega)
      last := by
        rw [h₃]
        have he := run (n := n) f z (n - z) (by omega)
        rw [Nat.add_sub_of_le hz.le, hn, List.take_of_length_le
          (by rw [List.length_drop, List.length_finRange])] at he
        exact he
      once := by rw [hall]; exact List.count_finRange
      owner := owner
      owns := fun e i ↦ ho i e
      adj := around
      self := by intro c; simp [around]
      degree := around_card
      neighbours := by rw [hall]; exact around_chain _ }
  exact ⟨o, rfl, rfl⟩

/-- Partial sums of a list of widths give the desired slab boundaries. -/
theorem of_widths (l : List ℕ) (hl : l.sum = L) (hr : 0 < r) (hrz : r ≤ z)
    (hz : z < l.length) (hw : ∀ i : Fin l.length, l.get i ≤ 2 * (t + 1))
    (hd : ∀ i : Fin l.length, t + 1 ≤ l.get i ∨ i.val = 0 ∨ i.val + 1 = l.length) :
    ∃ o : Slabs (Fin l.length) L t, o.b = (l.take r).sum ∧ o.d = (l.take z).sum := by
  let f (i : ℕ) := (l.take i).sum
  have h0 : f 0 = 0 := by simp [f]
  have hn : f l.length = L := by simp [f, hl]
  have hm : Monotone f := monotone_nat_of_le_succ fun i ↦ by
    unfold f
    rw [List.take_add_one, List.sum_append]
    exact Nat.le_add_right _ _
  have he (i) (hi : i < l.length) : f (i + 1) = f i + l.get ⟨i, hi⟩ := by
    unfold f
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
    rfl
  refine of_heights f h0 hn hm hr hrz hz ?_ ?_
  · intro i hi
    rw [he i hi, Nat.add_sub_cancel_left]
    exact hw _
  · intro i hi
    rcases hd ⟨i, hi⟩ with h | h | h
    · exact Or.inl (by rw [he i hi]; omega)
    · exact Or.inr (Or.inl (by rwa [show i = 0 from h]))
    · exact Or.inr (Or.inr (by rwa [show i + 1 = l.length from h]))

end TNLean.MPS.AreaLaw.FilteredWires.Slabs
