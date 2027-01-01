/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.PatchRule

/-!
# Reading a grid on the complement of a small test

When horizontal clocks differ, a column is marked in just one word.
Intersect it with any marked row of the other word. When only
vertical clocks differ, use an unmarked blank column in the common
horizontal word. In each case there are more witnesses than tested
sites, even for a disconnected test.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

variable {b n r m q : ℕ}

namespace Clock

theorem separate {c d : Clock b n} (hne : c ≠ d) (hr : r < b) :
    (∃ x, (c.phase x).val = r ∧ (d.phase x).val ≠ r) ∨
    (∃ x, (d.phase x).val = r ∧ (c.phase x).val ≠ r) := by
  by_contra! h
  apply hne
  apply eq_of_zeros
  intro x
  have he : (c.phase (x + r)).val = r ↔ (d.phase (x + r)).val = r :=
    ⟨h.1 _, h.2 _⟩
  rw [c.visible x le_rfl hr, d.visible x le_rfl hr] at he
  simp only [Fin.ext_iff, Fin.val_zero]
  omega

theorem outside [NeZero n] (c : Clock b n) {R : Finset (Site n)}
    (hn : (b + 1) * R.card < n) (hr : r < b)
    (f : ZMod n → Site n) (hf : Function.Injective f) :
    ∃ x, (c.phase x).val = r ∧ f x ∉ R := by
  by_contra! h
  let embed (a : c.Start) : R :=
    ⟨f (c.atOffset a ⟨r, hr⟩), h _ (c.phase_atOffset a ⟨r, hr⟩)⟩
  have hi : Function.Injective embed := fun _ _ he ↦
    Subtype.ext (add_right_cancel (hf (congrArg Subtype.val he)))
  have he := Fintype.card_le_of_injective embed hi
  rw [Fintype.card_coe] at he
  exact (c.many_starts hn).not_ge he

end Clock

namespace Grid

variable {g h : Grid (period r m) n}

theorem guard (g : Grid (period r m) n) {v : Site n}
    (hv : (g.1.phase v.1).val ≤ r + 1 ∨ (g.2.phase v.2).val ≤ r + 1) :
    v ∉ Set.range g.layout := by
  rw [g.filler_iff]
  rintro ⟨p, he⟩
  have hx := congrArg (fun z ↦ z.1.val) he
  have hy := congrArg (fun z ↦ z.2.val) he
  simp only [patchPhase, slot, Fin.val_castSucc, read] at hx hy
  omega

/-- A basis-spin witness readable on the untested sites. -/
def Separated (hq : 2 ≤ q) (R : Finset (Site n)) (g h : Grid (period r m) n) : Prop :=
  ∃ v ∉ R, v ∉ Set.range g.layout ∧ v ∉ Set.range h.layout ∧
    record hq r (g.read v) ≠ record hq r (h.read v)

theorem Separated.symm {hq : 2 ≤ q} {R : Finset (Site n)}
    (e : Separated hq R g h) : Separated hq R h g := by
  obtain ⟨v, hv, he, hf, hd⟩ := e
  exact ⟨v, hv, hf, he, hd.symm⟩

variable [NeZero n] {R : Finset (Site n)}

private theorem horizontal (hq : 2 ≤ q) (hn : (period r m + 1) * R.card < n)
    (e : ∃ x, (g.1.phase x).val = r ∧ (h.1.phase x).val ≠ r) : Separated hq R g h := by
  obtain ⟨x, hg, hh⟩ := e
  obtain ⟨y, hy, hv⟩ := h.2.outside hn (r := r) (by unfold period; omega)
    (fun y ↦ (x, y)) (fun _ _ e ↦ congrArg Prod.snd e)
  refine ⟨(x, y), hv, g.guard (Or.inl (hg.trans_le (Nat.le_succ _))),
    h.guard (Or.inr (hy.trans_le (Nat.le_succ _))), ?_⟩
  simp [record, read, hg, hh, hy]

private theorem vertical (hq : 2 ≤ q) (hn : (period r m + 1) * R.card < n)
    (hx : g.1 = h.1)
    (e : ∃ y, (g.2.phase y).val = r ∧ (h.2.phase y).val ≠ r) : Separated hq R g h := by
  obtain ⟨y, hg, hh⟩ := e
  obtain ⟨x, he, hv⟩ := h.1.outside hn (r := r + 1) (by unfold period; omega)
    (fun x ↦ (x, y)) (fun _ _ e ↦ congrArg Prod.fst e)
  refine ⟨(x, y), hv, g.guard (Or.inr (hg.trans_le (Nat.le_succ _))),
    h.guard (Or.inl he.le), ?_⟩
  simp [record, read, hg, hh, hx, he]

/-- The required size depends on the cardinality, not the diameter of the test. -/
theorem separated (hq : 2 ≤ q) (hn : (period r m + 1) * R.card < n)
    (hne : g ≠ h) : Separated hq R g h := by
  have hr : r < period r m := by unfold period; omega
  by_cases hx : g.1 = h.1
  · have hy : g.2 ≠ h.2 := fun he ↦ hne (Prod.ext hx he)
    exact (Clock.separate hy hr).elim (vertical hq hn hx)
      fun e ↦ (vertical hq hn hx.symm e).symm
  · exact (Clock.separate hx hr).elim (horizontal hq hn)
      fun e ↦ (horizontal hq hn e).symm

end Grid

end TNLean.PEPS.Approximation.Periodic
