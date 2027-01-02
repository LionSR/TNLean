/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

/-!
# A coordinate system with optional extra lines

A clock has b regular phases and one optional extra phase. Every
regular point is specified uniquely by a zero and an offset. The
clock itself is determined by its zero set. No origin on the torus
is distinguished.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

variable {b n : ℕ}

/-- Increment, or reset after the last regular or extra phase. -/
def Next (i j : Fin (b + 1)) : Prop :=
  i.val + 1 = j.val ∨ (b ≤ i.val + 1 ∧ j = 0)

instance (i j : Fin (b + 1)) : Decidable (Next i j) := by
  unfold Next
  infer_instance

/-- A periodic clock of circumference `n` and regular period `b`. -/
@[ext] structure Clock (b n : ℕ) where
  phase : ZMod n → Fin (b + 1)
  step : ∀ x, Next (phase x) (phase (x + 1))

namespace Clock

noncomputable instance [NeZero n] : Fintype (Clock b n) :=
  Fintype.ofInjective phase (fun _ _ h ↦ Clock.ext h)

instance [NeZero n] : DecidableEq (Clock b n) :=
  fun x y ↦ decidable_of_iff (x.phase = y.phase) ⟨Clock.ext, congrArg phase⟩

/-- A start of an interval. -/
abbrev Start (c : Clock b n) := {x : ZMod n // c.phase x = 0}

/-- The domain in one interval at a regular offset. -/
def atOffset (c : Clock b n) (a : c.Start) (i : Fin b) : ZMod n :=
  a.val + (i.val : ZMod n)

theorem next_regular (c : Clock b n) {x : ZMod n} (h : (c.phase x).val + 1 < b) :
    (c.phase (x + 1)).val = (c.phase x).val + 1 :=
  ((c.step x).resolve_right fun e ↦ h.not_ge e.1).symm

theorem previous (c : Clock b n) {x : ZMod n} (h : 0 < (c.phase x).val) :
    (c.phase (x - 1)).val + 1 = (c.phase x).val := by
  have he := c.step (x - 1)
  rw [sub_add_cancel] at he
  exact he.resolve_right fun e ↦ by rw [e.2] at h; exact (lt_irrefl _ h)

theorem advance (c : Clock b n) (x : ZMod n) (i : ℕ) (h : (c.phase x).val + i < b) :
    (c.phase (x + i)).val = (c.phase x).val + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi := ih (by omega)
    rw [Nat.cast_succ, ← add_assoc, c.next_regular (by omega), hi]
    omega

@[simp]
theorem phase_atOffset (c : Clock b n) (a : c.Start) (i : Fin b) :
    (c.phase (c.atOffset a i)).val = i.val := by
  simpa only [atOffset, a.property, Fin.val_zero, zero_add] using
    c.advance a.val i.val (by simp [a.property])

theorem rewind (c : Clock b n) (x : ZMod n) :
    c.phase (x - ((c.phase x).val : ZMod n)) = 0 := by
  generalize he : (c.phase x).val = i
  induction i generalizing x with
  | zero => simpa using Fin.ext he
  | succ i ih =>
    have hp : (c.phase (x - 1)).val = i := by
      have := c.previous (x := x) (by omega)
      omega
    rw [Nat.cast_succ, add_comm (i : ZMod n), ← sub_sub]
    exact ih _ hp

/-- The zero set suffices to read every regular phase. -/
theorem regular_eq {c d : Clock b n} (h : ∀ x, c.phase x = 0 → d.phase x = 0)
    (x : ZMod n) (hx : (c.phase x).val < b) : d.phase x = c.phase x := by
  let a : d.Start := ⟨_, h _ (c.rewind x)⟩
  have he := d.phase_atOffset a ⟨_, hx⟩
  exact Fin.ext (by simpa [atOffset, a] using he)

theorem eq_of_zeros {c d : Clock b n} (h : ∀ x, c.phase x = 0 ↔ d.phase x = 0) :
    c = d := by
  ext x
  by_cases hx : (c.phase x).val < b
  · rw [regular_eq (fun x ↦ (h x).mp) x hx]
  by_cases hy : (d.phase x).val < b
  · rw [regular_eq (fun x ↦ (h x).mpr) x hy]
  omega

theorem injective_offset (c : Clock b n) :
    Function.Injective (fun p : c.Start × Fin b ↦ c.atOffset p.1 p.2) := by
  rintro ⟨a, i⟩ ⟨d, j⟩ he
  change c.atOffset a i = c.atOffset d j at he
  have hij : i = j := Fin.ext (by rw [← c.phase_atOffset a, he, c.phase_atOffset])
  subst j
  exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl

end Clock

end TNLean.PEPS.Approximation.Periodic
