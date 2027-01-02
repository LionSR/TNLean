/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Clock

/-!
# Checking two periodic clocks with one site rule

Every bond stores both readings at its tail. A vertical step copies
the horizontal reading and advances the vertical one. A horizontal
step does the reverse. Consequently the valid edge labellings are in
bijection with pairs of cyclic words, with no residual multiplicity.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

abbrev Site (n : ℕ) := TorusVertex n n
abbrev Phase (b : ℕ) := Fin (b + 1) × Fin (b + 1)
abbrev Grid (b n : ℕ) := Clock b n × Clock b n

/-- Readings on the top and right outgoing edges, in that order. -/
abbrev Wiring (b n : ℕ) := Site n → Phase b × Phase b

variable {b n : ℕ}

/-- The same four-leg test is used at every site and every size. -/
def Legal (up right down left : Phase b) : Prop :=
  up = right ∧ down.1 = up.1 ∧ left.2 = up.2 ∧ Next left.1 up.1 ∧ Next down.2 up.2

instance (up right down left : Phase b) : Decidable (Legal up right down left) := by
  unfold Legal
  infer_instance

def ValidAt (a : Wiring b n) (v : Site n) : Prop :=
  Legal (a v).1 (a v).2 (a (v.1, v.2 - 1)).1 (a (v.1 - 1, v.2)).2

namespace Grid

def read (g : Grid b n) (v : Site n) : Phase b := (g.1.phase v.1, g.2.phase v.2)

def wire (g : Grid b n) : Wiring b n := fun v ↦ (g.read v, g.read v)

theorem valid (g : Grid b n) (v : Site n) : ValidAt g.wire v := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simpa [wire, read] using g.1.step (v.1 - 1)
  · simpa [wire, read] using g.2.step (v.2 - 1)

theorem injective : Function.Injective (wire (b := b) (n := n)) := by
  intro g h e
  refine Prod.ext (Clock.ext (funext fun x ↦ ?_)) (Clock.ext (funext fun y ↦ ?_))
  · exact congrArg (fun a : Wiring b n ↦ (a (x, 0)).1.1) e
  · exact congrArg (fun a : Wiring b n ↦ (a (0, y)).1.2) e

variable [NeZero n]

private theorem copied {α : Type} (f : ZMod n → α) (h : ∀ i, f (i - 1) = f i)
    (i : ZMod n) : f 0 = f i := by
  rw [← ZMod.natCast_zmod_val i]
  induction i.val with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← h (↑k + 1), add_sub_cancel_right, ih]

/-- Exact converse, including periodic boundary conditions. -/
theorem realize {a : Wiring b n} (ha : ∀ v, ValidAt a v) : a ∈ Set.range wire := by
  have right (v : Site n) : (a v).1 = (a v).2 := (ha v).1
  let c : Clock b n :=
    ⟨fun x ↦ (a (x, 0)).1.1, fun x ↦ by
      have he : Next (a (x + 1 - 1, 0)).2.1 (a (x + 1, 0)).1.1 :=
        (ha (x + 1, 0)).2.2.2.1
      rwa [add_sub_cancel_right, ← right] at he⟩
  let d : Clock b n :=
    ⟨fun y ↦ (a (0, y)).1.2, fun y ↦ by
      have he : Next (a (0, y + 1 - 1)).1.2 (a (0, y + 1)).1.2 :=
        (ha (0, y + 1)).2.2.2.2
      rwa [add_sub_cancel_right] at he⟩
  refine ⟨(c, d), funext fun v ↦ ?_⟩
  have ex : c.phase v.1 = (a v).1.1 :=
    copied (fun y ↦ (a (v.1, y)).1.1) (fun y ↦ (ha (v.1, y)).2.1) v.2
  have ey : d.phase v.2 = (a v).1.2 :=
    copied (fun x ↦ (a (x, v.2)).1.2) (fun x ↦ by
      rw [right (x - 1, v.2)]
      exact (ha (x, v.2)).2.2.1) v.1
  have e : read (c, d) v = (a v).1 := Prod.ext ex ey
  exact Prod.ext e (e.trans (right v))

/-- Use the local checks to replace the entire sum over clock bonds by
a sum over independent horizontal and vertical words. -/
theorem sum_wirings {R : Type*} [AddCommMonoid R] (f : Wiring b n → R)
    (hf : ∀ a v, ¬ValidAt a v → f a = 0) :
    ∑ a, f a = ∑ g : Grid b n, f g.wire := by
  refine (Fintype.sum_of_injective wire injective _ _ ?_ (fun _ ↦ rfl)).symm
  intro a ha
  by_contra he
  exact ha (realize fun v ↦ by_contra fun hv ↦ he (hf a v hv))

end Grid

end TNLean.PEPS.Approximation.Periodic
