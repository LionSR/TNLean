/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.OnePatch

/-!
# Reading a labelled test from the two phases at its anchor

A test is any fixed set of distinct offsets in an `r × r` square.
Even when the square wraps around a torus seam, the absence of
visible data during the guard interval leaves at most one possible
copy. Its location and the filler letters are determined by the
starting phases.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

namespace Window

variable {W : Type} {q m r n : ℕ}

def axis [NeZero n] (hr : r ≤ n) (x : ZMod n) : Fin r ↪ ZMod n where
  toFun i := x + i.val
  inj' := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hr),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hr)] using congrArg ZMod.val (add_left_cancel h)

/-- Embed the finite offsets in the torus, allowing seams in either direction. -/
def atSite [NeZero n] (w : W ↪ Point r) (hr : r ≤ n) (v : Site n) : W ↪ Site n :=
  w.trans ((axis hr v.1).prodMap (axis hr v.2))

/-- Incidence with the patch predicted by the two initial readings. -/
def hit (w : W ↪ Point r) (z : Phase (period r m)) (i : W) (p : Point m) : Prop :=
  z.1.val + (w i).1.val = (slot r p.1).val ∧ z.2.val + (w i).2.val = (slot r p.2).val

def letter (hq : 2 ≤ q) (w : W ↪ Point r) (z : Phase (period r m)) (i : W) : Fin q :=
  if z.1.val + (w i).1.val ≠ r ∧ z.2.val + (w i).2.val = r then ⟨1, by omega⟩
  else ⟨0, by omega⟩

/-- One common matrix for every circumference and anchor with reading `z`. -/
noncomputable def state (hq : 2 ≤ q) (w : W ↪ Point r) (ψ : Ket (Point m) q)
    (z : Phase (period r m)) : Density W q :=
  Test.padded (hit w z) (letter hq w z) ψ

private theorem coordinate (c : Clock (period r m) n) (x : ZMod n) (i : Fin r)
    (a : c.Start) (p : Fin m) :
    x + i.val = c.atOffset a (slot r p) ↔
      a = c.base x ∧ (c.phase x).val + i.val = (slot r p).val := by
  constructor
  · intro he
    have hv := c.visible x (t := i.val) (p := (slot r p).val)
      (by unfold slot; simp only; omega) (slot r p).isLt
    have hp := hv.mp (by rw [he, c.phase_atOffset])
    exact ⟨Subtype.ext (add_right_cancel (he.symm.trans (c.align x hp).symm)), hp⟩
  · rintro ⟨rfl, hp⟩
    exact (c.align x hp).symm

variable [NeZero n] (w : W ↪ Point r) (hr : r ≤ n) (v : Site n) (g : Grid (period r m) n)

theorem locate (i : W) (a : g.Tile) (p : Point m) :
    atSite w hr v i = g.layout (a, p) ↔ a = g.anchor v ∧ hit w (g.read v) i p := by
  change (v.1 + (w i).1.val, v.2 + (w i).2.val) =
      (g.1.atOffset a.1 (slot r p.1), g.2.atOffset a.2 (slot r p.2)) ↔ _
  rw [Prod.mk.injEq, coordinate, coordinate, and_and_and_comm]
  exact and_congr ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ Prod.ext_iff.mp h⟩ Iff.rfl

theorem label (hq : 2 ≤ q) (i : W) :
    record hq r (g.read (atSite w hr v i)) = letter hq w (g.read v) i := by
  have hb : r < period r m := by unfold period; omega
  have hx := g.1.visible v.1 (w i).1.isLt.le hb
  have hy := g.2.visible v.2 (w i).2.isLt.le hb
  unfold record letter
  exact if_congr (and_congr (not_congr hx) hy) rfl rfl

/-- A single phase pair gives the entire marginal, for arbitrary observed offsets. -/
theorem marginal_branch [Fintype W] (hq : 2 ≤ q) (ψ : Ket (Point m) q) (hψ : ‖ψ‖ = 1) :
    marginal (atSite w hr v) (branchKet hq g ψ) = state hq w ψ (g.read v) :=
  Test.one_patch (locate w hr v g) (label w hr v g hq) ψ hψ

end Window

end TNLean.PEPS.Approximation.Periodic
