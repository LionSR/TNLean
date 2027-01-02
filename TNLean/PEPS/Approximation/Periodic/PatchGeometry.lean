/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Layout
public import QICLean.ManyBody.Sites.Lattice.Square

/-!
# Placing the patch and the physical records

An interval starts with a guard of width `r`, a marker and a blank
line, followed by the patch. An optional final blank lets the word
close on a circumference not divisible by the regular period.
The guard keeps a test of width `r` from seeing the next patch.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

abbrev Point (m : ℕ) := ManyBody.SquareLatticeVertex m m

/-- Regular period, with `r` guard lines and two record lines. -/
def period (r m : ℕ) := r + 2 + m

theorem period_pos (r m : ℕ) : 0 < period r m := by unfold period; omega

variable {b n r m : ℕ}

namespace Clock

/-- The interval containing a coordinate (including an extra line). -/
def base (c : Clock b n) (x : ZMod n) : c.Start :=
  ⟨x - ((c.phase x).val : ZMod n), c.rewind x⟩

theorem align (c : Clock b n) (x : ZMod n) {i : Fin b} {t : ℕ}
    (h : (c.phase x).val + t = i.val) : c.atOffset (c.base x) i = x + t := by
  unfold atOffset base
  simp only [← h, Nat.cast_add, ← add_assoc, sub_add_cancel]

/-- A visible phase at an offset no larger than that phase cannot have
followed a reset strictly after the anchor. -/
theorem visible (c : Clock b n) (x : ZMod n) {p t : ℕ} (ht : t ≤ p) (hp : p < b) :
    (c.phase (x + t)).val = p ↔ (c.phase x).val + t = p := by
  refine ⟨fun hv ↦ ?_, fun he ↦ (c.advance x t (by omega)).trans he⟩
  induction t generalizing p with
  | zero => simpa using hv
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc] at hv
    have he := c.previous (x := x + i + 1) (by omega)
    rw [add_sub_cancel_right, hv] at he
    have := ih (p := p - 1) (by omega) (by omega) (by omega)
    omega

end Clock

/-- Reading associated to one patch coordinate. -/
def slot (r : ℕ) (i : Fin m) : Fin (period r m) :=
  ⟨r + 2 + i.val, by unfold period; omega⟩

theorem slot_injective : Function.Injective (slot (m := m) r) :=
  fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def patchPhase (r : ℕ) (p : Point m) : Phase (period r m) :=
  ((slot r p.1).castSucc, (slot r p.2).castSucc)

theorem patchPhase_injective : Function.Injective (patchPhase (m := m) r) := by
  intro p u h
  exact Prod.ext (slot_injective (Fin.castSucc_injective _ (congrArg Prod.fst h)))
    (slot_injective (Fin.castSucc_injective _ (congrArg Prod.snd h)))

/-- Columns take precedence. A 1 is placed on a marked row off the marked
column. All other sites outside patches carry 0. -/
def record {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (p : Phase b) : Fin q :=
  if p.1.val ≠ r ∧ p.2.val = r then ⟨1, by omega⟩ else ⟨0, by omega⟩

namespace Grid

abbrev Tile (g : Grid b n) := g.1.Start × g.2.Start

def anchor (g : Grid b n) (v : Site n) : g.Tile := (g.1.base v.1, g.2.base v.2)

variable (g : Grid (period r m) n)

/-- The physical sites of the copies, with injectivity certifying disjointness. -/
def layout : Layout (Site n) g.Tile (Point m) where
  toFun a := (g.1.atOffset a.1.1 (slot r a.2.1), g.2.atOffset a.1.2 (slot r a.2.2))
  inj' := by
    rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ ⟨⟨c, d⟩, ⟨k, l⟩⟩ he
    have hx := g.1.injective_offset (a₁ := (a, slot r i)) (a₂ := (c, slot r k))
      (congrArg Prod.fst he)
    have hy := g.2.injective_offset (a₁ := (b, slot r j)) (a₂ := (d, slot r l))
      (congrArg Prod.snd he)
    have ⟨hac, hik⟩ := Prod.mk.inj hx
    have ⟨hbd, hjl⟩ := Prod.mk.inj hy
    exact Prod.ext (Prod.ext hac hbd) (Prod.ext (slot_injective hik) (slot_injective hjl))

@[simp]
theorem read_layout (a : g.Tile) (p : Point m) :
    g.read (g.layout (a, p)) = patchPhase r p :=
  Prod.ext (Fin.ext (g.1.phase_atOffset _ _)) (Fin.ext (g.2.phase_atOffset _ _))

theorem locate {v : Site n} {p : Point m} (h : g.read v = patchPhase r p) :
    g.layout (g.anchor v, p) = v := by
  have hx : (g.1.phase v.1).val = (slot r p.1).val := congrArg (fun z ↦ z.1.val) h
  have hy : (g.2.phase v.2).val = (slot r p.2).val := congrArg (fun z ↦ z.2.val) h
  exact Prod.ext ((g.1.align v.1 (t := 0) hx).trans (by simp))
    ((g.2.align v.2 (t := 0) hy).trans (by simp))

theorem filler_iff (v : Site n) :
    v ∉ Set.range g.layout ↔ g.read v ∉ Set.range (patchPhase (m := m) r) := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨a, p⟩, rfl⟩
    exact ⟨p, (g.read_layout a p).symm⟩
  · rintro ⟨p, h⟩
    exact ⟨_, g.locate h.symm⟩

end Grid

end TNLean.PEPS.Approximation.Periodic
