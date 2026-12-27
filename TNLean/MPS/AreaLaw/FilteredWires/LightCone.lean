/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Expansion

/-!
# Removing clean sweeps from the gate expansion

After recombination, the two ordered lists differ only by insertions of a
sweep into empty intervals. On each such interval its left factor fixes
the incoming bra, and its right factor fixes the physical suffix. These
are vector equalities, valid also when the words contain pins.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The first list contains the inserted sweeps. The second contains the
physical identities. The vector parameter is the incoming bra. -/
inductive Sweeps (Ω : E) : E → List (E →L[ℂ] E) → List (E →L[ℂ] E) → Prop
  | nil (u : E) : Sweeps Ω u [] []
  | keep {u : E} {X : E →L[ℂ] E} {l r : List (E →L[ℂ] E)}
      (h : Sweeps Ω (adjoint X u) l r) : Sweeps Ω u (X :: l) (X :: r)
  | insert {u : E} {L R : E →L[ℂ] E} {l r : List (E →L[ℂ] E)}
      (hl : adjoint L u = u) (hr : R (r.prod Ω) = r.prod Ω)
      (h : Sweeps Ω (adjoint (L * R) u) l r) :
      Sweeps Ω u (L * R :: l) (1 :: r)

/-- Check a light-cone condition by commuting the two factors past
representatives of the exterior rays. -/
theorem Sweeps.of_commute {Ω u : E} {L R X Y : E →L[ℂ] E} {l r : List (E →L[ℂ] E)}
    (hl : adjoint L Ω = Ω) (hr : R Ω = Ω)
    (hx : X Ω = u) (hy : Y Ω = r.prod Ω)
    (hL : Commute (adjoint L) X) (hR : Commute R Y)
    (h : Sweeps Ω (adjoint (L * R) u) l r) : Sweeps Ω u (L * R :: l) (1 :: r) := by
  refine .insert ?_ ?_ h
  · rw [← hx, ← mul_apply_eq_comp, hL.eq, mul_apply_eq_comp, hl]
  · rw [← hy, ← mul_apply_eq_comp, hR.eq, mul_apply_eq_comp, hr]

theorem Sweeps.inner_eq {Ω u : E} {l r : List (E →L[ℂ] E)} (h : Sweeps Ω u l r) :
    ⟪u, l.prod Ω⟫_ℂ = ⟪u, r.prod Ω⟫_ℂ := by
  induction h with
  | nil => rfl
  | keep _ ih =>
    rw [List.prod_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ← adjoint_inner_left, ih, adjoint_inner_left]
  | insert hl hr _ ih =>
    rw [List.prod_cons, List.prod_cons, one_mul, mul_apply_eq_comp, ← adjoint_inner_left,
      ih, adjoint_inner_left, mul_apply_eq_comp, hr, ← adjoint_inner_left, hl]

namespace Wire

variable {w : Wire V E}

/-- The physical sector is obtained by projecting the exterior rays of
the original wire, before the filter is applied. -/
def sector (i : w.Labels) : E := i.left.near (i.right.near w.Ω)

@[simp]
theorem sector_free (w : Wire V E) : sector w.free = w.Ω := rfl

/-- The ordered physical operator for one wire in a product term. -/
def physical (w : Wire V E) (f : Block V E → E →L[ℂ] E) :=
  (w.blocks.map f).prod

/-- Disjointness conditions for the two exterior physical projections,
together with the ordered sweep insertions on the empty cells. -/
structure Supports (i : w.Labels) (D f : Block V E → E →L[ℂ] E) : Prop where
  sweeps : Sweeps w.Ω w.Ω ((slots i).map (Sum.elim D id)) ((slots i).map (Sum.elim f id))
  left : Commute (adjoint ((w.before ++ [w.lower]).map f).prod) i.left.far
  right : Commute ((w.upper :: w.after).map f).prod i.right.far
  left_right : Commute ((w.before ++ [w.lower]).map f).prod i.right.near
  right_left : Commute ((w.upper :: w.after).map f).prod i.left.near
  middle_left : Commute (w.middle.map f).prod i.left.near
  middle_right : Commute (w.middle.map f).prod i.right.near
  ends : Commute i.left.near i.right.near

/-- The pin identity for an entire product term, with all clean sweeps
removed. The exterior labels may have zero probability. -/
theorem evaluate_eq_physical {i : w.Labels} {D f : Block V E → E →L[ℂ] E}
    (h : Supports i D f) :
    evaluate i D = ⟪sector i, w.physical f (sector i)⟫_ℂ := by
  have he : evaluate i D = evaluate i f := h.sweeps.inner_eq
  rw [he, evaluate_eq, Pin.sandwich _ _ h.left h.right h.left_right h.right_left
    h.middle_left h.middle_right h.ends]
  simp [physical, blocks, sector, mul_apply_eq_comp]

end Wire

end TNLean.MPS.AreaLaw.FilteredWires

end
