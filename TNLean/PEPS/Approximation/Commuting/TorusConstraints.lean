/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderStabilization
public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph

/-!
# Rectangular tori as cylinders in either direction

Use the same local matrix on all translates of a square. Holding one period
fixed turns this into a family of cylinder tests. Interchanging the axes
transports the tests, their joint projection, and expectations of observables.
This keeps the one-dimensional coordinate work out of the two-dimensional argument.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.CommutingTorus

variable {m n r d : ℕ} [NeZero m] [NeZero n]
    {α : Type*} [Fintype α] [DecidableEq α]

/-- Anchor an offset square on a periodic rectangle. -/
def window (hm : r ≤ m) (hn : r ≤ n) (x : TorusVertex m n) :
    Fin r × Fin r ↪ TorusVertex m n :=
  (arc hm x.1).prodMap (arc hn x.2)

omit [NeZero m] [NeZero n] in
theorem window_apply (hm : r ≤ m) (hn : r ≤ n) (x : TorusVertex m n) (a : Fin r × Fin r) :
    window hm hn x a = x + ((a.1.val : ZMod m), (a.2.val : ZMod n)) := rfl

/-- All translates of one test on a torus. -/
noncomputable def translates (hm : r ≤ m) (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (x : TorusVertex m n) :
    Matrix (TorusVertex m n → α) (TorusVertex m n → α) ℂ :=
  placeAlong (X := fun _ ↦ α) (window hm hn x) P

/-- The vertical translates in one strip, with the transverse sites restored. -/
noncomputable def stripTests (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (y : ZMod n) :
    Matrix (Fin r × ZMod n → α) (Fin r × ZMod n → α) ℂ :=
  placeAlong (X := fun _ ↦ α) ((Function.Embedding.refl _).prodMap (arc hn y)) P

variable {P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}
    {hm : r ≤ m} {hn : r ≤ n}

omit [Fintype α] in
theorem translates_eq_ring (hm : r ≤ m) (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) :
    translates hm hn P = ringTests hm (stripTests hn P) := by
  funext x
  rw [translates, ringTests, stripTests, placeAlong_placeAlong]
  rfl

section Swap

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Interchange the two coordinates of all sites of a matrix. -/
noncomputable def swapAxes (A : Matrix (X × Y → α) (X × Y → α) ℂ) :
    Matrix (Y × X → α) (Y × X → α) ℂ :=
  placeAlong (X := fun _ ↦ α) (Equiv.prodComm X Y).toEmbedding A

omit [Fintype α] in
theorem swapAxes_swapAxes (A : Matrix (X × Y → α) (X × Y → α) ℂ) :
    swapAxes (swapAxes A) = A := by
  rw [swapAxes, swapAxes, placeAlong_placeAlong]
  exact placeAlong_refl (X := fun _ ↦ α) A

theorem trace_swapAxes_mul (A C : Matrix (X × Y → α) (X × Y → α) ℂ) :
    trace (swapAxes A * swapAxes C) = trace (A * C) := by
  rw [swapAxes, swapAxes, ← placeAlong_mul, placeAlong_equiv, reindex_apply,
    trace_submatrix_equiv]

end Swap

omit [Fintype α] in
theorem swapAxes_translates (hm : r ≤ m) (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (x : TorusVertex m n) :
    swapAxes (translates hm hn P x) = translates hn hm (swapAxes P) x.swap := by
  rw [translates, swapAxes, translates, swapAxes, placeAlong_placeAlong, placeAlong_placeAlong]
  rfl

theorem Compatible.swapAxes (h : Compatible (translates hm hn P)) :
    Compatible (translates hn hm (swapAxes P)) := by
  have h' := h.place (Equiv.prodComm _ _).toEmbedding
  constructor
  · intro i
    rw [← show i.swap.swap = i from rfl, ← swapAxes_translates]
    exact h'.proj i.swap
  · intro i j
    rw [← show i.swap.swap = i from rfl, ← show j.swap.swap = j from rfl,
      ← swapAxes_translates, ← swapAxes_translates]
    exact h'.comm i.swap j.swap

theorem swapAxes_joint (h : Compatible (translates hm hn P)) :
    swapAxes (joint (translates hm hn P)) = joint (translates hn hm (swapAxes P)) := by
  rw [swapAxes, ← joint_place]
  apply (h.place _).joint_eq h.swapAxes
  · exact fun i ↦ ⟨i.swap, swapAxes_translates hm hn P i⟩
  · exact fun j ↦ ⟨j.swap, (swapAxes_translates hm hn P j.swap).symm⟩

theorem rank_swapAxes_joint (h : Compatible (translates hm hn P)) :
    (joint (translates hn hm (swapAxes P))).rank = (joint (translates hm hn P)).rank := by
  rw [← swapAxes_joint h, swapAxes, placeAlong_equiv, rank_reindex]

/-- A rectangular expectation needs no choice of phase of a joint eigenvector. -/
noncomputable def expectation (hm : r ≤ m) (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (hd : d ≤ m) (hd' : d ≤ n)
    (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ) : ℂ :=
  trace (joint (translates hm hn P) * translates hd hd' A 0)

theorem expectation_swapAxes (h : Compatible (translates hm hn P)) (hd : d ≤ m) (hd' : d ≤ n)
    (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ) :
    expectation hn hm (swapAxes P) hd' hd (swapAxes A) = expectation hm hn P hd hd' A := by
  unfold expectation
  rw [← trace_swapAxes_mul (joint (translates hm hn P)), swapAxes_joint h, swapAxes_translates]
  rfl

end TNLean.PEPS.CommutingTorus
