/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Square
public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.Tactic.Abel

/-!
# Open planar dual-lattice paths, crossings, and unconditional homotopy

On the finite open `(W + 1) × (H + 1)` square lattice `Fin (W + 1) × Fin (H + 1)`,
the interior plaquettes are indexed by their lower-left primal vertex
`SquarePlaquette W H := Fin W × Fin H`. Each oriented dual step between adjacent
plaquettes crosses one internal horizontal or vertical bond of the open square
lattice, matching the orientation convention of `TorusDualPath` without periodic
wraparound:

* `east` from `(x, y)` to `(x + 1, y)` crosses the downward vertical bond at
  `(x + 1, y)` with sign `+1`;
* `north` from `(x, y)` to `(x, y + 1)` crosses the rightward horizontal bond at
  `(x, y + 1)` with sign `+1`;
* `west` and `south` are their reverses with sign `-1`.

Unlike the closed torus, the finite planar rectangle is simply connected: any two
dual paths `p, q : SquareDualPath W H a b` with the same endpoints are
unconditionally homotopic by backtracks and elementary dual-square moves enclosing
only strictly interior primal vertices (`0 < x < W`, `0 < y < H`). Consequently,
every such pair derives an integer vertex potential vanishing on the entire outer
boundary of the `(W + 1) × (H + 1)` lattice.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13,
Lemma 6.14, and Theorem 6.15, local source lines 2166–2267 (bulk open-boundary
geometry).
-/

@[expose] public section

namespace TNLean.PEPS

open ManyBody (SquareLatticeVertex)

/-- Interior plaquettes of the open `(W + 1) × (H + 1)` square lattice, indexed by
their lower-left primal corner. Source: SCP10, Definition 6.13, lines 2181–2197. -/
abbrev SquarePlaquette (W H : ℕ) := Fin W × Fin H

/-- Oriented horizontal bonds of the open `(W + 1) × (H + 1)` square lattice,
pointing right from `(x.castSucc, y)` to `(x.succ, y)`. -/
abbrev SquareHorizBond (W H : ℕ) := Fin W × Fin (H + 1)

/-- Oriented vertical bonds of the open `(W + 1) × (H + 1)` square lattice,
pointing down from `(x, y.succ)` to `(x, y.castSucc)` (matching the native torus
vertical-label convention). -/
abbrev SquareVertBond (W H : ℕ) := Fin (W + 1) × Fin H

/-- Signed integer crossing counts on all horizontal and vertical bonds of the
open `(W + 1) × (H + 1)` square lattice. -/
abbrev SquareBondCounts (W H : ℕ) :=
  (SquareHorizBond W H → ℤ) × (SquareVertBond W H → ℤ)

/-- Strictly interior primal vertices of the open `(W + 1) × (H + 1)` square
lattice: those not lying on any of the four boundary sides. -/
def squareInteriorVertices (W H : ℕ) : Set (SquareLatticeVertex (W + 1) (H + 1)) :=
  {v | 0 < v.1.val ∧ v.1.val < W ∧ 0 < v.2.val ∧ v.2.val < H}

/-- Oriented unit steps between adjacent interior plaquettes of the open
`(W + 1) × (H + 1)` square lattice. Source: SCP10, Definition 6.13. -/
inductive SquareDualStep (W H : ℕ) : SquarePlaquette W H → SquarePlaquette W H → Type
  | east (x : ℕ) (hx : x + 1 < W) (y : Fin H) :
      SquareDualStep W H (⟨x, by omega⟩, y) (⟨x + 1, hx⟩, y)
  | west (x : ℕ) (hx : x + 1 < W) (y : Fin H) :
      SquareDualStep W H (⟨x + 1, hx⟩, y) (⟨x, by omega⟩, y)
  | north (x : Fin W) (y : ℕ) (hy : y + 1 < H) :
      SquareDualStep W H (x, ⟨y, by omega⟩) (x, ⟨y + 1, hy⟩)
  | south (x : Fin W) (y : ℕ) (hy : y + 1 < H) :
      SquareDualStep W H (x, ⟨y + 1, hy⟩) (x, ⟨y, by omega⟩)

/-- The directed open-square dual lattice quiver on `SquarePlaquette W H`. -/
@[instance_reducible]
def squareDualQuiver (W H : ℕ) : Quiver (SquarePlaquette W H) where
  Hom := SquareDualStep W H

/-- A finite oriented dual path on the open `(W + 1) × (H + 1)` square lattice.
Source: SCP10, Definition 6.13, lines 2181–2197. -/
abbrev SquareDualPath {W H : ℕ} (a b : SquarePlaquette W H) :=
  @Quiver.Path _ (squareDualQuiver W H) a b

section Operations

variable {W H : ℕ}
local instance : Quiver (SquarePlaquette W H) := squareDualQuiver W H

/-- Reversal of an oriented open-square dual step. -/
def SquareDualStep.reverse {a b : SquarePlaquette W H} :
    SquareDualStep W H a b → SquareDualStep W H b a
  | .east x hx y => .west x hx y
  | .west x hx y => .east x hx y
  | .north x y hy => .south x y hy
  | .south x y hy => .north x y hy

@[simp]
theorem SquareDualStep.reverse_reverse {a b : SquarePlaquette W H}
    (e : SquareDualStep W H a b) : e.reverse.reverse = e := by
  cases e <;> rfl

/-- Step reversal equips `squareDualQuiver` with an involutive reversal. -/
instance squareDualInvolutiveReverse :
    Quiver.HasInvolutiveReverse (SquarePlaquette W H) where
  reverse' := SquareDualStep.reverse
  inv' := SquareDualStep.reverse_reverse

/-- Integer point mass on any type with decidable equality. -/
def squarePointMass {α : Type*} [DecidableEq α] (a q : α) : ℤ :=
  if q = a then 1 else 0

/-- Signed bond crossings of a single open-square dual step. Source: SCP10,
Definition 6.13, lines 2181–2197. -/
def SquareDualStep.crossings {a b : SquarePlaquette W H} :
    SquareDualStep W H a b → SquareBondCounts W H
  | .east x hx y => (0, squarePointMass (⟨x + 1, by omega⟩, y))
  | .west x hx y => (0, -squarePointMass (⟨x + 1, by omega⟩, y))
  | .north x y hy => (squarePointMass (x, ⟨y + 1, by omega⟩), 0)
  | .south x y hy => (-squarePointMass (x, ⟨y + 1, by omega⟩), 0)

@[simp]
theorem SquareDualStep.crossings_reverse {a b : SquarePlaquette W H}
    (e : SquareDualStep W H a b) : e.reverse.crossings = -e.crossings := by
  cases e <;> simp [reverse, crossings]

/-- Sum of signed bond crossings along an open-square dual path. -/
def squareDualPathCrossings {a : SquarePlaquette W H} :
    {b : SquarePlaquette W H} → SquareDualPath a b → SquareBondCounts W H
  | _, .nil => 0
  | _, .cons p e => squareDualPathCrossings p + e.crossings

@[simp]
theorem SquareDualPath.crossings_nil (a : SquarePlaquette W H) :
    squareDualPathCrossings (Quiver.Path.nil : SquareDualPath a a) = 0 := rfl

@[simp]
theorem SquareDualPath.crossings_cons {a b c : SquarePlaquette W H}
    (p : SquareDualPath a b) (e : SquareDualStep W H b c) :
    squareDualPathCrossings (p.cons e) = squareDualPathCrossings p + e.crossings := rfl

@[simp]
theorem SquareDualPath.crossings_comp {a b c : SquarePlaquette W H}
    (p : SquareDualPath a b) (q : SquareDualPath b c) :
    squareDualPathCrossings (p.comp q) =
      squareDualPathCrossings p + squareDualPathCrossings q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih, add_assoc]

@[simp]
theorem SquareDualPath.crossings_reverse {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) :
    squareDualPathCrossings p.reverse = -squareDualPathCrossings p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [Quiver.Path.reverse, crossings_comp, Quiver.Hom.toPath,
      crossings_cons, crossings_nil, zero_add, ih]
    change e.reverse.crossings + -squareDualPathCrossings p =
      -(squareDualPathCrossings p + e.crossings)
    rw [SquareDualStep.crossings_reverse]
    abel

/-- Oriented clockwise plaquette exponent on the open `(W + 1) × (H + 1)` square
lattice, matching `torusFluxCurl`. Source: SCP10, Definition 6.13. -/
def squareFluxCurl (n : SquareBondCounts W H) (q : SquarePlaquette W H) : ℤ :=
  n.1 (q.1, q.2.succ) + n.2 (q.1.succ, q.2) - n.1 (q.1, q.2.castSucc) - n.2 (q.1.castSucc, q.2)

@[simp]
theorem squareFluxCurl_zero (q : SquarePlaquette W H) : squareFluxCurl 0 q = 0 := by
  simp [squareFluxCurl]

@[simp]
theorem squareFluxCurl_add (m n : SquareBondCounts W H) (q : SquarePlaquette W H) :
    squareFluxCurl (m + n) q = squareFluxCurl m q + squareFluxCurl n q := by
  simp only [squareFluxCurl, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  abel

/-- One dual step produces `+1` clockwise curl at its source plaquette and `-1` at
its target plaquette. -/
theorem SquareDualStep.fluxCurl {a b : SquarePlaquette W H}
    (e : SquareDualStep W H a b) (q : SquarePlaquette W H) :
    squareFluxCurl e.crossings q = squarePointMass a q - squarePointMass b q := by
  rcases q with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  cases e <;>
    simp only [squareFluxCurl, crossings, squarePointMass, Pi.zero_apply, Pi.neg_apply,
      Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] <;>
    split_ifs <;> omega

/-- All interior crossings cancel: the clockwise flux exponent of any open-square
dual path is `+1` at its source, `-1` at its target, and `0` elsewhere.
Source: SCP10, Definition 6.13 and Lemma 6.14, lines 2181–2214. -/
theorem SquareDualPath.fluxCurl {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) (q : SquarePlaquette W H) :
    squareFluxCurl (squareDualPathCrossings p) q = squarePointMass a q - squarePointMass b q := by
  induction p with
  | nil => simp
  | cons p e ih => rw [crossings_cons, squareFluxCurl_add, ih, e.fluxCurl]; omega

/-- Native horizontal and downward vertical differences of an integer vertex
potential on the open `(W + 1) × (H + 1)` square lattice. -/
def squareFluxGradient (f : SquareLatticeVertex (W + 1) (H + 1) → ℤ) :
    SquareBondCounts W H :=
  (fun e => f (e.1.succ, e.2) - f (e.1.castSucc, e.2),
   fun e => f (e.1, e.2.castSucc) - f (e.1, e.2.succ))

@[simp]
theorem squareFluxGradient_zero :
    squareFluxGradient (W := W) (H := H) 0 = 0 := by
  ext e <;> simp [squareFluxGradient]

@[simp]
theorem squareFluxGradient_add (f k : SquareLatticeVertex (W + 1) (H + 1) → ℤ) :
    squareFluxGradient (f + k) = squareFluxGradient f + squareFluxGradient k := by
  ext e <;> simp only [squareFluxGradient, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> abel

@[simp]
theorem squareFluxGradient_neg (f : SquareLatticeVertex (W + 1) (H + 1) → ℤ) :
    squareFluxGradient (-f) = -squareFluxGradient f := by
  ext e <;> simp [squareFluxGradient] <;> abel

/-- Right-then-up side of an elementary open-square dual face. -/
def squareDualEastNorth (x : ℕ) (hx : x + 1 < W) (y : ℕ) (hy : y + 1 < H) :
    SquareDualPath (W := W) (H := H) (⟨x, by omega⟩, ⟨y, by omega⟩) (⟨x + 1, hx⟩, ⟨y + 1, hy⟩) :=
  (Quiver.Path.nil.cons (SquareDualStep.east x hx ⟨y, by omega⟩)).cons
    (SquareDualStep.north ⟨x + 1, hx⟩ y hy)

/-- Up-then-right side of the same elementary open-square dual face. -/
def squareDualNorthEast (x : ℕ) (hx : x + 1 < W) (y : ℕ) (hy : y + 1 < H) :
    SquareDualPath (W := W) (H := H) (⟨x, by omega⟩, ⟨y, by omega⟩) (⟨x + 1, hx⟩, ⟨y + 1, hy⟩) :=
  (Quiver.Path.nil.cons (SquareDualStep.north ⟨x, by omega⟩ y hy)).cons
    (SquareDualStep.east x hx ⟨y + 1, hy⟩)

/-- Sweeping across an elementary dual face shifts crossing counts by the gradient
of the point mass at the enclosed strictly interior primal vertex `(x + 1, y + 1)`.
Source: SCP10, Lemma 6.14, lines 2199–2214. -/
theorem squareDualSquare_crossings (x : ℕ) (hx : x + 1 < W) (y : ℕ) (hy : y + 1 < H) :
    squareDualPathCrossings (squareDualNorthEast (W := W) (H := H) x hx y hy) =
      squareDualPathCrossings (squareDualEastNorth (W := W) (H := H) x hx y hy) +
        squareFluxGradient (squarePointMass
          ((⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩) : SquareLatticeVertex (W + 1) (H + 1))) := by
  ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ <;>
    simp [squareDualNorthEast, squareDualEastNorth, SquareDualStep.crossings,
      squareFluxGradient, squarePointMass, Fin.ext_iff, Fin.succ, Fin.castSucc]

/-- Endpoint-fixed deformations on the open square lattice generated by backtracks
and elementary dual-square moves enclosing primal vertices in `R`.
Source: SCP10, Lemma 6.14, lines 2199–2214. -/
inductive SquareDualHomotopy (R : Set (SquareLatticeVertex (W + 1) (H + 1))) :
    {a b : SquarePlaquette W H} → SquareDualPath a b → SquareDualPath a b → Prop
  | refl {a b} (p : SquareDualPath a b) : SquareDualHomotopy R p p
  | symm {a b} {p q : SquareDualPath a b} :
      SquareDualHomotopy R p q → SquareDualHomotopy R q p
  | trans {a b} {p q r : SquareDualPath a b} :
      SquareDualHomotopy R p q → SquareDualHomotopy R q r → SquareDualHomotopy R p r
  | comp {a b c} {p p' : SquareDualPath a b} {q q' : SquareDualPath b c} :
      SquareDualHomotopy R p p' → SquareDualHomotopy R q q' →
        SquareDualHomotopy R (p.comp q) (p'.comp q')
  | reverse {a b} {p q : SquareDualPath a b} :
      SquareDualHomotopy R p q → SquareDualHomotopy R p.reverse q.reverse
  | backtrack {a b} (e : SquareDualStep W H a b) :
      SquareDualHomotopy R ((Quiver.Path.nil.cons e).cons e.reverse) .nil
  | square (x : ℕ) (hx : x + 1 < W) (y : ℕ) (hy : y + 1 < H)
      (h : ((⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩) : SquareLatticeVertex (W + 1) (H + 1)) ∈ R) :
      SquareDualHomotopy R (squareDualEastNorth x hx y hy) (squareDualNorthEast x hx y hy)

/-- Enlarging the allowed swept vertex support preserves open-square homotopy. -/
theorem SquareDualHomotopy.mono {R S : Set (SquareLatticeVertex (W + 1) (H + 1))}
    {a b : SquarePlaquette W H} {p q : SquareDualPath a b}
    (h : SquareDualHomotopy R p q) (hRS : R ⊆ S) : SquareDualHomotopy S p q := by
  induction h with
  | refl p => exact .refl p
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | comp _ _ ih ik => exact ih.comp ik
  | reverse _ ih => exact ih.reverse
  | backtrack e => exact .backtrack e
  | square x hx y hy hxy => exact .square x hx y hy (hRS hxy)

/-- Every open-square homotopy derives an integer vertex potential supported in `R`.
In particular, homotopies supported in `squareInteriorVertices W H` vanish on every
boundary vertex of the `(W + 1) × (H + 1)` lattice. Source: SCP10, Lemma 6.14. -/
theorem SquareDualHomotopy.exists_potential
    {R : Set (SquareLatticeVertex (W + 1) (H + 1))}
    {a b : SquarePlaquette W H} {p q : SquareDualPath a b}
    (h : SquareDualHomotopy R p q) :
    ∃ f : SquareLatticeVertex (W + 1) (H + 1) → ℤ,
      (∀ v, v ∉ R → f v = 0) ∧
      squareDualPathCrossings q = squareDualPathCrossings p + squareFluxGradient f := by
  induction h with
  | refl p => exact ⟨0, by simp, by simp⟩
  | symm _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    refine ⟨-f, by simpa using hf, ?_⟩
    rw [heq, squareFluxGradient_neg]
    abel
  | trans _ _ ih ik =>
    obtain ⟨f, hf, heq⟩ := ih
    obtain ⟨k, hk, hkeq⟩ := ik
    refine ⟨f + k, fun v hv => by simp [hf v hv, hk v hv], ?_⟩
    rw [hkeq, heq, squareFluxGradient_add]
    abel
  | comp _ _ ih ik =>
    obtain ⟨f, hf, heq⟩ := ih
    obtain ⟨k, hk, hkeq⟩ := ik
    refine ⟨f + k, fun v hv => by simp [hf v hv, hk v hv], ?_⟩
    simp only [SquareDualPath.crossings_comp, heq, hkeq, squareFluxGradient_add]
    abel
  | reverse _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    refine ⟨-f, by simpa using hf, ?_⟩
    rw [SquareDualPath.crossings_reverse, SquareDualPath.crossings_reverse,
      heq, squareFluxGradient_neg]
    abel
  | backtrack e => exact ⟨0, by simp, by simp⟩
  | square x hx y hy hxy =>
    refine ⟨squarePointMass (⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩), ?_,
      squareDualSquare_crossings x hx y hy⟩
    intro v hv
    have hne : v ≠ (⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩) := fun he => hv (he.symm ▸ hxy)
    simp [squarePointMass, hne]

/-- Retracing any open-square dual path contracts by elementary backtracks. -/
theorem SquareDualHomotopy.cancel_reverse
    (R : Set (SquareLatticeVertex (W + 1) (H + 1))) {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) : SquareDualHomotopy R (p.comp p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons p e ih =>
    have hb : SquareDualHomotopy R
        ((Quiver.Hom.toPath e).comp (Quiver.Hom.toPath e.reverse)) .nil := .backtrack e
    have hh := SquareDualHomotopy.comp (.comp (.refl p) hb) (.refl p.reverse)
    have ht := hh.trans ih
    rw [Quiver.Path.reverse, ← Quiver.Path.comp_assoc]
    exact ht

/-- A common initial prefix cancels by elementary backtracks. -/
theorem SquareDualHomotopy.cancel_prefix
    {R : Set (SquareLatticeVertex (W + 1) (H + 1))} {r a b : SquarePlaquette W H}
    (c : SquareDualPath r a) {p q : SquareDualPath a b}
    (h : SquareDualHomotopy R (c.comp p) (c.comp q)) : SquareDualHomotopy R p q := by
  have hc := SquareDualHomotopy.cancel_reverse R c.reverse
  simp only [Quiver.Path.reverse_reverse] at hc
  have hp := hc.comp (SquareDualHomotopy.refl p)
  have hq := hc.comp (SquareDualHomotopy.refl q)
  have hh := (SquareDualHomotopy.refl c.reverse).comp h
  rw [Quiver.Path.comp_assoc, Quiver.Path.nil_comp] at hp hq
  exact hp.symm.trans (hh.trans hq)

/-- Reversing the last step of a comb identity via an elementary backtrack. -/
theorem SquareDualHomotopy.reverse_edge
    {R : Set (SquareLatticeVertex (W + 1) (H + 1))} {r a b : SquarePlaquette W H}
    {p : SquareDualPath r a} {q : SquareDualPath r b} (e : SquareDualStep W H a b)
    (h : SquareDualHomotopy R (p.cons e) q) :
    SquareDualHomotopy R (q.cons e.reverse) p := by
  have hh := h.symm.comp (SquareDualHomotopy.refl (Quiver.Hom.toPath e.reverse))
  exact hh.trans ((SquareDualHomotopy.refl p).comp (.backtrack e))

section CombCompleteness

private def squareColumn (x : Fin W) (hH : 0 < H) :
    (j : ℕ) → (hj : j < H) → SquareDualPath (W := W) (H := H) (x, ⟨0, hH⟩) (x, ⟨j, hj⟩)
  | 0, _ => .nil
  | j + 1, hj => (squareColumn x hH j (by omega)).cons (.north x j hj)

private def squareBottomRow (hW : 0 < W) (hH : 0 < H) :
    (i : ℕ) → (hi : i < W) → SquareDualPath (W := W) (H := H)
      (⟨0, hW⟩, ⟨0, hH⟩) (⟨i, hi⟩, ⟨0, hH⟩)
  | 0, _ => .nil
  | i + 1, hi => (squareBottomRow hW hH i (by omega)).cons (.east i hi ⟨0, hH⟩)

private def squareComb (hW : 0 < W) (hH : 0 < H) (a : SquarePlaquette W H) :
    SquareDualPath (W := W) (H := H) (⟨0, hW⟩, ⟨0, hH⟩) a :=
  (squareBottomRow hW hH a.1.val a.1.isLt).comp (squareColumn a.1 hH a.2.val a.2.isLt)

private theorem squareColumn_east (x : ℕ) (hx : x + 1 < W) (hH : 0 < H) (j : ℕ) (hj : j < H) :
    SquareDualHomotopy (squareInteriorVertices W H)
      ((squareColumn ⟨x, by omega⟩ hH j hj).cons (.east x hx ⟨j, hj⟩))
      ((Quiver.Hom.toPath (SquareDualStep.east x hx ⟨0, hH⟩)).comp
        (squareColumn ⟨x + 1, hx⟩ hH j hj)) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have hmem : ((⟨x + 1, by omega⟩, ⟨j + 1, by omega⟩) :
        SquareLatticeVertex (W + 1) (H + 1)) ∈ squareInteriorVertices W H :=
      ⟨Nat.succ_pos _, hx, Nat.succ_pos _, hj⟩
    have hsq := (SquareDualHomotopy.refl (squareColumn ⟨x, by omega⟩ hH j (by omega))).comp
      (SquareDualHomotopy.square x hx j hj hmem).symm
    have hh := (ih (by omega)).comp
      (SquareDualHomotopy.refl (Quiver.Hom.toPath (SquareDualStep.north ⟨x + 1, hx⟩ j hj)))
    exact hsq.trans hh

private theorem squareComb_east (hW : 0 < W) (hH : 0 < H)
    (x : ℕ) (hx : x + 1 < W) (y : Fin H) :
    SquareDualHomotopy (squareInteriorVertices W H)
      ((squareComb hW hH (⟨x, by omega⟩, y)).cons (.east x hx y))
      (squareComb hW hH (⟨x + 1, hx⟩, y)) := by
  rcases y with ⟨y, hy⟩
  unfold squareComb
  have hh := (SquareDualHomotopy.refl (squareBottomRow hW hH x (by omega))).comp
    (squareColumn_east x hx hH y hy)
  rw [← Quiver.Path.comp_assoc] at hh
  exact hh

private theorem squareComb_step (hW : 0 < W) (hH : 0 < H)
    {a b : SquarePlaquette W H} (e : SquareDualStep W H a b) :
    SquareDualHomotopy (squareInteriorVertices W H)
      ((squareComb hW hH a).cons e) (squareComb hW hH b) := by
  cases e with
  | east x hx y => exact squareComb_east hW hH x hx y
  | west x hx y => exact SquareDualHomotopy.reverse_edge _ (squareComb_east hW hH x hx y)
  | north x y hy =>
    change SquareDualHomotopy _
      (((squareBottomRow hW hH x.val x.isLt).comp (squareColumn x hH y (by omega))).cons
        (.north x y hy)) _
    exact .refl _
  | south x y hy =>
    exact SquareDualHomotopy.reverse_edge (.north x y hy) (.refl _)

private theorem squareDualPath_comb (hW : 0 < W) (hH : 0 < H)
    {a b : SquarePlaquette W H} (p : SquareDualPath a b) :
    SquareDualHomotopy (squareInteriorVertices W H)
      ((squareComb hW hH a).comp p) (squareComb hW hH b) := by
  induction p with
  | nil => exact .refl _
  | cons p e ih =>
    exact (ih.comp (.refl (Quiver.Hom.toPath e))).trans (squareComb_step hW hH e)

/-- **Unconditional fixed-endpoint homotopy on the open square lattice:** any two
dual paths with the same endpoints on the finite open `(W + 1) × (H + 1)` square
lattice are homotopic by backtracks and dual-square moves enclosing only strictly
interior primal vertices. No winding condition, torus embedding, or supplied
homotopy is needed. Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2199–2214. -/
theorem squareDualPath_homotopy {a b : SquarePlaquette W H}
    (p q : SquareDualPath a b) :
    SquareDualHomotopy (squareInteriorVertices W H) p q := by
  have hW : 0 < W := Fin.pos a.1
  have hH : 0 < H := Fin.pos a.2
  exact SquareDualHomotopy.cancel_prefix (squareComb hW hH a)
    ((squareDualPath_comb hW hH p).trans (squareDualPath_comb hW hH q).symm)

end CombCompleteness

end Operations

end TNLean.PEPS
