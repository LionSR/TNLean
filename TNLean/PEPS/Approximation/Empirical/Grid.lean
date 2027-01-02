/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Colors
public import TNLean.PEPS.Approximation.Local.RectanglePaths
public import QICLean.ManyBody.Sites.Lattice.Chain
import Mathlib.Data.Nat.ModEq

/-!
# A coloring for every translate of a labelled open window

Give the anchor its two residues modulo the window side. Two windows
of the same color are disjoint unless their anchors coincide. The
nearest-neighbor routes are the existing rectangle snakes.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.Empirical.Square

variable {r m q : ℕ} {W : Type}

/-- All lower-left anchors at which the bounding square fits. -/
abbrev Anchors (r m : ℕ) := SquareLatticeVertex (m - r + 1) (m - r + 1)

/-- Translate the full bounding square into the patch. -/
def box (hm : r ≤ m) (a : Anchors r m) :
    SquareLatticeVertex r r ↪ SquareLatticeVertex m m :=
  (chainWindow a.1.val (by omega)).prodMap (chainWindow a.2.val (by omega))

/-- Translate a labelled, possibly disconnected test. -/
def windows (w : W ↪ SquareLatticeVertex r r) (hm : r ≤ m) (a : Anchors r m) :=
  w.trans (box hm a)

/-- The local order on one bounding square. -/
def route (r : ℕ) : Fin (r * r) ≃ SquareLatticeVertex r r :=
  finProdFinEquiv.symm.trans (snakeFlip r r)

theorem axis_eq_of_overlap {a b x y : ℕ} (h : a ≡ b [MOD r]) (he : a + x = b + y)
    (hx : x < r) (hy : y < r) : a = b := by
  have e : a + x ≡ b + y [MOD r] := he ▸ Nat.ModEq.refl _
  have hxy := (h.add_left_cancel e).eq_of_lt_of_lt hx hy
  omega

theorem route_adj (hm : r ≤ m) (a : Anchors r m) (i j : Fin (r * r))
    (h : i.val + 1 = j.val) :
    (squareLatticeGraph m m).Adj (box hm a (route r i)) (box hm a (route r j)) := by
  have hi (k) : snakeIndex r r (route r k) = k := (route r).symm_apply_apply k
  have he := snakeIndex_consecutive_adj (a := route r i) (b := route r j)
    (by simpa only [hi] using h)
  change (squareLatticeGraph m m).Adj
    (chainWindow a.1.val _ (route r i).1, chainWindow a.2.val _ (route r i).2)
    (chainWindow a.1.val _ (route r j).1, chainWindow a.2.val _ (route r j).2)
  rcases he with ⟨hy,hx⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨by simp only [hy], by simp only [val_chainWindow]; omega⟩
  · exact Or.inr ⟨by simp only [hx], by simp only [val_chainWindow]; omega⟩

/-- Exactly `r²` possible colors suffice for the whole collection. -/
def coloring (w : W ↪ SquareLatticeVertex r r) (hr : 0 < r) (hm : r ≤ m) :
    Coloring (squareLatticeGraph m m) (windows w hm) (SquareLatticeVertex r r) (r * r) where
  positive := Nat.mul_pos hr hr
  color a := (⟨a.1.val % r, Nat.mod_lt _ hr⟩, ⟨a.2.val % r, Nat.mod_lt _ hr⟩)
  route a := (route r).toEmbedding.trans (box hm a)
  read _ := w.trans (route r).symm.toEmbedding
  placed a := by
    apply Function.Embedding.ext
    intro i
    exact congrArg (box hm a) ((route r).apply_symm_apply (w i))
  adj := route_adj hm
  separate a b h i j hij := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨hx, hy⟩ := Prod.mk.inj hij
    exact Prod.ext (Fin.ext (axis_eq_of_overlap (congrArg Fin.val h₁) (congrArg Fin.val hx)
      (route r i).1.isLt (route r j).1.isLt))
      (Fin.ext (axis_eq_of_overlap (congrArg Fin.val h₂) (congrArg Fin.val hy)
        (route r i).2.isLt (route r j).2.isLt))

end TNLean.PEPS.Approximation.Empirical.Square
