/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Homogeneity
public import TNLean.PEPS.Approximation.TorusInformation.Translated

/-!
# A centered square of translated terms

Take all anchors at offsets from `-d` to `d` in each direction.
The union of their `k` by `k` windows fits in an open patch of
side `2d+k`. A patch can straddle either seam of a rectangular torus.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

/-- Side of the physical patch. -/
abbrev side (k d : ℕ) := 2 * d + k

theorem fits (k d : ℕ) : k ≤ side k d := Nat.le_add_left _ _

/-- The original term sits at offset `(d,d)` within the patch. -/
def center (k d : ℕ) : Window.Offset k (side k d) :=
  (⟨d, by unfold side; omega⟩, ⟨d, by unfold side; omega⟩)

/-- Place the patch starting `d` units to the left and below its anchor. -/
def patch (hm : side k d ≤ m) (hn : side k d ≤ n) (x : TorusVertex m n) :
    Point (side k d) ↪ TorusVertex m n :=
  (Window.axis hm (x.1 - d)).prodMap (Window.axis hn (x.2 - d))

/-- The anchor map remembers the origin of each term in the patch. -/
def anchors (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    Window.Offset k (side k d) ↪ Site n :=
  Window.atSite (Function.Embedding.refl (Point (side k d - k + 1)))
    (by unfold side at hn ⊢; omega)
    (x.1 - d, x.2 - d)

theorem anchors_center (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    anchors hk hn x (center k d) = x := by
  exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)

theorem inside_patch (hk : 0 < k) (hn : side k d ≤ n) (x : Site n)
    (a : Window.Offset k (side k d)) :
    (Window.inside (fits k d) a).trans (patch hn hn x) =
      Window.atSite (Function.Embedding.refl _) ((fits k d).trans hn) (anchors hk hn x a) := by
  ext i
  · change x.1 - d + ((a.1.val + i.1.val : ℕ) : ZMod n) = x.1 - d + a.1.val + i.1.val
    rw [Nat.cast_add, add_assoc]
  · change x.2 - d + ((a.2.val + i.2.val : ℕ) : ZMod n) = x.2 - d + a.2.val + i.2.val
    rw [Nat.cast_add, add_assoc]

omit [NeZero n] in
private theorem axis_covers {x y : ZMod n} (h : IsNear d (y - x)) (k : ℕ) :
    ∃ i : Fin (side k d - k + 1), x - d + i.val = y := by
  obtain ⟨a, h₁, h₂, ha⟩ := h.exists_intCast
  let i : Fin (side k d - k + 1) := ⟨(a + d).toNat, by unfold side; omega⟩
  have hi : (i.val : ZMod n) = (a : ZMod n) + d := by
    have hval : (i.val : ℤ) = a + d := by dsimp [i]; omega
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ZMod n)) hval
  refine ⟨i, ?_⟩
  rw [hi, ha]
  abel

/-- In particular every anchor in the metric box is kept. -/
theorem anchors_cover (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    torusBox id x d ⊆ Finset.univ.map (anchors hk hn x) := by
  intro y hy
  obtain ⟨h₁, h₂⟩ := mem_torusBox.mp hy
  obtain ⟨i, hi⟩ := axis_covers h₁ k
  obtain ⟨j, hj⟩ := axis_covers h₂ k
  exact Finset.mem_map.mpr ⟨(i, j), Finset.mem_univ _, Prod.ext hi hj⟩

end TNLean.PEPS.TorusConstraints
