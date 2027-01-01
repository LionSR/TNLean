/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Generator

/-!
# Where the tests and discarded terms act

A propagation path with `l` steps of length `k` can touch only
terms with anchors at distance at most `(l+2)k`. The two extra
ranges pay for the initial and final supports.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

/-- Actual support of the translated window used by the interaction. -/
abbrev window (hs : k ≤ n) (x : Site n) :=
  Finset.univ.map (Window.atSite (Function.Embedding.refl _) hs x)

theorem window_card (hs : k ≤ n) (x : Site n) : (window hs x).card = k ^ 2 := by
  simp [window, Point, SquareLatticeVertex, sq]

theorem window_box (hs : k ≤ n) (x : Site n) : window hs x ⊆ torusBox id x k := by
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
  rw [mem_torusBox]
  change IsNear k (x.1 + (i.1.val : ZMod n) - x.1) ∧ IsNear k (x.2 + (i.2.val : ZMod n) - x.2)
  rw [add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · exact_mod_cast isNear_intCast (L := n) (m := (i.1.val : ℤ)) (r := k) (by simp [i.1.isLt.le])
  · exact_mod_cast isNear_intCast (L := n) (m := (i.2.val : ℤ)) (r := k) (by simp [i.2.isLt.le])

omit [NeZero n] in
private theorem axis_near (x : ZMod n) (i : Fin (side k d)) :
    IsNear (d + k) (x - (d : ZMod n) + (i.val : ZMod n) - x) := by
  have hi := i.isLt
  unfold side at hi
  have h := isNear_intCast (L := n) (m := (i.val : ℤ) - d) (r := d + k) (by omega)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  rwa [show x - (d : ZMod n) + (i.val : ZMod n) - x = (i.val : ZMod n) - (d : ZMod n) by abel]

theorem patch_box (hm : side k d ≤ m) (hn : side k d ≤ n) (x : TorusVertex m n) :
    Finset.univ.map (patch hm hn x) ⊆ torusBox id x (d + k) := by
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
  exact mem_torusBox.mpr ⟨axis_near x.1 i.1, axis_near x.2 i.2⟩

theorem torusTest_support (hm : side k d ≤ m) (hn : side k d ≤ n) (x : TorusVertex m n) :
    torusTest hm hn h Δ J e x ∈ supportedOperators (Qudits _ q) (torusBox id x (d + k)) :=
  supportedOperators_mono (patch_box hm hn x) (placeAlong_mem_supportedOperators _ _)

/-- Set on which the truncated and full generators may differ. -/
def discarded (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :=
  ((kept hk hn x)ᶜ).biUnion (window ((fits k d).trans hn))

theorem discarded_far (hk : 0 < k) (hn : side k d ≤ n) (x : Site n)
    (l : ℕ) (hd : (l + 2) * k ≤ d) :
    ∀ a ∈ window ((fits k d).trans hn) x, ∀ b ∈ discarded hk hn x,
      (↑(l * k) : ℕ∞) < (torusBoxGraph id).edist a b := by
  intro a ha b hb
  obtain ⟨y, hy, hby⟩ := Finset.mem_biUnion.mp hb
  by_contra! h
  have hba := graphBall_torusBoxGraph_subset (π := id) a (l * k) (mem_graphBall.mpr h)
  have hbx := torusBox_subset_torusBox (window_box _ x ha) hba
  have hyb : y ∈ torusBox id b k := by
    rw [← boxGap_le_iff, boxGap_comm, boxGap_le_iff]
    exact window_box _ y hby
  apply Finset.mem_compl.mp hy
  exact anchors_cover hk hn x (torusBox_mono id x
    (show k + l * k + k ≤ d by rw [add_mul, two_mul] at hd; omega)
      (torusBox_subset_torusBox hbx hyb))

end TNLean.PEPS.TorusConstraints
