/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Offsets

/-!
# Certifying contact at a bounded number of tips

A site within distance `d` of a side must lie near a mark when
`d < h`. At coarser scales the entire source square costs a single
additional mark. Marks are given in ordinary rectangle coordinates.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {V : Box m n} {X : Finset (TorusVertex m n)} {D : ℝ}

/-- An exterior site could be within sup distance `d`. -/
def Edge (w l s t d : ℕ) : Prop := s < d ∨ w ≤ s + d ∨ t < d ∨ l ≤ t + d

/-- Offsets of close approaches lie near one of the listed marks. -/
def Marked (V : Box m n) (X : Finset (TorusVertex m n)) (k h : ℕ) : Prop :=
  X ⊆ V.sites ∧ ∃ F : Finset (ℕ × ℕ), F.card ≤ k ∧
    ∀ x ∈ X, let s := (x.1 - V.start.1).val; let t := (x.2 - V.start.2).val
             ∀ d < h, Edge V.width V.height s t d →
               ∃ p ∈ F, Nat.dist s p.1 ≤ d + 1 ∧ Nat.dist t p.2 ≤ d + 1

omit [NeZero m] in
theorem edge_of_exterior {hw : V.width ≤ n} {x y : TorusVertex n n}
    (hx : x ∈ (origin V hw).sites) (hy : y ∉ (origin V hw).sites) :
    Edge V.width V.height x.1.val x.2.val (boxGap x y) := by
  rw [mem_origin] at hx hy
  have := V.height_le
  have hy₁ := y.1.val_lt
  have hy₂ := y.2.val_lt
  rw [boxGap, arcGap_eq, arcGap_eq]
  unfold Edge Nat.dist
  omega

private theorem arc_cast_le {i j : ℕ} (h : i ≤ j) :
    arcGap (i : ZMod n) j ≤ Nat.dist i j := by
  rw [← arcGap_sub _ _ (↑i : ZMod n), sub_self, ← Nat.cast_sub h,
    arcGap_eq, ZMod.val_zero, Nat.dist_zero_left, ZMod.val_natCast, Nat.dist_eq_sub_of_le h]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

theorem arc_cast (x : ZMod n) (i : ℕ) : arcGap x i ≤ Nat.dist x.val i := by
  have e : arcGap (↑x.val : ZMod n) i = arcGap x i := by rw [ZMod.natCast_zmod_val]
  rw [← e]
  rcases le_total x.val i with h | h
  · exact arc_cast_le h
  · rw [arcGap_comm, Nat.dist_comm]
    exact arc_cast_le h

theorem Marked.covered (hm : Marked V X k h) (hD : 0 ≤ D) (hn : (n : ℝ) ≤ D * h)
    (hw : V.width ≤ n) :
    Covered (origin V hw) ((X.subtype (· ∈ V.sites)).map (offset V hw)) (k + 1)
      (2 * (D + 1)) := by
  obtain ⟨hx, F, hf, hF⟩ := hm
  let f : ℕ × ℕ → TorusVertex n n := fun p ↦ (p.1, p.2)
  refine Covered.of_marks (by positivity : 0 ≤ D + 1) (F := insert 0 (F.image f))
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hf))) ?_
  intro z hz y hy
  have hv : z ∈ (origin V hw).sites := by
    rw [← offset_image]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _) hz
  by_cases hd : boxGap z y < h
  · have he := edge_of_exterior hv hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp hz
    rw [(offset_apply V hw x).1, (offset_apply V hw x).2] at he
    obtain ⟨p, hp, hs, ht⟩ := hF _ (Finset.mem_subtype.mp hx') _ hd he
    refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hp), ?_⟩
    have hb : boxGap (offset V hw x) (f p) ≤ boxGap (offset V hw x) y + 1 := by
      refine max_le ((arc_cast _ p.1).trans ?_) ((arc_cast _ p.2).trans ?_)
      · rwa [(offset_apply V hw x).1]
      · rwa [(offset_apply V hw x).2]
    have hc := (Nat.cast_le (α := ℝ)).mpr hb
    rw [Nat.cast_add, Nat.cast_one] at hc
    nlinarith
  · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    have hb : boxGap z 0 ≤ n := max_le ((ZMod.natAbs_valMinAbs_le _).trans (by omega))
      ((ZMod.natAbs_valMinAbs_le _).trans (by omega))
    have hd' : (h : ℝ) ≤ boxGap z y := Nat.cast_le.mpr (le_of_not_gt hd)
    exact (Nat.cast_le.mpr hb).trans (hn.trans (by nlinarith))

end TNLean.PEPS.TorusHorizontal
