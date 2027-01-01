/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Clearance

/-!
# Six possible contacts for each interior

Two contacts lie at the gap tips on the horizontal midlines.
The four remaining marks are the endpoints of the vertical
sides after deleting the flat part of each gap.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {I : Type} {σ : Cells m h I} {Y : Rows n h}
  {i : I} {x : TorusVertex m n} {d : ℕ}

/-- The four endpoints of vertical wedges and the two gap tips. -/
def tips (w H h : ℕ) : Finset (ℕ × ℕ) :=
  ({0, w} ×ˢ {h, H - h}) ∪ {(w - 4 * h, 0), (w - 4 * h, H)}

theorem tips_card (w H h : ℕ) : (tips w H h).card ≤ 6 := by
  have hp {α : Type} [DecidableEq α] (x y : α) : ({x, y} : Finset α).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product]
  exact Nat.add_le_add (Nat.mul_le_mul (hp _ _) (hp _ _)) (hp _ _)

variable [Fintype I]

theorem interior_marked : Marked (slice σ Y i) (interior σ Y i) 6 h := by
  refine ⟨fun _ hx ↦ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2,
    tips (σ.len i) Y.len h, tips_card _ _ _, ?_⟩
  intro x hx s t d hd he
  obtain ⟨hx, hw⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨ha, hx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hu, hv⟩ := mem_slice.mp hx
  change Edge (σ.len i) Y.len (x.1 - σ.mid i).val (x.2 - Y.start).val d at he
  by_cases hs : (x.1 - σ.mid i).val < d ∨ σ.len i ≤ (x.1 - σ.mid i).val + d
  · have ht := side_clearance ha hw hu hd hs
    have h₁ : ∃ a ∈ ({0, σ.len i} : Finset ℕ), Nat.dist (x.1 - σ.mid i).val a ≤ d + 1 := by
      rcases hs with h₁ | h₁
      · exact ⟨0, by simp, by unfold Nat.dist; omega⟩
      · exact ⟨σ.len i, by simp, by unfold Nat.dist; omega⟩
    have h₂ : ∃ a ∈ ({h, Y.len - h} : Finset ℕ), Nat.dist (x.2 - Y.start).val a ≤ d + 1 := by
      rcases ht with h₂ | h₂
      · exact ⟨h, by simp, h₂⟩
      · exact ⟨Y.len - h, by simp, h₂⟩
    obtain ⟨a, ha, h₁⟩ := h₁
    obtain ⟨b, hb, h₂⟩ := h₂
    exact ⟨(a, b), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha, hb⟩), h₁, h₂⟩
  · have ht : (x.2 - Y.start).val < d ∨ Y.len ≤ (x.2 - Y.start).val + d := by
      unfold Edge at he
      tauto
    have hs' : Nat.dist (x.1 - σ.mid i).val (σ.len i - 4 * h) ≤ d := by
      by_contra! h
      have := inside_clearance ha hu hd.le h
      omega
    rcases ht with ht | ht
    · refine ⟨(σ.len i - 4 * h, 0), Finset.mem_union_right _ (by simp), hs'.trans (by omega), ?_⟩
      change Nat.dist (x.2 - Y.start).val 0 ≤ _
      unfold Nat.dist
      omega
    · refine ⟨(σ.len i - 4 * h, Y.len), Finset.mem_union_right _ (by simp),
        hs'.trans (by omega), ?_⟩
      change Nat.dist (x.2 - Y.start).val Y.len ≤ _
      unfold Nat.dist
      omega

end TNLean.PEPS.TorusHorizontal
