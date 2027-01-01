/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Layers

/-!
# Cutting a product into two factors

Choose one threshold per layer. Moving towards the right of
the product, decrease it by the interaction range. Each check
moved to the right then commutes with every check it crosses.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

/-- For a coordinate with bounded interaction range, a layered
product splits exactly. The left factor has a bounded coordinate,
the right one avoids the starting band. -/
theorem separate (hl : Layered a L) (hr : RangeBound a f g) (b : ℕ) :
    ∃ p q : List ι, p.Sublist L.flatten ∧ q.Sublist L.flatten ∧
      (∀ i ∈ p, f i < b + L.length * g) ∧ (∀ i ∈ q, b ≤ f i) ∧
      pass a L.flatten = pass a p * pass a q := by
  induction L with
  | nil => exact ⟨[], [], by simp⟩
  | cons l L ih =>
    obtain ⟨p, q, hp, hq, hp', hq', he⟩ := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    let t := b + (L.length + 1) * g
    let c (i : ι) := decide (f i < t)
    let u := l.filter c
    let v := l.filter fun i ↦ !c i
    have hv (i : ι) (hi : i ∈ v) : t ≤ f i := by
      simpa only [c, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        using (List.mem_filter.mp hi).2
    have hc : Commute (pass a v) (pass a p) := by
      refine pass_commute fun i hi j hj ↦ hr i j ?_
      have h₁ := hv i hi
      have h₂ := hp' j hj
      unfold t at h₁
      rw [Nat.succ_mul] at h₁
      omega
    have ht : pass a l = pass a u * pass a v := split_layer c (hl _ List.mem_cons_self)
    rw [List.flatten_cons]
    refine ⟨u ++ p, v ++ q, List.filter_sublist.append hp, List.filter_sublist.append hq,
      ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact of_decide_eq_true (List.mem_filter.mp hi).2
      · exact (hp' _ hi).trans_le (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.le_succ L.length)) _)
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact (Nat.le_add_right _ _).trans (hv _ hi)
      · exact hq' i hi
    · rw [pass_append, ht, he, pass_append, pass_append,
        mul_assoc, ← mul_assoc (pass a v), hc.eq]
      simp only [mul_assoc]

end TNLean.PEPS.TorusSweep
