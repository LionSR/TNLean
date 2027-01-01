/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Marks

/-!
# A gap tapering at its two endpoints

Take a rectangle of height four times the maximal half-height
of the gap. Its two central rows shrink to a point at each end.
Turning the same profile through a right angle gives a wedge.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {w l s t d : ℕ}

/-- At a given offset the half-width is capped by the distance
to each endpoint of the cell. -/
def depth (h l s : ℕ) : ℕ := min h (min s (l - 1 - s))

/-- Membership inside the tapered gap in local coordinates. -/
def Profile (h l s t : ℕ) : Prop :=
  2 * h ≤ t + depth h l s ∧ t < 2 * h + depth h l s

theorem Profile.tips (hp : Profile h l s t) (hs : s < l)
    (hd : d < h) (he : Edge l (4 * h) s t d) :
    (Nat.dist s 0 ≤ d + 1 ∨ Nat.dist s l ≤ d + 1) ∧ Nat.dist t (2 * h) ≤ d + 1 := by
  unfold Profile depth at hp
  unfold Edge at he
  unfold Nat.dist
  omega

theorem Profile.plateau (hs : h ≤ s) (hl : s + h < l) (ht : h ≤ t) (ht' : t < 3 * h) :
    Profile h l s t := by
  unfold Profile depth
  omega

/-- A horizontal piece inside its shielding rectangle. -/
noncomputable def gap (h : ℕ) (V : Box m n) : Finset (TorusVertex m n) := by
  classical
  exact V.sites.filter fun x ↦ Profile h V.width
    (x.1 - V.start.1).val (x.2 - V.start.2).val

/-- A vertical piece inside its shielding rectangle. -/
noncomputable def wedge (h : ℕ) (V : Box m n) : Finset (TorusVertex m n) := by
  classical
  exact V.sites.filter fun x ↦ Profile h V.height
    (x.2 - V.start.2).val (x.1 - V.start.1).val

variable {x : TorusVertex m n} {V : Box m n}

theorem mem_gap : x ∈ gap h V ↔ x ∈ V.sites ∧
    Profile h V.width (x.1 - V.start.1).val (x.2 - V.start.2).val := by
  simp only [gap, Finset.mem_filter]

theorem mem_wedge : x ∈ wedge h V ↔ x ∈ V.sites ∧
    Profile h V.height (x.2 - V.start.2).val (x.1 - V.start.1).val := by
  simp only [wedge, Finset.mem_filter]

theorem gap_marked (hv : V.height = 4 * h) : Marked V (gap h V) 6 h := by
  refine ⟨fun _ hx ↦ (mem_gap.mp hx).1, {(0, 2 * h), (V.width, 2 * h)}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro x hx s t d hd he
  obtain ⟨hx, hp⟩ := mem_gap.mp hx
  rw [hv] at he
  obtain ⟨he', ht⟩ := hp.tips (Box.mem_sites.mp hx).1 hd he
  rcases he' with h₁ | h₂
  · exact ⟨_, Finset.mem_insert_self _ _, h₁, ht⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h₂, ht⟩

theorem wedge_marked (hv : V.width = 4 * h) : Marked V (wedge h V) 6 h := by
  refine ⟨fun _ hx ↦ (mem_wedge.mp hx).1, {(2 * h, 0), (2 * h, V.height)}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro x hx s t d hd he
  obtain ⟨hx, hp⟩ := mem_wedge.mp hx
  rw [hv] at he
  have he' : Edge V.height (4 * h) t s d := by unfold Edge at *; tauto
  obtain ⟨h₁, hs⟩ := hp.tips (Box.mem_sites.mp hx).2 hd he'
  rcases h₁ with h₁ | h₂
  · exact ⟨_, Finset.mem_insert_self _ _, hs, h₁⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hs, h₂⟩

end TNLean.PEPS.TorusHorizontal
