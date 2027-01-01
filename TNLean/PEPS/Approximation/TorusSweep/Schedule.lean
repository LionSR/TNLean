/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Energy
public import TNLean.PEPS.Approximation.TorusSweep.Separation
public import TNLean.PEPS.Approximation.TorusSweep.Coloring

/-!
# The light cone of a repeated symmetric pass

Every round costs exactly twice the number of layers in depth.
The same schedule admits cuts at every threshold.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

/-- Layers in the order of a symmetric power. -/
def rounds (L : List (List ι)) : ℕ → List (List ι)
  | 0 => []
  | t + 1 => (L ++ (L.map List.reverse).reverse) ++ rounds L t

theorem rounds_flatten (L : List (List ι)) (t : ℕ) :
    (rounds L t).flatten = schedule L.flatten t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rounds, List.flatten_append, List.flatten_append, ih, schedule, List.reverse_flatten]

theorem rounds_length (L : List (List ι)) (t : ℕ) :
    (rounds L t).length = 2 * t * L.length := by
  induction t with
  | zero => simp [rounds]
  | succ t ih =>
    simp only [rounds, List.length_append, List.length_reverse, List.length_map, ih]
    ring

omit [CompleteSpace E] in
theorem Layered.rounds (h : Layered a L) (t : ℕ) :
    Layered a (TorusSweep.rounds L t) := by
  induction t with
  | zero => simp [TorusSweep.rounds, Layered]
  | succ t ih =>
    intro l hl
    rw [TorusSweep.rounds, List.mem_append, List.mem_append, List.mem_reverse] at hl
    rcases hl with (hl | hl) | hl
    · exact h l hl
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
      exact fun i hi j hj ↦ h s hs i (List.mem_reverse.mp hi) j (List.mem_reverse.mp hj)
    · exact ih _ hl

/-- Split the whole power with no approximation. The left factor
lies in the enlarged band. The right avoids the starting band. -/
theorem separate_power (hl : Layered a L) (hr : RangeBound a f g) (b t : ℕ) :
    ∃ p q : List ι, p.Sublist (schedule L.flatten t) ∧ q.Sublist (schedule L.flatten t) ∧
      (∀ i ∈ p, f i < b + 2 * t * L.length * g) ∧ (∀ i ∈ q, b ≤ f i) ∧
      (roundTrip a L.flatten) ^ t = pass a p * pass a q := by
  simpa only [rounds_flatten, rounds_length, pass_schedule] using separate (hl.rounds t) hr b

theorem schedule_filter (p : ι → Bool) (l : List ι) (t : ℕ) :
    (schedule l t).filter p = schedule (l.filter p) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [schedule, List.filter_append, List.filter_append, List.filter_reverse, ih, schedule]

theorem sublist_restrict {p : ι → Bool} (hs : s.Sublist (schedule l t))
    (hp : ∀ i ∈ s, p i = true) : s.Sublist (schedule (l.filter p) t) := by
  have h := List.Sublist.filter p hs
  rwa [schedule_filter, List.filter_eq_self.mpr hp] at h

end TNLean.PEPS.TorusSweep
