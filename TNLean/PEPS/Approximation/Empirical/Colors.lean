/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Projectors

/-!
# Color classes of translated tests

The routes in a color are disjoint paths, possibly leaving sites
unused. Complete them by singleton paths. This permits incomplete
blocks on any side of an open square without losing or duplicating
a placement of the test.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.Empirical

variable {V W A C : Type} {R q : ℕ} {G : SimpleGraph V} {w : A → W ↪ V}

/-- The combinatorics needed to separate a collection of local tests
into parallel layers. The same path length is used in every color. -/
structure Coloring (G : SimpleGraph V) (w : A → W ↪ V) (C : Type) (R : ℕ) where
  positive : 0 < R
  /-- Color of each placement. -/
  color : A → C
  /-- A nearest-neighbor path covering the placement. -/
  route : A → Fin R ↪ V
  /-- Positions of the labelled sites in that path. -/
  read : A → W ↪ Fin R
  placed : ∀ a, (read a).trans (route a) = w a
  adj : ∀ a (i j : Fin R), i.val + 1 = j.val → G.Adj (route a i) (route a j)
  separate : ∀ a b, color a = color b → ∀ i j, route a i = route b j → a = b

namespace Coloring

variable (F : Coloring G w C R) (c : C)

/-- Placements with the given color. -/
abbrev Active := {a // F.color a = c}

/-- All sites missed by this color. -/
abbrev Idle := {v // ∀ a : F.Active c, ∀ i, F.route a.val i ≠ v}

/-- Active paths have full length, unused sites have length one. -/
def size : F.Active c ⊕ F.Idle c → ℕ := Sum.elim (fun _ ↦ R) (fun _ ↦ 1)

/-- Read a vertex from either kind of path. -/
def visit : (Σ k, Fin (F.size c k)) → V
  | ⟨.inl a, i⟩ => F.route a.val i
  | ⟨.inr v, _⟩ => v.val

theorem bijective : Function.Bijective (F.visit c) := by
  constructor
  · rintro ⟨a | v, i⟩ ⟨b | u, j⟩ h
    · have e : a = b := Subtype.ext
        (F.separate _ _ (a.property.trans b.property.symm) i j h)
      subst b
      have e' := (F.route a.val).injective h
      exact congrArg (Sigma.mk (Sum.inl a)) e'
    · exact absurd h (u.property a i)
    · exact absurd h.symm (v.property b j)
    · have e : v = u := Subtype.ext h
      subst u
      exact congrArg (Sigma.mk (Sum.inr v)) (Subsingleton.elim (α := Fin 1) i j)
  · intro v
    by_cases h : ∀ a : F.Active c, ∀ i, F.route a.val i ≠ v
    · exact ⟨⟨.inr ⟨v,h⟩, ⟨0, Nat.zero_lt_one⟩⟩, rfl⟩
    · push Not at h
      obtain ⟨a,i,hi⟩ := h
      exact ⟨⟨.inl a, i⟩, hi⟩

/-- Add the unused sites as singleton paths. -/
noncomputable def paths : PathPartition G (F.Active c ⊕ F.Idle c) where
  size := F.size c
  pos
    | .inl _ => F.positive
    | .inr _ => Nat.zero_lt_one
  site := Equiv.ofBijective _ (F.bijective c)
  adj
    | .inl a, i, j, h => F.adj a.val i j h
    | .inr _, i, j, h => by
      have := show j.val < 1 from j.isLt
      omega

theorem size_le (k) : (F.paths c).size k ≤ R := by
  cases k
  · exact le_rfl
  · exact F.positive

end Coloring

end TNLean.PEPS.Approximation.Empirical
