/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Away

/-!
# Complementary exact descriptions

Choose both vectors before any test. Even if the distance estimate
is only a constant, the equalities away from the respective seams
are exact. For the later spectral comparison this distinction matters.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

/-- Two unit vectors with complementary exact descriptions. The
error only enters the distance between them. -/
theorem glue_pair [NeZero q] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hbd : Disjoint B D) (hbs : Disjoint B S) (hsd : Disjoint S D)
    (h : traceNorm (regionState x (B ∪ D)ᶜ - regionState y (B ∪ D)ᶜ) ≤ δ)
    (hi : regionMutualInformation y B (B ∪ S)ᶜ ≤ μ) :
    ∃ p r : EuclideanSpace ℂ (V ⊕ V → Fin q),
      ‖p‖ = 1 ∧ ‖r‖ = 1 ∧ ‖p - r‖ ≤ √δ + 2 * √(√μ) ∧
      ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ↪ V),
        ((∀ i, f i ∉ B ∪ S) → Matches f (f.trans Embedding.inl) x p 0) ∧
        ((∀ i, f i ∉ D) → Matches f (f.trans Embedding.inl) y r 0) := by
  obtain ⟨P, hp, R, hr, hs, hd, he⟩ := glue hy hbd hbs hsd h hi
  refine ⟨_, _, (unitary_norm hp _).trans (pair_norm hx hy),
    (unitary_norm hr _).trans (pair_norm hy hy), he, ?_⟩
  intro T _ _ f
  exact ⟨fun hf ↦ first_away hy hp hs hf x, fun hf ↦ first_away hy hr hd hf y⟩

end TNLean.PEPS.TorusSeams
