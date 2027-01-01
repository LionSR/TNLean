/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Glue

/-!
# Observables on the first copy

A test uses the original alphabet, with its site labels embedded
in the first summand. Acting on the other copy costs nothing.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

theorem pair_inner (x y z t : EuclideanSpace ℂ (V → Fin q)) :
    ⟪pairState x y, pairState z t⟫_ℂ = ⟪x, z⟫_ℂ * ⟪y, t⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V V (Fin q)) _ _ fun c ↦ by
    change z (c ∘ Sum.inl) * t (c ∘ Sum.inr) * star (x (c ∘ Sum.inl) * y (c ∘ Sum.inr)) =
      z (c ∘ Sum.inl) * star (x (c ∘ Sum.inl)) * (t (c ∘ Sum.inr) * star (y (c ∘ Sum.inr)))
    rw [star_mul]
    ring

/-- A test on the first copy acts only on its own factor. -/
theorem first_action (K : Matrix (V → Fin q) (V → Fin q) ℂ)
    (x y : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (placeAlong (X := Qudits (V ⊕ V) q) Embedding.inl K) (pairState x y) =
      pairState (toEuclideanLin K x) y := by
  ext c
  let g := fun a : V → Fin q ↦ Sum.elim a (c ∘ Sum.inr)
  have hg : ∀ a v, (∀ u, Sum.inl u ≠ v) → g a v = c v := by
    rintro a (v | v) h
    · exact absurd rfl (h v)
    · rfl
  refine (placeAlong_mulVec_apply_of (X := Qudits (V ⊕ V) q) Embedding.inl K
    (pairState x y).ofLp c g (fun _ _ ↦ rfl) hg).trans ?_
  change (∑ a, K (c ∘ Sum.inl) a * (x a * y (c ∘ Sum.inr))) =
    (∑ a, K (c ∘ Sum.inl) a * x a) * y (c ∘ Sum.inr)
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- The original physical state is reproduced exactly on the first copy. -/
theorem first_matches (x : EuclideanSpace ℂ (V → Fin q)) (hy : ‖y‖ = 1) :
    Matches (Embedding.refl V) Embedding.inl x (pairState x y) 0 := by
  intro K _
  rw [placeAlong_refl, first_action, pair_inner, inner_self_eq_norm_sq_to_K]
  simp [hy]

end TNLean.PEPS.TorusSeams
