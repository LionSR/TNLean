/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ReplicaPlacement

/-!
# Exchanging distant regions of a joint eigenstate

For two disjoint copies of a region with equal marginal and no correlations, the
expectation of their swap is the purity of the marginal. In particular it is
nonzero. The ambient system need not split as two copies of a smaller system.
This is the witness used to close a shorter cylinder inside a larger one.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped ComplexOrder

namespace TNLean.PEPS.CommutingTorus

variable {V W α ι : Type*} (f g : V ↪ W) (hd : ∀ x y, f x ≠ g y)

/-- Two disjoint embeddings as a placement of a pair of regions. -/
def pairSites (hd : ∀ x y, f x ≠ g y) : V ⊕ V ↪ W where
  toFun := Sum.elim f g
  inj' := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (hd x y h).elim
    · exact (hd y x h.symm).elim
    · exact congrArg Sum.inr (g.injective h)


/-- Exchange the two copies of the region, leaving all other sites intact. -/
noncomputable def exchange (hd : ∀ x y, f x ≠ g y) : Equiv.Perm W :=
  Equiv.Perm.viaEmbedding (Equiv.sumComm V V) (pairSites f g hd)

theorem exchange_left (x : V) : exchange f g hd (f x) = g x :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumComm V V) (pairSites f g hd) (Sum.inl x)

theorem exchange_right (x : V) : exchange f g hd (g x) = f x :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumComm V V) (pairSites f g hd) (Sum.inr x)

theorem exchange_outside (z : W) (hf : ∀ x, f x ≠ z) (hg : ∀ x, g x ≠ z) :
    exchange f g hd z = z := by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x | x, hx⟩
  · exact hf x hx
  · exact hg x hx

variable [Fintype V] [DecidableEq W] [Fintype W] [Fintype α] [DecidableEq α]

private theorem placed_unit_apply (a b : V → α) (u : (W → α) → ℂ) (σ : W → α) :
    (placeAlong (X := fun _ ↦ α) f (single a b (1 : ℂ)) *ᵥ u) σ =
      if a = σ ∘ f then u (Function.extend f b σ) else 0 := by
  classical
  rw [placeAlong_mulVec_apply]
  by_cases ha : a = σ ∘ f <;> simp [single_apply, ha]

omit [Fintype V] [DecidableEq W] [Fintype W] [Fintype α] [DecidableEq α] in
include hd in
private theorem extend_exchange (σ : W → α) :
    Function.extend g (σ ∘ f) (Function.extend f (σ ∘ g) σ) = σ ∘ exchange f g hd := by
  funext z
  by_cases hg : ∃ x, g x = z
  · obtain ⟨x, rfl⟩ := hg
    rw [g.injective.extend_apply, Function.comp_apply, Function.comp_apply, exchange_right]
  rw [Function.extend_apply' _ _ _ hg]
  by_cases hf : ∃ x, f x = z
  · obtain ⟨x, rfl⟩ := hf
    rw [f.injective.extend_apply, Function.comp_apply, Function.comp_apply, exchange_left]
  rw [Function.extend_apply' _ _ _ hf, Function.comp_apply,
    exchange_outside _ _ _ _ (not_exists.mp hf) (not_exists.mp hg)]

/-- The exchange is the sum of pairs of opposite matrix units. -/
theorem exchange_eq_sum [DecidableEq V] :
    sitePermOp (α := α) (exchange f g hd) = ∑ a : V → α, ∑ b : V → α,
      placeAlong (X := fun _ ↦ α) f (single a b (1 : ℂ)) *
        placeAlong (X := fun _ ↦ α) g (single b a (1 : ℂ)) := by
  apply Matrix.ext_of_mulVec_single
  intro τ
  funext σ
  have he (b : V → α) : Function.extend f b σ ∘ g = σ ∘ g := by
    funext x
    exact Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hd y x hy)
  simp only [sitePermOp_mulVec, sum_mulVec, Finset.sum_apply, ← mulVec_mulVec,
    placed_unit_apply, he,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    extend_exchange f g hd]

variable {f g} [Fintype ι] {P : ι → Matrix (W → α) (W → α) ℂ}

include hd in
/-- A nonzero witness for closing a strip. Each test must miss at least one of the
exchanged regions. Their marginal expectations must coincide. -/
theorem Compatible.exchange_trace_ne_zero (h : Compatible P) (hr : (joint P).rank = 1)
    (hs : ∀ (i : ι) (A B : Matrix (V → α) (V → α) ℂ),
      Commute (P i) (placeAlong (X := fun _ ↦ α) f A) ∨
      Commute (P i) (placeAlong (X := fun _ ↦ α) g B))
    (he : ∀ A : Matrix (V → α) (V → α) ℂ,
      trace (joint P * placeAlong (X := fun _ ↦ α) f A) =
        trace (joint P * placeAlong (X := fun _ ↦ α) g A)) :
    trace (joint P * sitePermOp (exchange f g hd)) ≠ 0 := by
  classical
  let c (a b : V → α) :=
    trace (joint P * placeAlong (X := fun _ ↦ α) f (single a b (1 : ℂ)))
  have hs' (a b : V → α) : c b a = star (c a b) := by
    have hu : (joint P)ᴴ = joint P := h.isStarProjection.isSelfAdjoint
    dsimp only [c]
    rw [← trace_conjTranspose, conjTranspose_mul, hu, ← placeAlong_conjTranspose,
      conjTranspose_single, star_one, trace_mul_comm]
  have hw : trace (joint P * sitePermOp (exchange f g hd)) =
      ∑ a, ∑ b, c a b * star (c a b) := by
    rw [exchange_eq_sum, Finset.mul_sum, trace_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, trace_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← Matrix.mul_assoc, h.factor hr (fun i ↦ hs i _ _), ← he, ← hs' a b]
  rw [hw]
  intro hz
  have hc (a : V → α) (_ : a ∈ univ) : c a a = 0 := by
    have hp (x y : V → α) (_ : y ∈ univ) : 0 ≤ c x y * star (c x y) :=
      mul_star_self_nonneg _
    have ha := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ sum_nonneg (hp x))).mp hz a (mem_univ a)
    exact mul_star_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (hp a)).mp ha a (mem_univ a))
  have ht := sum_eq_zero hc
  dsimp only [c] at ht
  rw [← trace_sum, ← Finset.mul_sum, ← placeAlong_sum, Matrix.sum_single_one, placeAlong_one,
    Matrix.mul_one, trace_eq_rank_of_idempotent _ h.isStarProjection.isIdempotentElem, hr] at ht
  simp at ht

end TNLean.PEPS.CommutingTorus
