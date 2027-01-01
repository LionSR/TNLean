/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Bell
public import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# Concrete Bell pairs on the spin registers

Reindex QICLean's maximally entangled vector by two strings of
spins. Its pull-through identity holds on every subset of sites.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

noncomputable def strings (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :
    (V ⊕ V → Fin q) ≃ Fin (Fintype.card (V → Fin q)) × Fin (Fintype.card (V → Fin q)) :=
  (Equiv.sumArrowEquivProdArrow V V (Fin q)).trans
    ((Fintype.equivFin _).prodCongr (Fintype.equivFin _))

/-- A Bell pair at every site. -/
noncomputable def pairs (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :
    EuclideanSpace ℂ (V ⊕ V → Fin q) :=
  WithLp.toLp 2 fun c ↦ omegaVec _ (strings V q c)

theorem pairs_apply (c : V ⊕ V → Fin q) : pairs V q c =
    if c ∘ Sum.inl = c ∘ Sum.inr then (1 : ℂ) / ↑(√(Fintype.card (V → Fin q) : ℝ)) else 0 := by
  change omegaVec _ ((Fintype.equivFin _) (c ∘ Sum.inl), (Fintype.equivFin _) (c ∘ Sum.inr)) = _
  simp only [omegaVec_apply, EmbeddingLike.apply_eq_iff_eq]

theorem norm_pairs [NeZero q] : ‖pairs V q‖ = 1 := by
  have hs : ⟪pairs V q, pairs V q⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    let d := Fintype.card (V → Fin q)
    have he : omegaVec d ⬝ᵥ star (omegaVec d) = 1 := by
      rw [star_omegaVec, omegaVec_dotProduct_self Fintype.card_pos]
    exact ((strings V q).sum_comp (fun c ↦ omegaVec d c * star (omegaVec d c))).trans he
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hs
  have ht : ‖pairs V q‖ ^ 2 = 1 := by exact_mod_cast hs
  nlinarith [norm_nonneg (pairs V q)]

theorem transpose_place (B : Finset V)
    (M : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ) :
    place B Mᵀ = (place B M)ᵀ := by
  ext a b
  rw [transpose_apply, place_apply, place_apply, transpose_apply]
  exact if_congr (by simp only [eq_comm]) rfl rfl

theorem pairs_transpose (M : Matrix (V → Fin q) (V → Fin q) ℂ) :
    toEuclideanLin (placeAlong (X := Qudits (V ⊕ V) q) Embedding.inl M) (pairs V q) =
      toEuclideanLin (placeAlong (X := Qudits (V ⊕ V) q) Embedding.inr Mᵀ) (pairs V q) := by
  ext c
  let L := fun a : V → Fin q ↦ Sum.elim a (c ∘ Sum.inr)
  let R := fun a : V → Fin q ↦ Sum.elim (c ∘ Sum.inl) a
  have hl : ∀ a v, (∀ u, Sum.inl u ≠ v) → L a v = c v := by
    rintro a (v | v) h
    · exact absurd rfl (h v)
    · rfl
  have hr : ∀ a v, (∀ u, Sum.inr u ≠ v) → R a v = c v := by
    rintro a (v | v) h
    · rfl
    · exact absurd rfl (h v)
  refine (placeAlong_mulVec_apply_of (X := Qudits (V ⊕ V) q) Embedding.inl M
    (pairs V q).ofLp c L (fun _ _ ↦ rfl) hl).trans ?_
  refine Eq.trans ?_ (placeAlong_mulVec_apply_of (X := Qudits (V ⊕ V) q) Embedding.inr Mᵀ
    (pairs V q).ofLp c R (fun _ _ ↦ rfl) hr).symm
  have hL (a : V → Fin q) : L a ∘ Sum.inl = a ∧ L a ∘ Sum.inr = c ∘ Sum.inr := ⟨rfl, rfl⟩
  have hR (a : V → Fin q) : R a ∘ Sum.inl = c ∘ Sum.inl ∧ R a ∘ Sum.inr = a := ⟨rfl, rfl⟩
  simp only [pairs_apply, (hL _).1, (hL _).2, (hR _).1, (hR _).2,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, transpose_apply]
  rfl

theorem pairs_BellOn (B : Finset V) : BellOn Embedding.inl Embedding.inr B (pairs V q) := by
  intro M
  rw [transpose_place]
  exact pairs_transpose (place B M)

end TNLean.PEPS.TorusPreparation
