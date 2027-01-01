/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Dilation
public import TNLean.PEPS.Approximation.TorusPreparation.Pairs
public import TNLean.PEPS.Approximation.TorusSeams.First

/-!
# Placing tests on the separate registers

Labels outside a tested region cannot affect the operator.
A test on the second register acts only on that factor.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

theorem place_agree (h : ∀ v ∈ B, f v = g v)
    (M : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ) :
    placeAlong (X := Qudits W q) f (place B M) =
      placeAlong (X := Qudits W q) g (place B M) := by
  have he : (Embedding.subtype (· ∈ B)).trans f = (Embedding.subtype (· ∈ B)).trans g :=
    Embedding.ext fun v ↦ h v v.property
  rw [← placeAlong_subtype, placeAlong_placeAlong, placeAlong_placeAlong, he]

theorem second_action (M : Matrix (V → Fin q) (V → Fin q) ℂ)
    (u v : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (placeAlong (X := Qudits (V ⊕ V) q) Embedding.inr M) (pairState u v) =
      pairState u (toEuclideanLin M v) := by
  ext c
  let a := fun b : V → Fin q ↦ Sum.elim (c ∘ Sum.inl) b
  have ha : ∀ b w, (∀ v, Sum.inr v ≠ w) → a b w = c w := by
    rintro b (w | w) h
    · rfl
    · exact absurd rfl (h w)
  refine (placeAlong_mulVec_apply_of (X := Qudits (V ⊕ V) q) Embedding.inr M
    (pairState u v).ofLp c a (fun _ _ ↦ rfl) ha).trans ?_
  change (∑ b, M (c ∘ Sum.inr) b * (u (c ∘ Sum.inl) * v b)) =
    u (c ∘ Sum.inl) * (∑ b, M (c ∘ Sum.inr) b * v b)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem BellOn.second {z : EuclideanSpace ℂ (W → Fin q)} (hb : BellOn f g B x) :
    BellOn (f.trans Embedding.inr) (g.trans Embedding.inr) B (pairState z x) := by
  intro M
  rw [← placeAlong_placeAlong, ← placeAlong_placeAlong, second_action, second_action, hb M]

end TNLean.PEPS.TorusPreparation
