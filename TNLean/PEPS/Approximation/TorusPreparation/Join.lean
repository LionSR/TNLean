/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Prepared

/-!
# A weak join on two separated seams

The operator realizing the lower bound of `Prepared.cycle` is
a flat physical cycle followed (in multiplication order) by two
disjoint seam corrections. The result keeps its expression in
terms of the original gates.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {A B C : Finset V} {u : EuclideanSpace ℂ (V → Fin q)} {l : List (Piece V)}

open TorusExtension

variable {G : Piece V → Matrix (Registers V → Fin q) (Registers V → Fin q) ℂ}
  {z : EuclideanSpace ℂ (Registers V → Fin q)} {D : ℝ}

variable {Y S T : Finset V} {r : List (Piece V)}

private theorem local_layer (hg : Gates (physical A C) (partner V) l G)
    (hs : ∀ i ∈ l, i.support ⊆ S) (k : ℕ) :
    LocalGate (across (Fin k) (back (physical A C) (partner V) S)) (layer (Fin k) l G) :=
  ⟨layer_unitary _ (fun i hi ↦ (hg i hi).1), layer_support _
    (fun i hi ↦ supportedOperators_mono (footprint_subset (hs i hi)) (hg i hi).2)⟩

/-- An exact factorization. The first correction includes the idle
auxiliary registers. Its physical sites are exactly bounded by `S`,
and the second correction has physical support contained in `T`. -/
theorem Prepared.factor (h : Prepared u A C (l ++ r) D G z)
    (hs : ∀ i ∈ l, i.support ⊆ S) (ht : ∀ i ∈ r, i.support ⊆ T)
    (hd : Disjoint S T) (hy : ∀ v ∉ S ∪ T, v ∈ A ↔ v ∈ Y)
    (k : ℕ) [NeZero k] :
    ∃ P Q, LocalGate (across (Fin k) (front (physical A C) (partner V) S T)) P ∧
      LocalGate (across (Fin k) (back (physical A C) (partner V) T)) Q ∧
      dressed k (l ++ r) G = rotate q k (Y.map (physical A C)) * P * Q := by
  have hl : Gates (physical A C) (partner V) l G :=
    fun i hi ↦ h.gates i (List.mem_append_left _ hi)
  have hr : Gates (physical A C) (partner V) r G :=
    fun i hi ↦ h.gates i (List.mem_append_right _ hi)
  have hf := (local_layer hl hs k).mono (across_subset _
    (front_contains (register_disjoint A C) hd))
  have hb := local_layer hr ht k
  have he : layer (Fin k) (l ++ r) G = layer (Fin k) l G * layer (Fin k) r G := by
    simp only [layer, List.map_append, List.prod_append]
  rw [dressed, he]
  exact two_seams hf hb (front_back hd) (flat_off_zones hy)

/-- The two cuts can be tested against each other with no loss from
the spectator registers. This is the separated form of the overlap. -/
theorem Prepared.join [NeZero q] (h : Prepared u A C (l ++ r) D G z)
    (hs : ∀ i ∈ l, i.support ⊆ S) (ht : ∀ i ∈ r, i.support ⊆ T)
    (hd : Disjoint S T) (hy : ∀ v ∉ S ∪ T, v ∈ A ↔ v ∈ Y)
    (k : ℕ) [NeZero k] :
    ∃ P Q, LocalGate (across (Fin k) (front (physical A C) (partner V) S T)) P ∧
      LocalGate (across (Fin k) (back (physical A C) (partner V) T)) Q ∧
      dressed k (l ++ r) G = rotate q k (Y.map (physical A C)) * P * Q ∧
      Real.exp (-(k : ℝ) * D) ≤
        (⟪toEuclideanLin (rotate q k (Y.map (physical A C)) * P * Q)
          (copies (Fin k) z), copies (Fin k) z⟫_ℂ).re := by
  obtain ⟨P, Q, hp, hq, he⟩ := h.factor hs ht hd hy k
  exact ⟨P, Q, hp, hq, he, he ▸ h.cycle k⟩

end TNLean.PEPS.TorusPreparation
