/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.ShortList

/-!
# Purification of a mean marginal in a small physical register

The large system in this lemma is arbitrary. There is no requirement
on its entanglement, geometry, gap or size. The record capacity needed
in the new system depends only on the number of tested letters.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection


variable {B U V W T : Type} [Fintype B] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype W] [Fintype T] [Nonempty T] {q : ℕ}

/-- Keep a pure ket on the new sites, preserving the mean on all the
specified placements of the test. Each placement uses the same labels. -/
theorem exists_mean_ket [NeZero q] (e : B ↪ U) (g : B ↪ V)
    (w : T → W ↪ B) (hroom : records W q ≤ Fintype.card (Outcome e q))
    (ψ : Ket V q) :
    ∃ φ : Ket U q, ‖φ‖ = ‖ψ‖ ∧
      ∑ t, marginal ((w t).trans e) φ = ∑ t, marginal ((w t).trans g) ψ := by
  classical
  obtain ⟨I, iI, z, c, hi, hmean⟩ := short_list g w ψ
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le (hi.trans hroom)
  let read (σ : U → Fin q) : Outcome e q := fun v ↦ σ v.val
  let u := fun i ↦ c i • slice g ψ (z i)
  let φ : Ket U q := WithLp.toLp 2 fun σ ↦
    ∑ i, if read σ = tag i then u i (fun b ↦ σ (e b)) else 0
  have hs (s : Outcome e q) (x : B → Fin q) :
      slice e φ s x = ∑ i, if s = tag i then u i x else 0 := by
    have he : read (fill e s x) = s := funext fun v ↦ fill_out e s x v.property
    change (∑ i, if read (fill e s x) = tag i then u i (fun b ↦ fill e s x (e b)) else 0) = _
    simp only [he, fill_in]
  have ht : ∑ t, marginal ((w t).trans e) φ = ∑ t, marginal ((w t).trans g) ψ :=
    (Finset.sum_congr rfl fun t _ ↦ tagged_marginal e tag u φ hs (w t)).trans hmean
  exact ⟨φ, norm_eq_of_marginal_sum _ _ ht, ht⟩

end TNLean.PEPS.Approximation.Projection
