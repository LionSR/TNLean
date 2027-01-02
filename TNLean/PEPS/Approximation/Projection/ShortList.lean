/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Compression
public import TNLean.PEPS.Approximation.Projection.MarginalBounds

/-!
# Exact preservation of the average over many test placements

Compress the list of all product outcomes on discarded spins. Its
length bound depends only on the test, even though the same outcome
must supply a ket for all test placements.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {B V W T : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
  [Fintype W] [Fintype T] {q : ℕ}

/-- At most `records W q` outcomes suffice to recover the sum of the marginals
on a whole family of translated copies. -/
theorem short_list [NeZero q] (e : B ↪ V) (w : T → W ↪ B) (ψ : Ket V q) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Outcome e q) (c : I → ℂ),
      Fintype.card I ≤ records W q ∧
      ∑ t, ∑ i, marginal (w t) (c i • slice e ψ (z i)) =
        ∑ t, marginal ((w t).trans e) ψ := by
  let f (a : Outcome e q) := ∑ t, marginal (w t) (slice e ψ a)
  obtain ⟨I, iI, z, c, hi, hc⟩ := compress_densities f
  refine ⟨I, iI, z, c, hi, ?_⟩
  simp only [marginal_smul, marginal_trans]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simpa only [f, Finset.smul_sum] using hc

/-- Distinct physical words label the columns of the cut matrix. -/
theorem tagged_marginal {I : Type} [Fintype I] {U : Type} [Fintype U] [DecidableEq U]
    (e : B ↪ U) (tag : I ↪ Outcome e q) (u : I → Ket B q) (ψ : Ket U q)
    (h : ∀ s x, slice e ψ s x = ∑ i, if s = tag i then u i x else 0)
    (w : W ↪ B) :
    marginal (w.trans e) ψ = ∑ i, marginal w (u i) := by
  classical
  rw [marginal_trans]
  symm
  refine Fintype.sum_of_injective tag tag.injective _ _ ?_ ?_
  · intro s hs
    have h0 : slice e ψ s = 0 := by
      apply PiLp.ext
      intro x
      rw [h]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun he ↦ hs ⟨i, he.symm⟩)
    rw [h0, marginal_zero]
  · intro i
    have hi : slice e ψ (tag i) = u i := by
      apply PiLp.ext
      intro x
      rw [h]
      simp [tag.injective.eq_iff]
    rw [hi]

end TNLean.PEPS.Approximation.Projection
