/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions

/-!
# The terms of a translation-invariant interaction on a ring

The terms of the interaction of a local operator on a ring are uniformly local, with constants that
do not depend on the length of the ring, and are linear in the local operator.

## Main results

* `ManyBody.isUniformlyLocal_translationInvariant`
* `ManyBody.exists_continuousLinearMap_translationInvariant_term`
-/

public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace ManyBody

open Fin.CommRing

/-- **A translation-invariant interaction on the ring is uniformly local.** The constants depend on
the range and on the norm of the local operator, and not on the length of the ring. -/
theorem isUniformlyLocal_translationInvariant {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    (hR : 1 ≤ R) {N : ℕ} [NeZero N] (h : Matrix (Fin R → α) (Fin R → α) ℂ) {b : ℝ}
    (hb : R * ‖h‖ ≤ b) :
    IsUniformlyLocal (SimpleGraph.cycleGraph N) (Interaction.translationInvariant N h)
      R R b 2 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := translationInvariant_uniformlyLocal (N := N) hR h
  refine ⟨h1, h2, h3, fun x ↦ (h4 x).trans hb, fun x r ↦ ?_⟩
  rw [pow_zero, mul_one]
  exact_mod_cast card_filter_edist_cycleGraph_eq_le x r

/-- At a fixed site of a ring, the term of a translation-invariant interaction is a continuous
linear function of the local operator. -/
theorem exists_continuousLinearMap_translationInvariant_term {α : Type*} [Fintype α]
    [DecidableEq α] (R : ℕ) {N : ℕ} [NeZero N] (i : Fin N) :
    ∃ L : Matrix (Fin R → α) (Fin R → α) ℂ →L[ℝ] Matrix (Fin N → α) (Fin N → α) ℂ,
      ∀ h, L h = (Interaction.translationInvariant N h).term i := by
  by_cases hR : R ≤ N
  · refine ⟨(LinearMap.toContinuousLinearMap (placeAlongHom (X := fun _ : Fin N ↦ α)
      (ringWindow hR i)).toAlgHom.toLinearMap).restrictScalars ℝ, fun h ↦ ?_⟩
    rw [Interaction.translationInvariant_term_of_le _ hR]
    rfl
  · exact ⟨0, fun h ↦ by rw [Interaction.translationInvariant_term_of_not_le _ hR]; rfl⟩

end ManyBody
