/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDouble

/-!
# The state of the primal quantum-double network

The primal tensor fixes its four virtual labels from the physical spins, so its contraction with
arbitrary bond matrices has one nonzero term. The labels at the two ends of every bond agree if and
only if the spins satisfy Gauss' law at every vertex of the original lattice. The coefficients of
the state follow in `labelledTorusStateCoeff_quantumDoublePrimal`.

## References

* arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex`, lines 2451–2457,
  equation `eq:app:tcode-rep-primal`.
-/

public section

open scoped Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G] [DecidableEq G]

/-- The labels at the two ends of the bonds that the physical spins prescribe. -/
private def primalBondEnds (σ : TorusVertex width height → G × G × G × G)
    (v : TorusVertex width height) : G × G × G × G :=
  ((quantumDoublePrimalLabels G (σ v)).2.1,
    (quantumDoublePrimalLabels G (σ (v.1 + 1, v.2))).2.2.2,
    (quantumDoublePrimalLabels G (σ (v.1, v.2 + 1))).2.2.1,
    (quantumDoublePrimalLabels G (σ v)).1)

/-- The primal network with bond matrices `Oh`, `Ov` is the product of their entries at the labels
that the physical spins prescribe. -/
theorem torusBondNetwork_quantumDoublePrimalTensor [Fintype G]
    (σ : TorusVertex width height → G × G × G × G)
    (Oh Ov : TorusVertex width height → Matrix G G ℂ) :
    torusBondNetwork (fun v c => quantumDoublePrimalTensor G
      c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) Oh Ov =
      ∏ v, Oh v (quantumDoublePrimalLabels G (σ (v.1 + 1, v.2))).2.2.2
          (quantumDoublePrimalLabels G (σ v)).2.1 *
        Ov v (quantumDoublePrimalLabels G (σ v)).1
          (quantumDoublePrimalLabels G (σ (v.1, v.2 + 1))).2.2.1 := by
  classical
  have hsite : ∀ v : TorusVertex width height,
      ((primalBondEnds σ v).2.2.2, (primalBondEnds σ v).1,
        (primalBondEnds σ (v.1, v.2 - 1)).2.2.1, (primalBondEnds σ (v.1 - 1, v.2)).2.1) =
        quantumDoublePrimalLabels G (σ v) := fun v => by simp [primalBondEnds]
  unfold torusBondNetwork
  rw [Finset.sum_eq_single (primalBondEnds σ)]
  · simp only [quantumDoublePrimalTensor, hsite, ite_true, Finset.prod_const_one, mul_one]
    rfl
  · intro β _ hβ
    have hbad : ∃ v, ((β v).2.2.2, (β v).1,
        (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1) ≠
        quantumDoublePrimalLabels G (σ v) := by
      by_contra h
      push Not at h
      apply hβ
      funext v
      have hv := h v
      have hr := h (v.1 + 1, v.2)
      have ht := h (v.1, v.2 + 1)
      exact Prod.ext (congrArg (fun c => c.2.1) hv)
        (Prod.ext (by simpa [primalBondEnds] using congrArg (fun c => c.2.2.2) hr)
          (Prod.ext (by simpa [primalBondEnds] using congrArg (fun c => c.2.2.1) ht)
            (congrArg Prod.fst hv)))
    obtain ⟨v, hv⟩ := hbad
    have hz : (∏ v, quantumDoublePrimalTensor G (β v).2.2.2 (β v).1 (β (v.1, v.2 - 1)).2.2.1
          (β (v.1 - 1, v.2)).2.1 (σ v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [quantumDoublePrimalTensor, hv])
    rw [hz, mul_zero]
  · simp

/-- **Gauss' law at the vertices of the original lattice.** The spins `(g₁, g₂, g₃, g₄)` of a site
are those of the four edges of a plaquette. The vertex between a site and its right neighbour meets
the edges `g₂, g₃` of the site and `g₁', g₄'` of the neighbour; the vertex between a site and the
one above it meets `g₁, g₂` of the site and `g₃', g₄'` of the other. Source: arXiv:2011.12127,
line 2452, `g₁ g₂ g₃⁻¹ g₄⁻¹ = 1`. -/
@[expose] def IsQuantumDoublePrimalGaussLaw (σ : TorusVertex width height → G × G × G × G) : Prop :=
  ∀ v : TorusVertex width height,
    (σ v).2.1 * (σ (v.1 + 1, v.2)).1 * (σ (v.1 + 1, v.2)).2.2.2⁻¹ * (σ v).2.2.1⁻¹ = 1 ∧
    (σ v).1 * (σ v).2.1 * (σ (v.1, v.2 + 1)).2.2.1⁻¹ * (σ (v.1, v.2 + 1)).2.2.2⁻¹ = 1

omit [NeZero width] [NeZero height] [DecidableEq G] in
/-- Gauss' law says that the labels which two neighbouring sites prescribe to their bond agree. -/
theorem isQuantumDoublePrimalGaussLaw_iff (σ : TorusVertex width height → G × G × G × G) :
    IsQuantumDoublePrimalGaussLaw σ ↔ ∀ v : TorusVertex width height,
      (quantumDoublePrimalLabels G (σ (v.1 + 1, v.2))).2.2.2 =
        (quantumDoublePrimalLabels G (σ v)).2.1 ∧
      (quantumDoublePrimalLabels G (σ (v.1, v.2 + 1))).2.2.1 =
        (quantumDoublePrimalLabels G (σ v)).1 := by
  refine forall_congr' fun v => and_congr ?_ ?_
  · rw [mul_inv_eq_one, mul_assoc (σ v).2.1]
    exact eq_inv_mul_iff_mul_eq.symm
  · rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact eq_comm

end TNLean.PEPS
