/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.FixedPoint.BondProductParentHamiltonian

/-!
# Continuity of independent-bond parent Hamiltonians

A continuous bond vector gives continuous local parent terms and a continuous
Hamiltonian on each finite chain. Applied to the normalized direct-sum bond,
this is the continuity assertion in Schuch–Pérez-García–Cirac,
arXiv:1010.3732, Section II.F.2, equation `eq:sym:omega-gamma`.
-/

@[expose] public section

namespace MPSTensor

/-- The complementary rank-one operator depends continuously on its bond vector.
Source: arXiv:1010.3732, Section II.F.2, `eq:sym:omega-gamma`. -/
theorem continuous_bondPenalty (q : ℕ) :
    Continuous (bondPenalty (q := q)) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.sub ((continuous_apply i).mul (continuous_apply j).star)

/-- Encoding the normalized bond by a single physical index preserves
continuity. Source: arXiv:1010.3732, Section II.F.2, `eq:sym:omega-gamma`. -/
theorem continuous_normalizedBondInterpolationVector {D₀ D₁ : ℕ}
    (h₀ : 0 < D₀) (h₁ : 0 < D₁) :
    Continuous (normalizedBondInterpolationVector D₀ D₁) := by
  apply continuous_pi
  intro x
  exact (continuous_apply _).comp
    ((continuous_apply _).comp (continuous_normalizedBondInterpolationMatrix h₀ h₁))

end MPSTensor
