/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Homogeneity
public import TNLean.PEPS.Approximation.Projection.FoldedInteraction

/-!
# A folded torus ground line satisfies the open-square hypotheses

The cost parameters depend on the interaction window, the term norm
and the original gap. In particular, the turning points of the fold
do not require local spectral hypotheses.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

open scoped Matrix.Norms.L2Operator

variable {k m q : ℕ} [NeZero m] {J Δ : ℝ} {hs : k ≤ 2 * m}
  {h : Density (Point k) q} {Ω : Ket (Site (2 * m)) q}

/-- Apply the range-preserving permutation to the actual translated interaction. -/
theorem Ground.fold (hg : Ground hs h Δ Ω) (hk : 0 < k) (hJ : 0 < J)
    (hh : h.IsHermitian) (hn : ‖h‖ ≤ J) :
    IsRangeSquareGroundState (q ^ 4) (4 * k) (4 * (k : ℝ) ^ 2 * J) Δ m
      (Fold.ket m q Ω) := by
  obtain ⟨hΩ, E, hgap, hline⟩ := hg
  refine Fold.range_ground (q := q) hk hs (model hs h) hJ ?_ ?_ hΩ hgap hline
  · exact Interaction.isHermitian_ofPlaceAlong_term (Fold.window hs) (h := fun _ ↦ h)
      (fun _ ↦ hh)
  · intro x
    exact (Interaction.norm_ofPlaceAlong_term_le (Fold.window hs) (fun _ ↦ h) x).trans hn

end TNLean.PEPS.Approximation.Projection
