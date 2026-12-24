/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BoundaryTheorem
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.Lattice.SupDistance
public import QICLean.ManyBody.Sites.Dyadic.CellCounting

/-!
# The cut-clearance clause of the amplification proposition

The last assertion of Proposition 10.2 says that the graph neighborhood
`N_{2r}(S₀)` of the collar `S₀ = A ∩ T_L` stays inside the cut `A` once the ambient
target `T` is far from the cut endpoints `Z`. A walk of length at most `2r` from
`S₀` that leaves `A` crosses the cut at an endpoint within ambient distance
`L + 2r` of `T`; with the explicit clearance `L + 2r < dist_∞(T, Z)` this is
`ManyBody.graphNeighborhood_subset_of_cut_clearance`. This module derives the clause from the
source clearance `L + n^β` at all large scales, uniformly in the domain, the cut and
the target. Consequently the amplification proposition reduces to its radius and
information bounds.

## Main statements

* `graphNeighborhood_collar_subset_of_threshold_le`: the clause from a named threshold on.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, Proposition 10.2 (`prop:amplification`),
  `09-amplification.tex` lines 289–295, `eq:amplification-cut-clearance`, and
  the last paragraph of its proof, lines 563–575.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (graphNeighborhood_subset_of_cut_clearance)

section AmplificationCutClearance

open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace PlaneInteraction supDist)

open ManyBody (planeDomainGraph edgeBoundary graphNeighborhood ambientDilation)

namespace TNLean.PEPS.AreaLaw

/-- **The cut-clearance clause of Proposition 10.2, with an explicit threshold.** For every
radius constant `C`, at every scale `n ≥ Exponents.collarRadiusThreshold C 1` and for every
radius `r ≤ C n^((1-ε)/α)`, the clearance `dist_∞(T, Z) > L + n^β` of
`eq:amplification-cut-clearance` gives `N_{2r}(S₀) ⊆ A`, where `L = ⌊n^(1-ε)⌋` and
`S₀ = A ∩ T_L`. Source: `09-amplification.tex`, lines 289–295 and 563–575. -/
theorem graphNeighborhood_collar_subset_of_threshold_le (C : ℝ) {n : ℕ}
    (hn : Exponents.collarRadiusThreshold C 1 ≤ n) (r : ℕ)
    (hr : (r : ℝ) ≤ C * (n : ℝ) ^ (Exponents.radiusExponent : ℝ))
    (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ) (T : Finset (ℤ × ℤ))
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ A,
      (⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊ : ℝ) +
          (n : ℝ) ^ (Exponents.beta : ℝ) <
        ((supDist t z : ℤ) : ℝ)) :
    graphNeighborhood (planeDomainGraph Λ)
        (A.filter fun x ↦ x.val ∈ ambientDilation T
          ⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊) (2 * r) ⊆ A := by
  refine (graphNeighborhood_subset_of_cut_clearance Λ T A _ (2 * r) ?_).trans
    (Finset.filter_subset _ _)
  intro t ht z hz
  have hsmall := Exponents.collar_radius_lt_of_collarRadiusThreshold_le one_pos hn r hr
  have hL : (0 : ℝ) ≤
      (⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊ : ℝ) := Nat.cast_nonneg _
  have hlt : ((⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊ + 2 * r : ℕ) : ℝ) <
      ((supDist t z : ℤ) : ℝ) := by
    have hc := hclear t ht z hz
    push_cast at hc ⊢
    linarith only [hc, hsmall, hL]
  exact_mod_cast hlt

end TNLean.PEPS.AreaLaw

end AmplificationCutClearance
