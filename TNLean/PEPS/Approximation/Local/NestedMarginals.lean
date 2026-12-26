/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Sites.Subregion
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Reading a local test inside a data region

A test on a subset can be evaluated in the reduced data matrix. This identifies the
subtype coordinates used in the tile constraints with the original physical sites.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker InnerProductSpace

namespace TNLean.PEPS.Approximation

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Trace duality for a mixed regional density matrix and the placement of a local observable. -/
theorem trace_regionMatrix_mul (ρ : Matrix (Config X) (Config X) ℂ) (D : Finset V)
    (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    (regionMatrix ρ D * K).trace = (ρ * place D K).trace := by
  classical
  rw [regionMatrix, trace_partialTraceRight_mul, ← trace_submatrix_equiv (cutEquiv X D).symm
    (ρ * place D K), ← submatrix_mul_equiv _ _ _ (cutEquiv X D).symm]
  rw [show (place D K).submatrix (cutEquiv X D).symm (cutEquiv X D).symm = _ from
    cutOperator_place K]

omit [∀ v, DecidableEq (X v)] in
/-- Expectation of an observable on a physical test equals its expectation after first
restricting to the enclosing data region and then to the test within that region. -/
theorem trace_regionState_subregion_mul {R B : Finset V} (hRB : R ⊆ B)
    (u : EuclideanSpace ℂ (Config X))
    (K : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    (regionState u R * K).trace =
      (regionMatrix (regionState u B) (R.subtype (· ∈ B)) *
        reindex (subregionConfigEquiv hRB) (subregionConfigEquiv hRB) K).trace := by
  classical
  rw [trace_regionMatrix_mul, ← inner_place, ← inner_place]
  change _ = inner ℂ u (toEuclideanLin (place B (subregionPlace hRB K)) u)
  rw [place_subregionPlace]

omit [∀ v, DecidableEq (X v)] in
/-- Equality of the two data-state reductions on an embedded test implies equality of
the two original physical marginals on that test. -/
theorem regionState_eq_of_data_marginal {R B : Finset V} (hRB : R ⊆ B)
    (φ Ω : EuclideanSpace ℂ (Config X))
    (h : regionMatrix (regionState φ B) (R.subtype (· ∈ B)) =
      regionMatrix (regionState Ω B) (R.subtype (· ∈ B))) :
    regionState φ R = regionState Ω R := by
  classical
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro K
  rw [trace_regionState_subregion_mul hRB φ K, trace_regionState_subregion_mul hRB Ω K, h]

end TNLean.PEPS.Approximation
