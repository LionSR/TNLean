/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Edge

/-!
# Vertices and bonds of a region of a graph

A finite region `R` of the vertices of a graph divides the bonds into four kinds: internal
bonds, with both endpoints in `R`; boundary bonds, with exactly one endpoint in `R`; and
outside bonds, with no endpoint in `R`. The incident bonds are the first two kinds together.
A spanning tree of the region leaves the cycle bonds: the internal bonds that are not in the
tree.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {V : Type*} [LinearOrder V] (Γ : SimpleGraph V)

/-- The vertices of the region `R`. -/
abbrev RegionVertex (R : Finset V) := {v : V // v ∈ R}

/-- The bonds with both endpoints in the region `R`. -/
abbrev RegionInternalEdge (R : Finset V) := {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}

/-- The bonds with exactly one endpoint in the region `R`. -/
abbrev RegionBoundaryEdge (R : Finset V) := {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}

/-- The bonds with at least one endpoint in the region `R`. -/
abbrev RegionIncidentEdge (R : Finset V) := {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e}

/-- The bonds with no endpoint in the region `R`. -/
abbrev RegionOutsideEdge (R : Finset V) := {e : Edge Γ // e.val.1 ∉ R ∧ e.val.2 ∉ R}

/-- The internal bonds of the region `R` outside a chosen tree of the region. -/
abbrev RegionCycleEdge (R : Finset V) (T : SimpleGraph (RegionVertex R)) :=
  {e : RegionInternalEdge Γ R //
    ¬ T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩}

end TNLean.PEPS
