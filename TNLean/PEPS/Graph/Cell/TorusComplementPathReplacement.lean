/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Cell.IntegerCellExteriorCollar
public import TNLean.PEPS.Graph.Holonomy.RegularRegionTreeWalk
public import TNLean.PEPS.Graph.Walk.TorusWalkWinding
public import Mathlib.Topology.Instances.AddCircle.Defs
import TNLean.PEPS.Graph.Cell.IntegerCellBoundaryContour
import TNLean.PEPS.Graph.Cell.TorusRegionExteriorCollar
import TNLean.PEPS.Graph.Cell.TorusExteriorPathApproximation
import TNLean.PEPS.Graph.Cell.TorusRegionBoundaryLift

/-!
# Complementary path replacement within the genuine exterior collar

The lifted endpoints of an interior boundary route belong to the exterior
integer-cell band. A continuous path between them in the genuine collar
projects outside the actual torus region and gives an induced-complement walk
with exactly the original route's crossing numbers.

**Scope restriction (simple torus graph):** Both torus periods are at least
three. The collar premises are explicit;
`TNLean.PEPS.Graph.DualHomotopy.TorusDualHomotopyAvoidance` derives them from simple
connectedness. See
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, exterior replacement
in the proof of Theorem 6.9, local source lines 1935–1990.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open Set

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]

local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- A genuine collar path replaces an interior boundary route by an actual
complement walk with the same seam crossing numbers. No group label or
holonomy identity is assumed. Source: SCP10, Theorem 6.9,
lines 1935–1990; auxiliary geometric path replacement. -/
private theorem exists_complementWalk_of_integerCollar_joined
    (R : Finset X) (L : {v // v ∈ R} → ℤ × ℤ) (hL : IsTorusRegionIntegerLift R L)
    (hπ : ∀ x ∈ integerExteriorCollar (Finset.univ.image L),
      torusRealProjection width height x ∉ torusRegionRealization R)
    (hjoin : ∀ a b : integerExteriorBand (Finset.univ.image L),
      JoinedIn (integerExteriorCollar (Finset.univ.image L))
        (integerCellCenter a.val) (integerCellCenter b.val))
    {v₀ v : {v // v ∈ R}}
    (p : ((Γₜ).induce (R : Set X)).Walk v₀ v)
    (w₀ w : {v // v ∈ Finset.univ \ R})
    (h₀ : (Γₜ).Adj v₀.val w₀.val) (h : (Γₜ).Adj v.val w.val) :
    ∃ q : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk w₀ w,
      torusWalkWinding (q.map ⟨Subtype.val, fun {_ _} h => h⟩) =
        torusWalkWinding
          ((SimpleGraph.Walk.cons h₀.symm (p.map ⟨Subtype.val, fun {_ _} h => h⟩)).append
            (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)) := by
  obtain ⟨a, b, ha, hb, hca, hcb, hw⟩ := exists_exterior_integerEndpoints_of_regionWalk
    hL p w₀.val w.val (Finset.mem_sdiff.mp w₀.property).2 (Finset.mem_sdiff.mp w.property).2 h₀ h
  have hc : integerCellCenter a ∈ integerExteriorCollar (Finset.univ.image L) ∧
      integerCellCenter b ∈ integerExteriorCollar (Finset.univ.image L) := by
    simpa only [integerExteriorCollar, integerCellCenter,
      integerClosedCellUnion_image_eq_torusRegionPlanarRealization] using And.intro hca hcb
  obtain ⟨γ, hγ⟩ := hjoin
    ⟨a, (integerCellCenter_mem_exteriorCollar_iff _ _).mp hc.1⟩
    ⟨b, (integerCellCenter_mem_exteriorCollar_iff _ _).mp hc.2⟩
  obtain ⟨q, hq⟩ := exists_complementWalk_of_exterior_planePath R w₀ w a b ha hb γ
    (fun t => hπ _ (hγ t))
  exact ⟨q, hq.trans hw.symm⟩

/-- Connectivity of the safe integer exterior graph supplies a genuine collar
path, hence an actual complementary walk with the same seam crossing numbers
as the interior boundary route. Source: SCP10, Theorem 6.9,
lines 1935–1990; auxiliary geometric path replacement. -/
theorem exists_complementWalk_of_integerExteriorCollarGraph_connected
    (R : Finset X) (L : {v // v ∈ R} → ℤ × ℤ) (hL : IsTorusRegionIntegerLift R L)
    (hπ : ∀ x ∈ integerExteriorCollar (Finset.univ.image L),
      torusRealProjection width height x ∉ torusRegionRealization R)
    (hconn : (integerExteriorCollarGraph (Finset.univ.image L)).Connected)
    {v₀ v : {v // v ∈ R}}
    (p : ((Γₜ).induce (R : Set X)).Walk v₀ v)
    (w₀ w : {v // v ∈ Finset.univ \ R})
    (h₀ : (Γₜ).Adj v₀.val w₀.val) (h : (Γₜ).Adj v.val w.val) :
    ∃ q : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk w₀ w,
      torusWalkWinding (q.map ⟨Subtype.val, fun {_ _} h => h⟩) =
        torusWalkWinding
          ((SimpleGraph.Walk.cons h₀.symm (p.map ⟨Subtype.val, fun {_ _} h => h⟩)).append
            (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)) := by
  exact exists_complementWalk_of_integerCollar_joined R L hL hπ
    (fun a b => joinedIn_integerExteriorCollar_of_reachable _ (hconn.preconnected a b))
    p w₀ w h₀ h

end TNLean.PEPS
