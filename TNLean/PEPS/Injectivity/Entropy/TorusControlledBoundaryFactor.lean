/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Regular.RegularControlledBoundaryFactor
public import TNLean.PEPS.Graph.Walk.TorusComplementCycleWords
public import TNLean.PEPS.Injectivity.Entropy.TorusRegionLiftCoordinates
public import TNLean.PEPS.Graph.Cell.TorusRegionRealization

/-!
# A common canonical cut factor from actual torus lift and winding data

The actual simply connected closed-cell realization supplies an integer lift,
which makes every region cycle residual trivial for commuting closure pairs.
Fixed actual complementary loops with the winding of the native boundary
routes supply the relative-word identities. Thus one complementary physical
unitary, chosen before all sectors and coefficients, separates a common normalized
maximally entangled factor and a common normalized region ancillary vector from
every coherent sum of the actual canonical cut contractions.

**Scope restriction (supplied complementary winding loops):** The torus graph has width and
height at least three, and the actual closed-cell region realization is simply connected. Two
spanning trees, boundary numbering, and complementary loops with matching winding are supplied.
See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`. No group-valued flatness,
relative-word identity, Gram formula, or tensor factorization is assumed.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807,
`Papers/1001.3807/paper_v3.tex`, lines 1935–1990 and 2043–2072.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- Coordinates of a torus cut: rooted spanning trees of the region `R` and of its complement, a
numbering of the `n + 1` boundary bonds, and for every boundary bond a closed walk in the
complement whose torus winding is that of the route through the two trees.
Source: SCP10, proof of Theorem 6.9, lines 1931–1990. -/
structure TorusCutCoordinates (R : Finset X) (n : ℕ) where
  /-- The spanning tree of the region. -/
  regionTree : SimpleGraph {v : X // v ∈ R}
  /-- The spanning tree of the complement. -/
  complTree : SimpleGraph {v : X // v ∈ Finset.univ \ R}
  regionTree_le : regionTree ≤ (Γₜ).induce (R : Set X)
  complTree_le : complTree ≤ (Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)
  regionTree_isTree : regionTree.IsTree
  complTree_isTree : complTree.IsTree
  /-- The root of the region. -/
  regionRoot : {v : X // v ∈ R}
  /-- The root of the complement. -/
  complRoot : {v : X // v ∈ Finset.univ \ R}
  /-- The numbering of the boundary bonds. -/
  boundaryEquiv : {f : Edge Γₜ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)
  /-- The closed walk in the complement attached to a boundary bond. -/
  loop : {f : Edge Γₜ // ManyBody.IsRegionBoundaryEdge R f} →
    ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk complRoot complRoot
  winding_loop : ∀ f, torusWalkWinding
      ((loop f).map (SimpleGraph.Embedding.induce
        ((Finset.univ \ R : Finset X) : Set X)).toHom) =
    torusWalkWinding (torusBoundaryTreeRoute R regionTree complTree regionTree_le complTree_le
      regionTree_isTree complTree_isTree complRoot (boundaryEquiv.symm 0) f)

/-- One physical unitary and two fixed normalized factors work for all coherent
finite sums of actual canonical torus cut contractions. Region flatness follows from actual
simple connectedness, and complement relative-word identities follow from the
supplied fixed geometric loops.
Source: SCP10, Theorem 6.9 argument, lines 1935–1990 and 2043–2072. -/
theorem exists_unitary_torusControlledBoundaryFactor_of_isSimplyConnected_and_winding
    (R : Finset X) (hSC : IsSimplyConnected (torusRegionRealization R))
    {n : ℕ} (K : TorusCutCoordinates R n)
    [DecidableRel K.regionTree.Adj] [DecidableRel K.complTree.Adj] :
    ∃ U : Matrix (RegionHalfEdgeConfig (Γ := Γₜ) G (Finset.univ \ R))
        (RegionHalfEdgeConfig (Γ := Γₜ) G (Finset.univ \ R)) ℂ,
      U ∈ Matrix.unitaryGroup (RegionHalfEdgeConfig (Γ := Γₜ) G (Finset.univ \ R)) ℂ ∧
      ∀ (I : Type*) [Fintype I] (pairs : I → G × G)
        (_hcomm : ∀ i, Commute (pairs i).1 (pairs i).2) (μ : I → ℂ)
        (cR : RegularRegionCoordinates (Γ := Γₜ) (G := G) R K.regionTree K.regionRoot)
        (cS : RegularRegionCoordinates (Γ := Γₜ) (G := G) (Finset.univ \ R) K.complTree
          K.complRoot),
        let A := fun j => cR.1 (K.boundaryEquiv.symm j)
        let B := fun j => cS.1 (regionBoundaryEdgeComplEquiv (G := Γₜ) R (K.boundaryEquiv.symm j))
        (∑ i, μ i * ∑ θ : {f : Edge Γₜ // ManyBody.IsRegionBoundaryEdge R f} → G,
          regularProjectorTwistedRegionMatrix R (torusClosureEdgeAssignment (pairs i).1 (pairs i).2)
              ((regularRegionCoordinatesEquiv R K.regionTree K.regionTree_le
                K.regionTree_isTree K.regionRoot).symm cR) θ *
            (U * regularProjectorTwistedRegionMatrix (Finset.univ \ R)
                (torusClosureEdgeAssignment (pairs i).1 (pairs i).2))
              ((regularRegionCoordinatesEquiv (Finset.univ \ R) K.complTree K.complTree_le
                K.complTree_isTree K.complRoot).symm cS)
              (fun f => θ ((regionBoundaryEdgeComplEquiv (G := Γₜ) R).symm f))) =
          Matrix.omegaVec (Fintype.card (Fin n → G))
            (Fintype.equivFin (Fin n → G) (regularBoundaryRelativeEquiv n A).2,
              Fintype.equivFin (Fin n → G) (regularBoundaryRelativeEquiv n B).2) *
          regularReferenceRegionAncilla (Γ := Γₜ) (G := G) R K.regionTree K.regionRoot (A 0, cR.2) *
          ((Real.sqrt (Fintype.card (Fin n → G) : ℝ) : ℂ) *
            (Real.sqrt (Fintype.card (G ×
              (({f : Edge Γₜ // f.val.1 ∈ R ∧ f.val.2 ∈ R} → G) ×
                RootedGroupLabels (G := G) K.regionRoot)) : ℝ) : ℂ) *
            ((Fintype.card G : ℂ)⁻¹ ^ R.card *
              (Fintype.card G : ℂ)⁻¹ ^ (Finset.univ \ R).card) *
            ∑ i, μ i * ∑ x : G, if cS.2.2.2 = (fun f => x *
              regularRegionTreeCycleResidual (Finset.univ \ R) K.complTree K.complTree_le
                K.complTree_isTree K.complRoot
                (torusClosureEdgeAssignment (pairs i).1 (pairs i).2) f * x⁻¹)
              then 1 else 0) := by
  classical
  obtain ⟨L, hL⟩ := exists_isTorusRegionIntegerLift_of_isSimplyConnected R hSC K.regionRoot
  let S := Finset.univ \ R
  let U := regularComplementWalkControlMatrix (G := G) R K.complTree K.complTree_le
    K.complTree_isTree K.complRoot
    (fun _ => K.complRoot) (fun _ => K.complRoot) K.loop
  refine ⟨U, regularComplementWalkControlMatrix_mem_unitaryGroup
    R K.complTree K.complTree_le K.complTree_isTree K.complRoot (fun _ =>
      K.complRoot) (fun _ => K.complRoot) K.loop, ?_⟩
  intro I _ pairs hcomm μ cR cS
  have hflat i := regularRegionTreeCycleResidual_torusClosure_eq_one hL K.regionTree
    K.regionTree_le K.regionTree_isTree K.regionRoot
    (pairs i).1 (pairs i).2 (hcomm i)
  have hrelative i := regularRegionCycleWord_eval_torusClosure_of_winding_eq R K.regionTree
    K.complTree K.regionTree_le K.complTree_le
    K.regionTree_isTree K.complTree_isTree K.regionRoot K.complRoot (K.boundaryEquiv.symm 0)
      K.loop K.winding_loop (pairs i).1 (pairs i).2 (hcomm i)
  have hfactor := regularControlledProjectorCutMatrix_sum_factorization
    R K.complTree K.complTree_le K.complTree_isTree K.complRoot (fun _ =>
      K.complRoot) (fun _ => K.complRoot) K.loop K.regionTree K.regionTree_le
      K.regionTree_isTree K.regionRoot
    (fun i => torusClosureEdgeAssignment (pairs i).1 (pairs i).2) μ
      K.boundaryEquiv hflat hrelative cR cS
  dsimp only at hfactor ⊢
  rw [← hfactor]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (μ i * ·)
  exact (regularControlledProjectorCutMatrix_eq_native_contraction
    R K.complTree K.complTree_le K.complTree_isTree K.complRoot (fun _ =>
      K.complRoot) (fun _ => K.complRoot) K.loop
    (regularRegionTreeGauge R K.regionTree K.regionTree_le K.regionTree_isTree K.regionRoot
      (torusClosureEdgeAssignment (pairs i).1 (pairs i).2)).val
    (torusClosureEdgeAssignment (pairs i).1 (pairs i).2)
    ((regularRegionCoordinatesEquiv R K.regionTree K.regionTree_le K.regionTree_isTree
      K.regionRoot).symm cR)
    ((regularRegionCoordinatesEquiv S K.complTree K.complTree_le K.complTree_isTree
      K.complRoot).symm cS)).symm

end TNLean.PEPS
