/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Flux.TorusTranslatedFluxCreation
import TNLean.PEPS.Injectivity.Flux.RegularTwoCycleFluxMove
import TNLean.PEPS.Injectivity.TorusSector.TorusIncidentGInjectivity
import TNLean.PEPS.Graph.Region.InjectiveRegion
import TNLean.PEPS.Graph.Torus.TorusSingletonRegion

/-!
# Local operations create only the chargeless superposition of flux pairs

A linear operation on the spins of a region is applied to a network without fluxes, and its result
is a superposition `∑ h, c h |h⟩` of the networks with the group element `h` inserted on one bond of
the region, with coefficients that do not depend on the state outside the region. Then `c` is
constant on conjugacy classes. This is the footnote to Theorem 6.17 of arXiv:1001.3807: only the
equal-weight superposition of the fluxes of a conjugacy class can be created locally.

A common left translation by `x` of the labels on the boundary of the region does not change the
network without fluxes, and it changes the network with insertion `h` into the one with insertion
`x⁻¹ h x`. Every operation inside the region commutes with this translation, which is the
conservation of the charge.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.17 and its footnote, lines 2304–2313.
-/

public section

open ManyBody (Edge)
open scoped BigOperators Matrix

namespace TNLean.PEPS

section Region

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] {d : ℕ}
variable (R : Finset V) (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]

/-- The column of the canonical contraction with insertion `t` on `e`, in the coordinates in which
the boundary labels are the constant `y` and the label of `e` is `s`. -/
private theorem canonical_column [DecidableEq G]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionCycleEdge Γ R T) (hB : Nonempty {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f})
    (t x y s : G) :
    regularProjectorTwistedRegionMatrix R
        (regularTreeCycleAssignment R T fun f ↦ if f = e then t else 1)
        ((regularRegionCoordinatesEquiv R T hT htree o).symm
          (fun _ ↦ y, 1, ⟨fun _ ↦ 1, rfl⟩, fun f ↦ if f = e then s else 1)) (fun _ ↦ x) =
      (Fintype.card G : ℂ)⁻¹ ^ R.card *
        if s = y * x⁻¹ * t * (y * x⁻¹)⁻¹ then 1 else 0 := by
  classical
  rw [regularProjectorTwistedRegionMatrix_treeCycleAssignment_coordinates]
  congr 1
  rw [Finset.sum_eq_single (y * x⁻¹)]
  · refine if_congr ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩ rfl rfl
    · simpa using congrFun h.2 e
    · funext; simp
    · funext f
      by_cases hf : f = e <;> simp [hf, h]
  · intro z _ hz
    refine ite_eq_right fun h ↦ hz ?_
    obtain ⟨f⟩ := hB
    exact eq_mul_inv_of_mul_eq (congrFun h.1 f).symm
  · simp

private theorem vacuum_column_translate [DecidableEq G]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R) (x : G)
    (α : RegionHalfEdgeConfig (Γ := Γ) G R) :
    regularProjectorTwistedRegionMatrix R (regularTreeCycleAssignment R T fun _ ↦ (1 : G)) α
        (fun _ ↦ x) =
      regularProjectorTwistedRegionMatrix R (regularTreeCycleAssignment R T fun _ ↦ (1 : G)) α
        (fun _ ↦ 1) := by
  classical
  obtain ⟨c, rfl⟩ := (regularRegionCoordinatesEquiv R T hT htree o).symm.surjective α
  rw [regularProjectorTwistedRegionMatrix_treeCycleAssignment_coordinates,
    regularProjectorTwistedRegionMatrix_treeCycleAssignment_coordinates]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun z ↦ by simp

/-- **Only class functions of the flux can be created locally.** Suppose that an operator on the
spins of a region turns the network without fluxes into the superposition `∑ h, c h |h⟩` of the
networks with `h` inserted on one bond of the region, for every configuration of the bonds leaving
the region. Then `c` is constant on conjugacy classes. Source: arXiv:1001.3807, footnote to
Theorem 6.17, lines 2310–2313. -/
theorem fluxSuperposition_conj_eq_of_regionOperator
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (e : RegionCycleEdge Γ R T)
    (hB : Nonempty {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f})
    (W : Matrix (RegionVertex R → Fin d) (RegionVertex R → Fin d) ℂ) (c : G → ℂ)
    (hW : ∀ θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G,
      W *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite a
          (regularTreeCycleAssignment R T fun _ ↦ 1))) R (fun f ↦ Fintype.equivFin G (θ f)) =
        ∑ h, c h • openRegionWeight (groupBondTensor (regularTwistedSite a
          (regularTreeCycleAssignment R T fun f ↦ if f = e then h else 1))) R
          (fun f ↦ Fintype.equivFin G (θ f)))
    (x h : G) : c (x * h * x⁻¹) = c h := by
  classical
  let o : RegionVertex R := ⟨e.val.val.val.1, e.val.property.1⟩
  obtain ⟨F, hF⟩ := exists_regularProjectorTwistedRegionMatrix_of_isGInjective a ha
  have hvac : openRegionWeight (groupBondTensor (regularTwistedSite a
        (regularTreeCycleAssignment R T fun _ ↦ 1))) R (fun _ ↦ Fintype.equivFin G x) =
      openRegionWeight (groupBondTensor (regularTwistedSite a
        (regularTreeCycleAssignment R T fun _ ↦ 1))) R (fun _ ↦ Fintype.equivFin G 1) := by
    rw [← regionPhysicalMap_regularProjectorTwistedRegionMatrix a ha R _ (fun _ ↦ x),
      ← regionPhysicalMap_regularProjectorTwistedRegionMatrix a ha R _ (fun _ ↦ 1)]
    exact congrArg _ (funext (vacuum_column_translate R T hT htree o x))
  have hsum := (hW fun _ ↦ x).symm.trans ((congrArg (W *ᵥ ·) hvac).trans (hW fun _ ↦ 1))
  have hcol := congrFun (congrArg (regionPhysicalMap R F) hsum)
    ((regularRegionCoordinatesEquiv R T hT htree o).symm
      (fun _ ↦ x, 1, ⟨fun _ ↦ 1, rfl⟩, fun f ↦ if f = e then x * h * x⁻¹ else 1))
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hF,
    canonical_column R T hT htree o e hB] at hcol
  have hN : (Fintype.card G : ℂ)⁻¹ ^ R.card ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  simpa [mul_left_comm (c _), ← Finset.mul_sum, hN, eq_comm (a := x * h * x⁻¹)] using hcol

end Region

section Torus

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (3 < width)] [Fact (2 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

local notation "R" => translatedTwoPlaquetteRegion

/-- **Other superpositions of flux pairs cannot be created locally.** On the torus, let an operator
on the six spins around two adjacent plaquettes turn the network without fluxes into
`∑ h, c h |(h, h⁻¹)⟩`, for every configuration of the bonds leaving the six spins. Then the
coefficients agree on each conjugacy class, so the state is a combination of the equal-weight
superpositions of Theorem 6.17. Source: arXiv:1001.3807, footnote to Theorem 6.17,
lines 2310–2313. -/
theorem IsGInjective.torusFluxPairSuperposition_conj_eq
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (v : TorusVertex width height)
    (W : Matrix ({x : TorusVertex width height // x ∈ R v} → Fin d)
      ({x : TorusVertex width height // x ∈ R v} → Fin d) ℂ) (c : G → ℂ)
    (hW : ∀ θ : {e : Edge (torusGraph width height) // ManyBody.IsRegionBoundaryEdge (R v) e} → G,
      W *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a) (fun _ ↦ 1)))
          (R v) (fun f ↦ Fintype.equivFin G (θ f)) =
        ∑ h, c h • openRegionWeight (groupBondTensor (regularTwistedSite
          (torusIncidentSite (width := width) (height := height) a)
          (torusPlaquetteSideInsertion v 1 h))) (R v) (fun f ↦ Fintype.equivFin G (θ f)))
    (x h : G) : c (x * h * x⁻¹) = c h := by
  classical
  have hB : Nonempty {e : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (R v) e} := by
    refine nonempty_regionBoundaryEdge_of_connected torusGraph_connected
      (Finset.card_pos.mp (by rw [translatedTwoPlaquetteRegion_card]; norm_num)) fun huniv ↦ ?_
    have hcard := translatedTwoPlaquetteRegion_card v
    rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hcard
    have hw : 3 < width := Fact.out
    have hh : 2 < height := Fact.out
    nlinarith
  have hone : regularTreeCycleAssignment (Γ := torusGraph width height) (R v)
      (translatedTwoPlaquetteTree v) (fun _ ↦ (1 : G)) = fun _ ↦ 1 := by
    funext e
    simp [regularTreeCycleAssignment]
  have hinv : Function.Involutive (torusSharedFluxOrderedElement (G := G) v) := fun h ↦ by
    unfold torusSharedFluxOrderedElement
    split_ifs <;> simp
  have key := fluxSuperposition_conj_eq_of_regionOperator (R v) (translatedTwoPlaquetteTree v)
    (torusIncidentSite (width := width) (height := height) a)
    (fun y ↦ ha.isGInjective_torusIncidentSite y)
    (translatedTwoPlaquetteTree_le v) (translatedTwoPlaquetteTree_isTree v)
    (translatedTwoPlaquetteCycleBond v 1) hB W (c ∘ torusSharedFluxOrderedElement v)
    (fun θ ↦ by
      rw [hone, hW θ]
      refine Fintype.sum_equiv hinv.toPerm _ _ fun h ↦ ?_
      rw [torusSharedPlaquetteInsertion_eq_treeCycleAssignment]
      simp [hinv h]) x (torusSharedFluxOrderedElement v h)
  simp only [Function.comp_apply, hinv h] at key
  rw [← key]
  congr 1
  unfold torusSharedFluxOrderedElement
  split_ifs <;> simp [mul_assoc]

end Torus

end TNLean.PEPS
