/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Regular.RegularRegionCoordinateTranslation
public import TNLean.PEPS.Injectivity.Charge.RegularWeightedOpenContraction
import TNLean.PEPS.Injectivity.Regular.RegularTwistedRegionProjectorCoordinates
import TNLean.PEPS.Injectivity.Regular.RegularPhysicalUnitaryTransport

/-!
# Charge parameter transport in actual accessible block coordinates

A selected reference register is multiplied by a selected cycle register.
Independent vertex translations commute with this permutation. On the literal
character-weighted contraction the charge parameter changes by right
multiplication with the inverse flux label, while the character is retained.
One unitary on the original physical region implements this controlled
reference-cycle operation on the actual incident-label contraction, selected
before the character, charge parameter, all actual bond operators and every
open boundary configuration.
Source: SCP10, arXiv:1001.3807, lines 2569–2581, using the accessible coordinates
of lines 1765–1920.

**Scope restriction (chosen finite block):** A spanning tree, one internal
charge bond and one non-tree flux bond are chosen. These auxiliary coordinate
identities and the local original-spin unitary are not the full geometric
charge–flux braid; see `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

@[expose] public section

open ManyBody (Edge)
noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
section
variable (R : Finset V) (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
/-- Multiply one reference coordinate by the selected cycle coordinate.
Source: SCP10, charge–flux action, lines 2569–2581. -/
def regularChargeFluxCoordinatePermutation (o : RegionVertex R) (e : RegionInternalEdge Γ R)
    (b : RegionCycleEdge Γ R T) :
    Equiv.Perm (RegularRegionCoordinates (Γ := Γ) (G := G) R T o) where
  toFun c := (c.1, (fun f => if f = e then c.2.2.2 b * c.2.1 f else c.2.1 f), c.2.2)
  invFun c := (c.1, (fun f => if f = e then (c.2.2.2 b)⁻¹ * c.2.1 f else c.2.1 f), c.2.2)
  left_inv c := by
    dsimp only
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext f
        by_cases h : f = e <;> simp [h]
      · rfl
  right_inv c := by
    dsimp only
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext f
        by_cases h : f = e <;> simp [h]
      · rfl
/-- Transport the charge–flux permutation to original incident physical labels.
Source: SCP10, lines 1765–1920 and 2569–2581. -/
def regularChargeFluxPhysicalPermutation
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T) :
    Equiv.Perm (RegionHalfEdgeConfig (Γ := Γ) G R) :=
  regularRegionCoordinatePhysicalPermutation R T hT htree o
    (regularChargeFluxCoordinatePermutation R T o e b)
omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] [DecidableRel T.Adj] in
private theorem coordinate_boundary (o : RegionVertex R) (e : RegionInternalEdge Γ R)
    (b : RegionCycleEdge Γ R T) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    (regularChargeFluxCoordinatePermutation R T o e b c).1 = c.1 := rfl
omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] [DecidableRel T.Adj] in
private theorem coordinate_cycle (o : RegionVertex R) (e : RegionInternalEdge Γ R)
    (b : RegionCycleEdge Γ R T) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    (regularChargeFluxCoordinatePermutation R T o e b c).2.2.2 = c.2.2.2 := rfl
omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] [DecidableRel T.Adj] in
private theorem coordinate_reference (o : RegionVertex R) (e : RegionInternalEdge Γ R)
    (b : RegionCycleEdge Γ R T) (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    (regularChargeFluxCoordinatePermutation R T o e b c).2.1 e = c.2.2.2 b * c.2.1 e := by
  exact ite_eq_left rfl
omit [Fintype G] [DecidableEq G] in
private theorem charge_cancel (χ : G → ℂ) (p z x a t k : G) (hz : z = x * t * x⁻¹) :
    χ ((p * k * t⁻¹ * k⁻¹) * (k * x⁻¹ * (z * a))) =
      χ (p * (k * x⁻¹ * a)) := by
  subst z
  congr 1
  group

/-- The transported flux at the selected charge endpoint, obtained from the
actual tree gauge and cycle residual. Source: SCP10, lines 2569–2581. -/
def regularChargeFluxParameter
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T) (u : Edge Γ → G) (p : G) : G :=
  let k := (regularRegionTreeGauge R T hT htree o u).val
  p * k ⟨e.val.val.1, e.property.1⟩ *
    (regularRegionTreeCycleResidual R T hT htree o u b)⁻¹ * (k ⟨e.val.val.1, e.property.1⟩)⁻¹

/-- A literal internal diagonal weight is evaluated on the reconstructed tail
label, including its actual tree background. Source: SCP10, lines 1765–1920
and charge–flux transport, lines 2569–2581. -/
theorem regularProjectorWeightedTwistedRegionMatrix_internalCharge_coordinates
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (u : Edge Γ → G) (χ : G → ℂ) (p : G) (e : RegionInternalEdge Γ R)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    let k := (regularRegionTreeGauge R T hT htree o u).val
    regularProjectorWeightedTwistedRegionMatrix R u
        (fun η => χ (p * η ⟨e.val, Or.inl e.property.1⟩))
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card * ∑ x : G,
        if c.1 = x • regularRegionBoundaryTransport R k u θ ∧
          c.2.2.2 = (fun f => x * regularRegionTreeCycleResidual R T hT htree o u f * x⁻¹)
        then χ (p * (k ⟨e.val.val.1, e.property.1⟩ * x⁻¹ * c.2.1 e)) else 0 := by
  dsimp only
  rw [regularProjectorWeightedTwistedRegionMatrix_coordinates]
  simp only [regularRegionTreeReferenceLabels, dite_eq_left e.property.1, dite_eq_left e.property.2]

/-- The literal weighted canonical contraction changes its parameter by the
actual transported residual, retaining every operator and boundary column.
Source: SCP10, charge–flux transport, lines 2569–2581. -/
theorem regularProjectorWeightedTwistedRegionMatrix_chargeFlux_coordinates
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T)
    (u : Edge Γ → G) (χ : G → ℂ) (p : G)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularProjectorWeightedTwistedRegionMatrix R u
        (fun η => χ (regularChargeFluxParameter R T hT htree o e b u p *
          η ⟨e.val, Or.inl e.property.1⟩))
        ((regularRegionCoordinatesEquiv R T hT htree o).symm
          (regularChargeFluxCoordinatePermutation R T o e b c)) θ =
      regularProjectorWeightedTwistedRegionMatrix R u
        (fun η => χ (p * η ⟨e.val, Or.inl e.property.1⟩))
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) θ := by
  rw [regularProjectorWeightedTwistedRegionMatrix_internalCharge_coordinates,
    regularProjectorWeightedTwistedRegionMatrix_internalCharge_coordinates]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  simp only [coordinate_boundary, coordinate_cycle, coordinate_reference]
  by_cases h : c.1 = x • regularRegionBoundaryTransport R
      (regularRegionTreeGauge R T hT htree o u).val u θ ∧
      c.2.2.2 = (fun f => x * regularRegionTreeCycleResidual R T hT htree o u f * x⁻¹)
  · simp only [h, regularChargeFluxParameter]
    exact charge_cancel χ p _ x _ _ _ rfl
  · simp only [h, ↓reduceIte]

/-- The native permutation acts on the actual weighted projector columns.
Source: SCP10, lines 2569–2581, with actual coordinates from lines 1765–1920. -/
theorem regularProjectorWeightedTwistedRegionMatrix_chargeFlux_mulVec
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T)
    (u : Edge Γ → G) (χ : G → ℂ) (p : G)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    Matrix.permMatrixHom (R := ℂ)
        (regularChargeFluxPhysicalPermutation R T hT htree o e b) *ᵥ
      (fun α => regularProjectorWeightedTwistedRegionMatrix R u
        (fun η => χ (p * η ⟨e.val, Or.inl e.property.1⟩)) α θ) =
      (fun α => regularProjectorWeightedTwistedRegionMatrix R u
        (fun η => χ (regularChargeFluxParameter R T hT htree o e b u p *
          η ⟨e.val, Or.inl e.property.1⟩)) α θ) := by
  funext α
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]
  have h := regularProjectorWeightedTwistedRegionMatrix_chargeFlux_coordinates
    R T hT htree o e b u χ p
    ((regularChargeFluxCoordinatePermutation R T o e b).symm
      ((regularRegionCoordinatesEquiv R T hT htree o) α)) θ
  simpa only [regularChargeFluxPhysicalPermutation, regularRegionCoordinatePhysicalPermutation,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.Perm.inv_def, Function.comp_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_symm] using h.symm

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] [DecidableRel T.Adj] in
/-- Independent vertex translations commute with the reference-cycle operation.
Source: SCP10, accessible coordinates, lines 1765–1920 and 2569–2581. -/
theorem regularChargeFluxCoordinatePermutation_coordinateTranslation (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T) (ℓ : RegionVertex R → G)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    regularChargeFluxCoordinatePermutation R T o e b
        (regularRegionCoordinateTranslation R T o ℓ c) =
      regularRegionCoordinateTranslation R T o ℓ
        (regularChargeFluxCoordinatePermutation R T o e b c) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext f
      change (if f = e then (ℓ o * c.2.2.2 b * (ℓ o)⁻¹) * (ℓ o * c.2.1 f)
        else ℓ o * c.2.1 f) = ℓ o * (if f = e then c.2.2.2 b * c.2.1 f else c.2.1 f)
      split_ifs <;> group
    · rfl
/-- The transported permutation preserves the actual local invariant projector.
Source: SCP10, accessible physical coordinates, lines 1765–1820. -/
theorem regularChargeFluxPhysicalPermutation_commute_localProjector
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T) :
    Commute (Matrix.permMatrixHom (R := ℂ)
      (regularChargeFluxPhysicalPermutation R T hT htree o e b))
      (regionPhysicalProductMatrix R
        (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))) := by
  exact regularRegionCoordinatePhysicalPermutation_commute_localProjector R T hT htree o
    (regularChargeFluxCoordinatePermutation R T o e b)
    (fun ℓ c => regularChargeFluxCoordinatePermutation_coordinateTranslation R T o e b ℓ c)

end

/-- One original-spin unitary changes the literal diagonal charge parameter by
right multiplication with the inverse transported residual, uniformly in every
actual bond assignment and weighted column.
Source: SCP10, lines 2569–2581; chosen finite-block specialization. -/
theorem exists_unitary_regularChargeFluxPhysicalTransport {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (T : SimpleGraph (RegionVertex R)) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RegionVertex R)
    (e : RegionInternalEdge Γ R) (b : RegionCycleEdge Γ R T) :
    ∃ W : Matrix (RegionVertex R → Fin d) (RegionVertex R → Fin d) ℂ,
      W ∈ Matrix.unitaryGroup (RegionVertex R → Fin d) ℂ ∧
      ∀ (u : Edge Γ → G) (χ : G → ℂ) (p : G)
        (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G),
        W *ᵥ regularWeightedOpenRegionWeight a R u
          (fun η => χ (p * η ⟨e.val, Or.inl e.property.1⟩)) θ =
        regularWeightedOpenRegionWeight a R u
          (fun η => χ (regularChargeFluxParameter R T hT htree o e b u p *
            η ⟨e.val, Or.inl e.property.1⟩)) θ := by
  classical
  let Q := Matrix.permMatrixHom (R := ℂ)
    (regularChargeFluxPhysicalPermutation (G := G) R T hT htree o e b)
  have hQ : Q ∈ Matrix.unitaryGroup (RegionHalfEdgeConfig (Γ := Γ) G R) ℂ :=
    (regularChargeFluxPhysicalPermutation (G := G) R T hT htree o e b)⁻¹
      |>.permMatrix_mem_unitaryGroup
  obtain ⟨W, hW, hWA⟩ := exists_unitary_regionPhysicalProductMatrix_mul_of_projector_commute
    a ha R Q hQ
    (regularChargeFluxPhysicalPermutation_commute_localProjector R T hT htree o e b).eq
  refine ⟨W, hW, ?_⟩
  intro u χ p θ
  have hcan := regularProjectorWeightedTwistedRegionMatrix_chargeFlux_mulVec
    R T hT htree o e b u χ p θ
  rw [← regionPhysicalMap_regularProjectorWeightedTwistedRegionMatrix a
      (fun v => (ha v).toIsGInjective),
    ← regionPhysicalMap_regularProjectorWeightedTwistedRegionMatrix a
      (fun v => (ha v).toIsGInjective)]
  change W *ᵥ (_ *ᵥ _) = _ *ᵥ _
  rw [Matrix.mulVec_mulVec, hWA, ← Matrix.mulVec_mulVec, hcan]

end TNLean.PEPS
