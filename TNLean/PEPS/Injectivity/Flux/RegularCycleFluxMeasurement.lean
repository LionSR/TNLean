/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import TNLean.PEPS.Graph.Holonomy.RegularRegionCycleHolonomy
public import TNLean.PEPS.Injectivity.Regular.RegularProjectorTwistedRegion
import TNLean.PEPS.Injectivity.GInjective.PhysicalProjectionFamily
import TNLean.PEPS.Injectivity.Regular.RegularTwistedRegionProjectorCoordinates
import TNLean.PEPS.Injectivity.Regular.RegularRegionCoordinateTranslation
import QICLean.Algebra.MonoidAux
import TNLean.PEPS.Injectivity.Regular.RegularPhysicalUnitaryTransport

/-!
# Physical conjugacy-class measurement on a regular block cycle

Fix a connected regular block, a spanning tree, and one remaining cycle edge.
The exposed physical cycle label is a conjugate of the residual group element
of the actual inserted bond operators. The diagonal conjugacy-class detectors
commute with the product local averaging projector. Their transport through
the original G-isometric physical maps gives mutually orthogonal positive
projections. The orthogonal complement of the used physical range supplies an
additional outcome, so the measurement is complete on the entire local space.
Every actual twisted block column has exactly the class of its cycle residual
as its measurement outcome, independently of the crossing labels.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, proof of Theorem 6.15,
`thm:anyons:detect-fluxons`, local source lines 2217–2267. The calculation there
measures `a b⁻¹ = x g x⁻¹` after exposing synchronized regular labels.

**Scope restriction (auxiliary block measurements):** The cycle and closed-walk
statements establish the conjugacy-class calculation for actual connected
regular blocks with a specified cycle or closed walk. Native four-site plaquette
geometry is supplied separately by `TorusPlaquetteFluxMeasurement`. The scope
of these versions of the source calculation is recorded in
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`. The positive local
isometry factors are canceled in the physical detector, as in the normalization
convention recorded in the same note.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private noncomputable def cycleFunctionClassDetector (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (f : (RegionCycleEdge Γ R T → G) → G) (C : ConjClasses G) :
    Matrix (RegionHalfEdgeConfig (Γ := Γ) G R) (RegionHalfEdgeConfig (Γ := Γ) G R) ℂ :=
  Matrix.diagonal fun α =>
    if ConjClasses.mk (f (regularRegionCoordinatesEquiv R T hT htree o α).2.2.2) = C
    then 1 else 0

private theorem mk_cycleFunction_eq_of_projector_ne_zero (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (f : (RegionCycleEdge Γ R T → G) → G)
    (hf : ∀ z x, f (fun e => x * z e * x⁻¹) = x * f z * x⁻¹)
    (α β : RegionHalfEdgeConfig (Γ := Γ) G R)
    (h : regionPhysicalProductMatrix R
      (fun v => regularLegProjector (G := G) (IncidentEdge Γ v)) α β ≠ 0) :
    ConjClasses.mk (f (regularRegionCoordinatesEquiv R T hT htree o α).2.2.2) =
      ConjClasses.mk (f (regularRegionCoordinatesEquiv R T hT htree o β).2.2.2) := by
  classical
  rw [regionPhysicalProductMatrix_regularLegProjector_eq_sum_vertexTranslation,
    Matrix.smul_apply, Matrix.sum_apply] at h
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h)
  rw [regularRegionVertexTranslationMatrix_apply] at hℓ
  let E := regularRegionCoordinatesEquiv (G := G) R T hT htree o
  have hlabel : E (fun v f => ℓ v * β v f) =
      regularRegionCoordinateTranslation R T o ℓ (E β) := by
    apply E.symm.injective
    rw [E.symm_apply_apply, regularRegionCoordinatesEquiv_symm_coordinateTranslation,
      E.symm_apply_apply]
    funext v f
    simp only [regularRegionGaugePhysicalLabels_apply, inv_inv]
  rw [(ite_ne_right_iff.mp hℓ).1, hlabel]
  change ConjClasses.mk (f (fun e => ℓ o * (E β).2.2.2 e * (ℓ o)⁻¹)) = _
  rw [hf]
  exact ConjClasses.mk_conjugate _ (ℓ o)

private theorem detector_twistedRegion (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (f : (RegionCycleEdge Γ R T → G) → G)
    (hf : ∀ z x, f (fun e => x * z e * x⁻¹) = x * f z * x⁻¹) (C : ConjClasses G) (u : Edge Γ → G) :
    cycleFunctionClassDetector R T hT htree o f C * regularProjectorTwistedRegionMatrix R u =
      (if ConjClasses.mk (f (regularRegionTreeCycleResidual R T hT htree o u)) = C
        then (1 : ℂ) else 0) • regularProjectorTwistedRegionMatrix R u := by
  classical
  ext α θ
  let E := regularRegionCoordinatesEquiv (G := G) R T hT htree o
  let c := E α
  have hα : E.symm c = α := E.symm_apply_apply α
  simp only [cycleFunctionClassDetector, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← hα, regularProjectorTwistedRegionMatrix_coordinates]
  rw [show regularRegionCoordinatesEquiv R T hT htree o (E.symm c) = c from
    E.apply_symm_apply c]
  rw [mul_left_comm _ ((Fintype.card G : ℂ)⁻¹ ^ R.card),
    mul_left_comm _ ((Fintype.card G : ℂ)⁻¹ ^ R.card)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : c.1 = x • regularRegionBoundaryTransport R
      (regularRegionTreeGauge R T hT htree o u).val u θ ∧
      c.2.2.2 = (fun f => x * regularRegionTreeCycleResidual R T hT htree o u f * x⁻¹)
  · have hk : ConjClasses.mk (f c.2.2.2) =
        ConjClasses.mk (f (regularRegionTreeCycleResidual R T hT htree o u)) := by
      rw [h.2, hf]
      exact ConjClasses.mk_conjugate _ x
    rw [hk]
  · simp only [h, ↓reduceIte, mul_zero]

variable {d : ℕ}

private theorem exists_cycleFunction_physicalMeasurement
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (f : (RegionCycleEdge Γ R T → G) → G)
    (hf : ∀ z x, f (fun e => x * z e * x⁻¹) = x * f z * x⁻¹) :
    ∃ Q : Option (ConjClasses G) →
        Matrix ((v : {v : V // v ∈ R}) → Fin d) ((v : {v : V // v ∈ R}) → Fin d) ℂ,
      (∀ C, (Q C).IsHermitian ∧ (Q C).PosSemidef) ∧
      (∀ C D, Q C * Q D = if C = D then Q C else 0) ∧
      (∑ C, Q C = 1) ∧
      ∀ (u : Edge Γ → G) (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
        (C : Option (ConjClasses G)),
        Q C *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) =
          if C = some (ConjClasses.mk (f (regularRegionTreeCycleResidual R T hT htree o u)))
          then openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) else 0 := by
  classical
  let A := regionPhysicalProductMatrix R (fun v => Matrix.of fun s α => a v α s)
  let P := regionPhysicalProductMatrix R
    (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))
  let D (C : ConjClasses G) := cycleFunctionClassDetector R T hT htree o f C
  obtain ⟨c, hc, hGram⟩ := exists_positive_regionPhysicalProductMatrix_gram a ha R
  have hAP : A * P = A := by
    dsimp only [A, P]
    rw [regionPhysicalProductMatrix_mul
      (In := fun v => IncidentEdge Γ v → G) (Mid := fun v => IncidentEdge Γ v → G)
      (Out := fun _ => Fin d)]
    congr 1
    funext v
    ext s η
    exact (ha v).toIsGInjective.regularSiteMap_projector_coefficients s η
  obtain ⟨Q, hQh, hQm, hQsum, hQnone, hQsome⟩ := exists_physicalLabelMeasurement A P
    (fun α => ConjClasses.mk (f (regularRegionCoordinatesEquiv R T hT htree o α).2.2.2))
    c hc hGram hAP fun α β => not_imp_comm.mp
      (mk_cycleFunction_eq_of_projector_ne_zero R T hT htree o f hf α β)
  refine ⟨Q, hQh, hQm, hQsum, ?_⟩
  intro u θ C
  let φ := fun α => regularProjectorTwistedRegionMatrix R u α θ
  have hrecover : A *ᵥ φ = openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
      (fun f => Fintype.equivFin G (θ f)) :=
    regionPhysicalMap_regularProjectorTwistedRegionMatrix a (fun v => (ha v).toIsGInjective) R u θ
  rw [← hrecover, Matrix.mulVec_mulVec]
  cases C with
  | none => simp [hQnone]
  | some C =>
    rw [hQsome, ← Matrix.mulVec_mulVec]
    change A *ᵥ (D C *ᵥ φ) = _
    have hDv : D C *ᵥ φ =
        (if ConjClasses.mk (f (regularRegionTreeCycleResidual R T hT htree o u)) = C
          then (1 : ℂ) else 0) • φ := by
      funext α
      exact congrFun (congrFun (detector_twistedRegion R T hT htree o f hf C u) α) θ
    rw [hDv, Matrix.mulVec_smul]
    simp only [Option.some.injEq, @eq_comm _ C]
    split_ifs <;> simp only [one_smul, zero_smul]

/-- The diagonal projection detecting the conjugacy class of one exposed
cycle label. Auxiliary to SCP10, Theorem 6.15, lines 2217–2267. -/
noncomputable def regularCycleClassDetector (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (e : RegionCycleEdge Γ R T) (C : ConjClasses G) :
    Matrix (RegionHalfEdgeConfig (Γ := Γ) G R) (RegionHalfEdgeConfig (Γ := Γ) G R) ℂ :=
  Matrix.diagonal fun α =>
    if ConjClasses.mk ((regularRegionCoordinatesEquiv R T hT htree o α).2.2.2 e) = C
    then 1 else 0

/-- One complete projective measurement on the original physical block detects
the conjugacy class of the derived residual of a chosen cycle, for every
regular-bond insertion and every crossing configuration. The extra outcome
`none` is the orthogonal complement of the used physical range and annihilates
all actual block columns. All physical projections and their positivity are
derived from local G-isometry. Auxiliary cycle-block form of the measurement
calculation in SCP10, Theorem 6.15, lines 2217–2267. -/
theorem exists_regularCycleClass_physicalMeasurement
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (e : RegionCycleEdge Γ R T) :
    ∃ Q : Option (ConjClasses G) →
        Matrix ((v : {v : V // v ∈ R}) → Fin d) ((v : {v : V // v ∈ R}) → Fin d) ℂ,
      (∀ C, (Q C).IsHermitian ∧ (Q C).PosSemidef) ∧
      (∀ C D, Q C * Q D = if C = D then Q C else 0) ∧
      (∑ C, Q C = 1) ∧
      ∀ (u : Edge Γ → G) (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
        (C : Option (ConjClasses G)),
        Q C *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) =
          if C = some (ConjClasses.mk (regularRegionTreeCycleResidual R T hT htree o u e))
          then openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) else 0 := by
  exact exists_cycleFunction_physicalMeasurement a ha R T hT htree o
    (fun z => z e) (fun _ _ => rfl)

/-- A complete projective measurement on an actual connected regular physical
block detects the conjugacy class of the holonomy of a specified closed walk.
The spanning tree and all cycle coordinates are chosen internally. The operators
work for all inserted regular-bond assignments and crossing labels. Auxiliary
to SCP10, flux detection, Theorem 6.15, lines 2217–2267. -/
theorem exists_regularClosedWalkClass_physicalMeasurement
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (o : {v : V // v ∈ R}) (p : (Γ.induce (R : Set V)).Walk o o) :
    ∃ Q : Option (ConjClasses G) →
        Matrix ((v : {v : V // v ∈ R}) → Fin d) ((v : {v : V // v ∈ R}) → Fin d) ℂ,
      (∀ C, (Q C).IsHermitian ∧ (Q C).PosSemidef) ∧
      (∀ C D, Q C * Q D = if C = D then Q C else 0) ∧
      (∑ C, Q C = 1) ∧
      ∀ (u : Edge Γ → G) (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
        (C : Option (ConjClasses G)),
        Q C *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) =
          if C = some (ConjClasses.mk (regularWalkHolonomy (regularRegionInternalOperators R u) p))
          then openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) else 0 := by
  classical
  obtain ⟨T, hT, htree⟩ := hR.exists_isTree_le
  have hmeasure := exists_cycleFunction_physicalMeasurement a ha R T hT htree o
    (fun z => FreeGroup.lift z (regularRegionCycleWord R T p))
    (fun z x => regularRegionCycleWord_eval_conj R T z x p)
  simpa only [regularRegionCycleWord_eval_rootLoop R T hT htree o] using hmeasure

end TNLean.PEPS
