/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Charge.RegularRegionChargePairCreation
import TNLean.PEPS.Injectivity.Charge.RegularChargeCompleteMeasurement
import TNLean.PEPS.Injectivity.Regular.RegularPhysicalUnitaryTransport
import TNLean.PEPS.Injectivity.Charge.RegularWeightedOpenContraction
import QICLean.Algebra.Hermitian.BinaryProjectionFamily

/-!
# Literal correlated charge-pair columns on original spins

The two-bond character weight is retained inside the actual open contraction.
Local regular invariance identifies this contraction with the image of its
canonical column. Local G-isometry then supplies physical unitary transport.
Source: SCP10, arXiv:1001.3807, charge-pair creation, lines 2505–2558.
These finite-region formulas do not assume a Gram or boundary-column identity.

It also contains the following results.

* `TNLean.PEPS.exists_regularPhysicalChargePairReturnMeasurement`: return measurement on the
  original physical charge-pair block.
-/

open ManyBody (Edge)

section RegularPhysicalChargePairCreation

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {κ : V → Type*}

/-- The actual original-spin open contraction with the two-bond correlated weight
of the printed charge-pair operator. Source: SCP10, lines 2505–2558. -/
def regularChargePairOpenRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → κ v → ℂ) (R : Finset V)
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) (χ : G → ℂ) (p : G) :
    Matrix ((v : {v // v ∈ R}) → κ v.val)
      ({e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) ℂ :=
  fun s θ => ∑ η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G,
    if (fun f : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
        η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ then
      χ (p * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * η ⟨e₀.val, Or.inl e₀.property.1⟩) *
      ∏ w : {w : V // w ∈ R},
        a w.val (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩) (s w)
    else 0

/-- The product of the original site maps sends the actual canonical correlated
column to the actual physical correlated contraction. Source: SCP10, the
accessible-to-physical comparison in charge-pair creation, lines 2534–2558. -/
theorem regularChargePairOpenRegionMatrix_eq_image
    (a : (v : V) → (IncidentEdge Γ v → G) → κ v → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) (χ : G → ℂ) (p : G)
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    regionPhysicalProductMatrix R (fun v => Matrix.of fun s α => a v α s) *ᵥ
        (fun α => regularProjectorChargePairOpenRegionMatrix R e₀ e₁ χ p α θ) =
      fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ p s θ := by
  classical
  let T := regionPhysicalProductMatrix R (fun v => Matrix.of fun s α => a v α s)
  let P := regionPhysicalProductMatrix R
    (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))
  let z : RegionHalfEdgeConfig (Γ := Γ) G R → ℂ :=
    ∑ η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G,
      if (fun f : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
          η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ then
        χ (p * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * η ⟨e₀.val, Or.inl e₀.property.1⟩) •
          Pi.single (fun w f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩) 1
      else 0
  have hP : P *ᵥ z = fun α =>
      regularProjectorChargePairOpenRegionMatrix R e₀ e₁ χ p α θ := by
    rw [show z = _ from rfl, Matrix.mulVec_sum]
    funext α
    simp only [Finset.sum_apply, regularProjectorChargePairOpenRegionMatrix]
    apply Finset.sum_congr rfl
    intro η _
    split_ifs
    · simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
        smul_eq_mul, P]
      rfl
    · simp only [Matrix.mulVec_zero, Pi.zero_apply]
  have hT : T *ᵥ z = fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ p s θ := by
    rw [show z = _ from rfl, Matrix.mulVec_sum]
    funext s
    simp only [Finset.sum_apply, regularChargePairOpenRegionMatrix]
    apply Finset.sum_congr rfl
    intro η _
    split_ifs
    · simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
        smul_eq_mul, T]
      rfl
    · simp only [Matrix.mulVec_zero, Pi.zero_apply]
  have hTP : T * P = T :=
    regionPhysicalProductMatrix_mul_regularLocalProjector a ha R
  rw [← hP, Matrix.mulVec_mulVec, hTP]
  exact hT

/-- With trivial weight, the canonical correlated column is the plain canonical
open-region column. -/
private theorem regularProjectorChargePairOpenRegionMatrix_one (R : Finset V)
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R})
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    (fun α => regularProjectorChargePairOpenRegionMatrix
        (G := G) R e₀ e₁ (fun _ => 1) 1 α θ) =
      fun α => regularProjectorTwistedRegionMatrix R (fun _ => 1) α θ := by
  funext α
  have hlabels (v : V) (η : IncidentEdge Γ v → G) :
      regularTwistedLabels (fun _ => 1) v η = η := by
    funext f
    simp only [regularTwistedLabels, one_mul, ite_self]
  simp only [regularProjectorChargePairOpenRegionMatrix, regularProjectorTwistedRegionMatrix,
    hlabels, one_mul]

/-- Removing the correlated weight recovers the actual numbered open-region
contraction. Source: SCP10, the unmodified six-spin input in lines 2505–2558. -/
theorem regularChargePairOpenRegionMatrix_one_eq_openRegionWeight {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R})
    (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G) :
    (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ (fun _ => 1) 1 s θ) =
      openRegionWeight (groupBondTensor a) R (fun f => Fintype.equivFin G (θ f)) := by
  rw [← regularChargePairOpenRegionMatrix_eq_image a ha R e₀ e₁ _ 1 θ,
    regularProjectorChargePairOpenRegionMatrix_one R e₀ e₁ θ]
  have h := regionPhysicalMap_regularProjectorTwistedRegionMatrix a ha R (fun _ => 1) θ
  rw [regularTwistedSite_one] at h
  exact h

/-- The actual correlated two-bond charge insertion can be prepared by one unitary
on the original spins, uniformly in every remaining boundary label. The local
Gram matrix and the reference symmetry are derived rather than assumed.
Source: SCP10, charge-pair creation, lines 2505–2558. This is an auxiliary
finite-region statement with a specified tree and two distinct internal bonds. -/
theorem exists_unitary_regularPhysicalChargePairCreation
    [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
    (a : (v : V) → (IncidentEdge Γ v → G) → κ v → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R})
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) (hne : e₀ ≠ e₁)
    (χ : G → ℂ) (hχ : χ ∈ regularChargeLabels (G := G)) (p : G) :
    ∃ W : Matrix ((v : {v // v ∈ R}) → κ v.val) ((v : {v // v ∈ R}) → κ v.val) ℂ,
      W ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G,
        W *ᵥ (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ (fun _ => 1) 1 s θ) =
          fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ p s θ := by
  classical
  obtain ⟨S, hS, rfl, hunit⟩ := exists_unitary_irreducible_regularChargeLabel χ hχ
  let := hS
  obtain ⟨Q, hQ, hact, hcomm⟩ :=
    exists_unitary_regularChargeReferencePreparation S.toRepresentation hunit p
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hraw : Q *ᵥ (fun _ : G × G => (1 : ℂ)) =
      regularChargePairCoefficient S.toRepresentation.character p := by
    simp only [normalizedRegularChargePairCoefficient, Nat.card_eq_fintype_card] at hact
    rw [Matrix.mulVec_smul] at hact
    funext q
    exact mul_left_cancel₀ (inv_ne_zero hn) (congrFun hact q)
  let U := regularRegionChargeReferenceMatrix R T hT htree o e₀ e₁ hne Q
  have hU : U ∈ Matrix.unitaryGroup _ ℂ :=
    regularRegionChargeReferenceMatrix_mem_unitaryGroup R T hT htree o e₀ e₁ hne Q hQ
  have hUP := regularRegionChargeReferenceMatrix_commute_localProjector
    R T hT htree o e₀ e₁ hne Q hcomm
  obtain ⟨W, hW, hWT⟩ :=
    exists_unitary_regionPhysicalProductMatrix_mul_of_projector_commute a ha R U hU hUP.eq
  refine ⟨W, hW, fun θ => ?_⟩
  rw [← regularChargePairOpenRegionMatrix_eq_image a
      (fun v => (ha v).toIsGInjective) R e₀ e₁ _ 1 θ,
    regularProjectorChargePairOpenRegionMatrix_one R e₀ e₁ θ, Matrix.mulVec_mulVec, hWT,
    ← Matrix.mulVec_mulVec]
  rw [regularRegionChargeReferenceMatrix_mulVec R T hT htree o e₀ e₁ hne Q
    S.toRepresentation.character p hraw θ]
  exact regularChargePairOpenRegionMatrix_eq_image a
    (fun v => (ha v).toIsGInjective) R e₀ e₁ S.toRepresentation.character p θ

end TNLean.PEPS

end

end RegularPhysicalChargePairCreation

section RegularPhysicalChargePairInterference

/-!
## Return measurement on the original physical charge-pair block

The original local isometries induce a complete binary projection measurement.
Its accepted column is the initial correlated charge column multiplied by the
dimension-normalized character. All boundary labels remain in the literal
weighted open contraction; no global state decomposition is assumed.

Source: SCP10, arXiv:1001.3807, the interference calculation, lines 2582–2615.
**Scope restriction (finite-block return operation):** The statement uses a
finite block with a specified tree and two distinct internal bonds, and proves
the return measurement on the literal correlated bond sum. It does not assert
that a completed geometric braid produces that sum. See
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
private abbrev RV (R : Finset V) := {v : V // v ∈ R}
private abbrev RI (R : Finset V) := {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}
private abbrev RB (R : Finset V) := {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}

/-- A complete return measurement is chosen before the flux and every actual
boundary label. Both accepted and rejected actions follow from the original
physical maps. Source: SCP10, interference measurement, lines 2582–2615. -/
theorem exists_regularPhysicalChargePairReturnMeasurement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V) (T : SimpleGraph (RV R))
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : RV R)
    (e₀ e₁ : RI (Γ := Γ) R) (hne : e₀ ≠ e₁) (p : G) :
    ∃ Q : Bool → Matrix (RV R → Fin d) (RV R → Fin d) ℂ,
      (∀ b, (Q b).IsHermitian ∧ (Q b).PosSemidef) ∧
      (∀ b r, Q b * Q r = if b = r then Q b else 0) ∧ (∑ b, Q b) = 1 ∧
      ∀ (k : G) (θ : RB (Γ := Γ) R → G),
        let ψ := regularWeightedOpenRegionWeight a R (fun _ => 1)
          (fun η => σ.character (p * (η ⟨e₁.val,Or.inl e₁.property.1⟩)⁻¹ * k⁻¹ *
            η ⟨e₀.val,Or.inl e₀.property.1⟩)) θ
        let φ := (σ.character k⁻¹ / Module.finrank ℂ H) •
          (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ σ.character p s θ)
        Q true *ᵥ ψ = φ ∧ Q false *ᵥ ψ = ψ - φ := by
  classical
  let : DecidableRel T.Adj := Classical.decRel _
  let A := regionPhysicalProductMatrix R (fun v => Matrix.of fun s α => a v α s)
  let P := regionPhysicalProductMatrix R
    (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))
  let D := regularRegionChargeReferenceMatrix R T hT htree o e₀ e₁ hne
    (regularChargePairReturnProjection σ.character p)
  obtain ⟨c,hc,hGram⟩ := exists_positive_regionPhysicalProductMatrix_gram a ha R
  have hAP : A * P = A := regionPhysicalProductMatrix_mul_regularLocalProjector
    a (fun v => (ha v).toIsGInjective) R
  have hDh : D.IsHermitian := regularRegionChargeReferenceMatrix_isHermitian
    R T hT htree o e₀ e₁ hne _ (regularChargePairReturnProjection_conjTranspose _ _)
  have hDI : D * D = D := regularRegionChargeReferenceMatrix_mul_self
    R T hT htree o e₀ e₁ hne _ (regularChargePairReturnProjection_mul_self σ hσ p)
  have hcomm : D * P = P * D :=
    (regularRegionChargeReferenceMatrix_commute_localProjector R T hT htree o
      e₀ e₁ hne _ (regularChargePairReturnProjection_commute σ.character p)).eq
  obtain ⟨Q,hh,hi,hs,_,hQA,_⟩ :=
    Matrix.exists_binaryProjectionFamily_transport A P D c hc hGram hAP hcomm hDh hDI
  refine ⟨Q,hh,hi,hs,?_⟩
  intro k θ
  have htrue : Q true *ᵥ regularWeightedOpenRegionWeight a R (fun _ => 1)
      (fun η => σ.character (p * (η ⟨e₁.val,Or.inl e₁.property.1⟩)⁻¹ * k⁻¹ *
        η ⟨e₀.val,Or.inl e₀.property.1⟩)) θ =
    (σ.character k⁻¹ / Module.finrank ℂ H) •
      (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ σ.character p s θ) := by
    rw [← regionPhysicalMap_regularProjectorWeightedTwistedRegionMatrix a
      (fun v => (ha v).toIsGInjective)]
    change Q true *ᵥ (A *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, hQA, ← Matrix.mulVec_mulVec,
      regularRegionChargeReferenceMatrix_mulVec_braided R T σ hσ hT htree o
        e₀ e₁ hne p k θ, Matrix.mulVec_smul]
    rw [regularChargePairOpenRegionMatrix_eq_image a
      (fun v => (ha v).toIsGInjective)]
  have hfalse : Q false = 1 - Q true := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [Fintype.sum_bool, add_comm] using hs
  refine ⟨htrue,?_⟩
  rw [hfalse, Matrix.sub_mulVec, Matrix.one_mulVec, htrue]

end TNLean.PEPS

end

end RegularPhysicalChargePairInterference
