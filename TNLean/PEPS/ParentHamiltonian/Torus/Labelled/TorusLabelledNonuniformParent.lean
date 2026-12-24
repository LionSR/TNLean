/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentSpanning
public import TNLean.Network.DependentBond.DependentDiagonalContraction
public import TNLean.PEPS.Injectivity.CutSpace.DependentLiftedCutIntersection
public import TNLean.PEPS.Injectivity.CutSpace.DependentOpenCutIntersection
public import TNLean.PEPS.Injectivity.Closure.PairConjugacyCentralizer
public import TNLean.PEPS.Graph.Holonomy.RegularTorusCompatibility
public import TNLean.PEPS.ParentHamiltonian.ThreeBlock.ThreeBlockPhysicalExtension
public import TNLean.PEPS.Graph.Torus.KitaevPeriodicTiling
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Nonuniform labelled-bond torus parent classification (`width, height ≥ 2`) and odd-period no-go

Lifts the nonuniform native plaquette-parent classification from simple-graph tori (`w, h ≥ 3`)
to all labelled-bond tori `TorusLabelledBond width height` with `width, height ≥ 2` (including
`2 × 2`, `2 × h`, and `w × 2`): link-dependent virtual alphabets `D e` and semi-regular `U e`,
site-dependent physical alphabets `Phys v` and `G`-injective `A v` (directly on
`ManyBody.Config Phys`, without zero-padding, unitarity, or `G`-isometry), exact parent kernel
equality (SCP10 Thm. 5.7), ground-space dimension (SCP10 Thm. 5.9), and the commuting-closure
ground-state criterion. Also proves the exact odd-period Kitaev checkerboard bipartiteness no-go
(a proper two-coloring of the torus exists iff both `width` and `height` are even).

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Theorems 5.5, 5.7, and 5.9
(`Papers/1001.3807/paper_v3.tex`, lines 1424–1621) and Section 7.1 (lines 2718–2827).
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS

/-! ### Nonuniform labelled-bond closures and independence (`width, height ≥ 1`) -/

section LabelledDependentClosures

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G]
variable (D : TorusLabelledBond width height → Type*) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
variable {Phys : TorusVertex width height → Type*}
variable (U : (e : TorusLabelledBond width height) → G →* Matrix (D e) (D e) ℂ)
variable (A : (v : TorusVertex width height) →
  LocalConfig (torusLabelledBondTail (width := width) (height := height))
    torusLabelledBondHead D v → Phys v → ℂ)
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)

/-- Nonuniform labelled-bond torus closure on `TorusLabelledBond width height` (`w, h ≥ 1`).
Source: SCP10, Definition 5.6, lines 1515–1525. -/
def torusLabelledDependentClosure (g h : G) : ManyBody.Config Phys → ℂ :=
  network tTail tHead D A (fun e ↦ U e (torusLabelledClosure g h e))

/-- Span of all commuting nonuniform labelled-bond torus closures. Source: SCP10, Theorem 5.7. -/
def torusLabelledDependentCommutingClosureSpan : Submodule ℂ (ManyBody.Config Phys → ℂ) :=
  Submodule.span ℂ (Set.range fun p : {p : G × G // Commute p.1 p.2} ↦
    torusLabelledDependentClosure D U A p.val.1 p.val.2)

omit [NeZero width] [NeZero height] in
private theorem torusLabelledClosure_conjugate (x g h : G) (e : TB) :
    torusLabelledClosure (width := width) (height := height) (x * g * x⁻¹) (x * h * x⁻¹) e =
      x * torusLabelledClosure g h e * x⁻¹ := by unfold torusLabelledClosure; split_ifs <;> simp

private theorem torusLabelledClosure_eq_gauge_iff (p r : G × G) (q : TV → G) :
    (∀ e : TB, torusLabelledClosure p.1 p.2 e =
      q (tHead e) * torusLabelledClosure r.1 r.2 e * (q (tTail e))⁻¹) ↔
      IsTorusNonseamCompatible q ∧
        p.1 = q (0, 0) * r.1 * (q (0, 0))⁻¹ ∧ p.2 = q (0, 0) * r.2 * (q (0, 0))⁻¹ := by
  refine ⟨fun hq ↦ ?_, fun ⟨hc, hg, hh⟩ e ↦ by
    simp only [hc.eq_origin, hg, hh]; exact torusLabelledClosure_conjugate _ _ _ e⟩
  have hc : IsTorusNonseamCompatible q := fun v ↦
    ⟨fun hv ↦ by simpa [torusLabelledClosure, torusLabelledBondHead, torusLabelledBondTail,
        hv, mul_inv_eq_one] using (hq (v, false)).symm,
     fun hv ↦ by simpa [torusLabelledClosure, torusLabelledBondHead, torusLabelledBondTail,
        hv, mul_inv_eq_one] using (hq (v, true)).symm⟩
  exact ⟨hc, by simpa [torusLabelledClosure, hc.eq_origin] using hq ((0, -1), true),
    by simpa [torusLabelledClosure, hc.eq_origin] using hq ((-1, 0), false)⟩

/-- Simultaneous conjugation preserves `torusLabelledDependentClosure` under local invariance alone
(`width, height ≥ 1`). Source: SCP10, Definition 5.8. -/
theorem torusLabelledDependentClosure_conjugate [Finite G]
    (hA : ∀ v g, localSiteMap tTail tHead D A v ∘ₗ
      incidentRepresentation tTail tHead D U v g = localSiteMap tTail tHead D A v) (x g h : G) :
    torusLabelledDependentClosure D U A (x * g * x⁻¹) (x * h * x⁻¹) =
      torusLabelledDependentClosure D U A g h := by
  unfold torusLabelledDependentClosure; simp_rw [torusLabelledClosure_conjugate]
  exact network_vertexGauge_of_invariant tTail tHead D U A hA (torusLabelledClosure g h) (fun _ ↦ x)

/-- Nonuniform labelled-bond torus closure indexed by `PairConjugacyClass G`. SCP10, Def. 5.8. -/
def torusLabelledDependentClosureClass [Finite G]
    (hA : ∀ v g, localSiteMap tTail tHead D A v ∘ₗ
      incidentRepresentation tTail tHead D U v g = localSiteMap tTail tHead D A v)
    (C : PairConjugacyClass G) : ManyBody.Config Phys → ℂ :=
  Quotient.lift (fun p : G × G ↦ torusLabelledDependentClosure D U A p.1 p.2)
    (fun p r h ↦ by
      obtain ⟨x, hg, hh⟩ := (pairConjugacyClass_eq_iff p r).mp (Quotient.sound h)
      rw [hg, hh]; exact torusLabelledDependentClosure_conjugate D U A hA x r.1 r.2) C

private theorem range_labelledDependentClosure_commuting [Finite G]
    (hA : ∀ v g, localSiteMap tTail tHead D A v ∘ₗ
      incidentRepresentation tTail tHead D U v g = localSiteMap tTail tHead D A v) :
    Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusLabelledDependentClosure D U A p.val.1 p.val.2) =
      Set.range (fun C : CommutingPairConjugacyClass G ↦
        torusLabelledDependentClosureClass D U A hA C.val) := by
  ext ψ; constructor
  · rintro ⟨p, rfl⟩; exact ⟨⟨pairConjugacyClass G p.val, p.property⟩, rfl⟩
  · rintro ⟨⟨C, hC⟩, rfl⟩; revert hC; refine Quotient.inductionOn C fun p hC ↦ ⟨⟨p, hC⟩, rfl⟩

open Classical in
private theorem bondCoefficientExtraction_labelledClosure [Fintype G]
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (p r : G × G) :
    bondCoefficientExtraction tTail tHead D U (torusLabelledClosure p.1 p.2)
        (torusLabelledDependentClosure D U
          (DependentBondNetwork.averagingSite tTail tHead D U) r.1 r.2) =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card TV *
        ∑ x : G, if p.1 = x * r.1 * x⁻¹ ∧ p.2 = x * r.2 * x⁻¹ then 1 else 0 := by
  rw [torusLabelledDependentClosure, bondCoefficientExtraction_network_averagingSite]
  simp only [← map_mul, torusDeltaPairing_apply_rep _ (hU _), Fintype.prod_boole,
    torusLabelledClosure_eq_gauge_iff]
  congr 1
  refine (Fintype.sum_of_injective (fun x : G ↦ fun _ : TV ↦ x)
    (fun x y hxy ↦ congrFun hxy (0, 0)) _ _ (fun q hq ↦ ite_eq_right fun ⟨hc, _⟩ ↦
      hq ⟨q (0, 0), (funext hc.eq_origin).symm⟩) fun x ↦ ?_).symm
  have hc : IsTorusNonseamCompatible (fun _ : TV ↦ x) := fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [hc, true_and]

/-- **Linear independence of nonuniform labelled-bond closures (`width, height ≥ 1`):** for
link-dependent semi-regular `U_e`, independent finite `Phys_v`, and site-dependent `G`-injective
`A_v`, all simultaneous-conjugacy closure classes are linearly independent. SCP10, Thm. 5.9. -/
theorem linearIndependent_torusLabelledDependentClosureClass [Finite G] [∀ v, Finite (Phys v)]
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v)) :
    LinearIndependent ℂ (torusLabelledDependentClosureClass D U A (fun v ↦ (hA v).invariant)) := by
  classical
  let _ := Fintype.ofFinite G; let _ (v : TV) := Fintype.ofFinite (Phys v)
  let A₀ := DependentBondNetwork.averagingSite tTail tHead D U
  obtain ⟨F, hF⟩ := exists_physicalMap_to_representationAveragingSite tTail tHead D
    (incidentRepresentation tTail tHead D U) A hA
  apply LinearIndependent.of_comp (Matrix.piKronecker F).mulVecLin
  have hcomp : (Matrix.piKronecker F).mulVecLin ∘
      torusLabelledDependentClosureClass D U A (fun v ↦ (hA v).invariant) =
      torusLabelledDependentClosureClass D U A₀ (fun v ↦
        (DependentBondNetwork.isGInjective_averagingSite tTail tHead D U v).invariant) := by
    funext C; refine Quotient.inductionOn C fun p ↦ ?_
    change (Matrix.piKronecker F).mulVecLin (torusLabelledDependentClosure D U A p.1 p.2) = _
    rw [torusLabelledDependentClosure, physicalMap_network, hF]; rfl
  rw [hcomp]
  refine PairConjugacyClass.linearIndependent_of_extraction _
    (fun p ↦ bondCoefficientExtraction tTail tHead D U (torusLabelledClosure p.1 p.2))
    (fun p r hpr ↦ ?_) (fun p ↦ ?_)
  · change bondCoefficientExtraction tTail tHead D U (torusLabelledClosure p.1 p.2)
      (torusLabelledDependentClosure D U A₀ r.1 r.2) = 0
    rw [bondCoefficientExtraction_labelledClosure D U hU]
    exact mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦
      hpr ((pairConjugacyClass_eq_iff p r).mpr ⟨x, hx⟩)
  · change bondCoefficientExtraction tTail tHead D U (torusLabelledClosure p.1 p.2)
      (torusLabelledDependentClosure D U A₀ p.1 p.2) ≠ 0
    rw [bondCoefficientExtraction_labelledClosure D U hU]
    simp only [conj_fixed_iff_mem_centralizer p, Finset.sum_boole]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, by simp⟩))

/-- **Exact dimension of the nonuniform labelled-bond commuting closure span (`w, h ≥ 1`):**
one dimension per simultaneous conjugacy class of commuting pairs in `G × G`. SCP10, Thm. 5.9. -/
theorem finrank_torusLabelledDependentCommutingClosureSpan [Finite G] [∀ v, Finite (Phys v)]
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v)) :
    Module.finrank ℂ (torusLabelledDependentCommutingClosureSpan D U A) =
      Nat.card (CommutingPairConjugacyClass G) := by
  let _ := Fintype.ofFinite (CommutingPairConjugacyClass G)
  rw [torusLabelledDependentCommutingClosureSpan,
    range_labelledDependentClosure_commuting D U A (fun v ↦ (hA v).invariant)]
  simpa only [Nat.card_eq_fintype_card, Function.comp_def] using finrank_span_eq_card
    ((linearIndependent_torusLabelledDependentClosureClass D U A hU hA).comp
      Subtype.val Subtype.val_injective)

end LabelledDependentClosures

/-! ### Nonuniform labelled-bond plaquette parent ground space and projector (`w, h ≥ 2`) -/

section LabelledDependentPlaquetteParent

variable {width height : ℕ} [NeZero width] [NeZero height]
variable (D : TorusLabelledBond width height → Type*) [∀ e, Fintype (D e)]
variable {Phys : TorusVertex width height → Type*}
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "PB" => torusLabelledPlaquetteBonds (width := width) (height := height)
local notation "PC" => torusLabelledPlaquetteCutBonds (width := width) (height := height)

/-- Outer virtual endpoints incident to plaquette `q` on `TorusLabelledBond width height`,
keeping both endpoints of wraparound bonds distinct at period two. SCP10, §5. -/
abbrev TorusLabelledPlaquetteBoundaryEndpoint (q : TV) :=
  {p : Endpoint TB // endpointVertex tTail tHead p ∈ PR q ∧ p.1 ∉ PB q}

/-- Virtual boundary configurations on the outer endpoints of plaquette `q`. -/
abbrev TorusLabelledPlaquetteBoundaryConfig (q : TV) :=
  (p : TorusLabelledPlaquetteBoundaryEndpoint (width := width) (height := height) q) → D p.val.1

/-- Virtual configurations on the internal labelled bonds of plaquette `q` (four distinct
bonds when `width, height ≥ 2`). -/
abbrev TorusLabelledPlaquetteInternalConfig (q : TV) :=
  (e : {e : TB // e ∈ PB q}) → D e.val

private abbrev PlaquetteIntBond (q : TV) := {e : TB // e ∈ PB q}

private abbrev PlaquetteExtEndpoint (q : TV) :=
  {p : CutEndpoint (PC q) // endpointVertex tTail tHead (p.1.val, p.2) ∉ PR q}

local notation "PInt" => PlaquetteIntBond (width := width) (height := height)
local notation "PExt" => PlaquetteExtEndpoint (width := width) (height := height)
local notation "PBdy" => TorusLabelledPlaquetteBoundaryConfig (width := width) (height := height) D

private theorem endpoint_mem_plaquetteCutBonds_of_not_mem_region (q : TV) (p : Endpoint TB)
    (hp : endpointVertex tTail tHead p ∉ PR q) : p.1 ∈ PC q := by
  rw [mem_torusLabelledPlaquetteCutBonds_iff]; intro he; apply hp; rcases p with ⟨e, b⟩
  simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases b <;>
    simp [endpointVertex, torusLabelledBondHead, torusLabelledBondTail,
      torusLabelledPlaquetteRegion]

omit [∀ e, Fintype (D e)] in
private def plaquetteCutEndpointVal (q : TV) (θ : PBdy q) (ω : (p : PExt q) → D p.val.1.val)
    (e : {e : TB // e ∉ PB q}) (b : Bool) : D e.val :=
  if hv : endpointVertex tTail tHead (e.val, b) ∈ PR q then θ ⟨(e.val, b), hv, e.property⟩
  else ω ⟨(⟨e.val, (mem_torusLabelledPlaquetteCutBonds_iff q e.val).mpr e.property⟩, b), hv⟩

omit [∀ e, Fintype (D e)] in
private def plaquetteEndpointSplitDep (q : TV) :
    EndpointConfig D ≃
      ((e : PInt q) → D e.val × D e.val) × (PBdy q × ((p : PExt q) → D p.val.1.val)) where
  toFun β :=
    (fun e ↦ (β (e.val, true), β (e.val, false)), fun p ↦ β p.val,
      fun p ↦ β (p.val.1.val, p.val.2))
  invFun z p :=
    if h : p.1 ∈ PB q then if p.2 then (z.1 ⟨p.1, h⟩).1 else (z.1 ⟨p.1, h⟩).2
    else plaquetteCutEndpointVal D q z.2.1 z.2.2 ⟨p.1, h⟩ p.2
  left_inv β := funext fun ⟨e, b⟩ ↦ by
    dsimp only; by_cases h : e ∈ PB q
    · cases b <;> simp [h]
    · simp only [h, ↓reduceDIte, plaquetteCutEndpointVal]; split_ifs <;> rfl
  right_inv := fun ⟨ξ, θ, ω⟩ ↦ Prod.ext (funext fun e ↦ by simp [e.property])
    (Prod.ext
      (funext fun p ↦ by simp [plaquetteCutEndpointVal, p.property.1, p.property.2])
      (funext fun p ↦ by
        have hnot := (mem_torusLabelledPlaquetteCutBonds_iff q p.val.1.val).mp p.val.1.property
        simp [plaquetteCutEndpointVal, hnot, p.property]))

omit [∀ e, Fintype (D e)] in
private theorem plaquetteSplit_int (q : TV) (ξ θ ω) (e : PInt q) (b : Bool) :
    (plaquetteEndpointSplitDep D q).symm (ξ, θ, ω) (e.val, b) = if b then (ξ e).1 else (ξ e).2 := by
  simp [plaquetteEndpointSplitDep, e.property]

omit [∀ e, Fintype (D e)] in
private theorem plaquetteSplit_cut (q : TV) (ξ θ ω) (e : {e : TB // e ∉ PB q}) (b : Bool) :
    (plaquetteEndpointSplitDep D q).symm (ξ, θ, ω) (e.val, b) =
      plaquetteCutEndpointVal D q θ ω e b := by
  simp [plaquetteEndpointSplitDep, e.property]

omit [∀ e, Fintype (D e)] in
/-- Local incident virtual configuration at `v ∈ PR q` from internal `x` and outer boundary `θ`. -/
def torusLabelledDependentPlaquetteLocalConfig (q : TV) (θ : PBdy q)
    (x : TorusLabelledPlaquetteInternalConfig (width := width) (height := height) D q)
    (v : {v : TV // v ∈ PR q}) : LocalConfig tTail tHead D v.val :=
  fun p ↦ if h : p.val.1 ∈ PB q then x ⟨p.val.1, h⟩ else θ ⟨p.val, p.property.symm ▸ v.property, h⟩

/-- Open plaquette contraction on `TorusLabelledBond width height` (a four-site plaquette when
`width, height ≥ 2`) with bond-dependent `D`, site-dependent `Phys`, and site tensors `A`.
Source: SCP10, Section 5 and Theorem 5.7. -/
def torusLabelledDependentPlaquetteOpenWeight
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV) (θ : PBdy q)
    (σ : ManyBody.RegionConfig Phys (PR q)) : ℂ :=
  ∑ x : TorusLabelledPlaquetteInternalConfig (width := width) (height := height) D q,
    ∏ v : {v : TV // v ∈ PR q},
      A v.val (torusLabelledDependentPlaquetteLocalConfig D q θ x v) (σ v)

/-- Local plaquette ground space on `TorusLabelledBond width height` (four distinct sites when
`width, height ≥ 2`). SCP10, Thm. 5.7. -/
def torusLabelledDependentPlaquetteGroundSpace
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV) :
    Submodule ℂ (ManyBody.RegionConfig Phys (PR q) → ℂ) :=
  Submodule.span ℂ (Set.range (torusLabelledDependentPlaquetteOpenWeight D A q))

/-- Positive semidefinite local plaquette parent interaction on plaquette `q` (a four-spin
interaction when `width, height ≥ 2`) with kernel
`torusLabelledDependentPlaquetteGroundSpace D A q`. Source: SCP10, Section 5 and Theorem 5.7. -/
def IsTorusLabelledDependentPlaquetteParent [∀ v, Fintype (Phys v)]
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV)
    (P : Matrix (ManyBody.RegionConfig Phys (PR q)) (ManyBody.RegionConfig Phys (PR q)) ℂ) :
    Prop :=
  P.PosSemidef ∧ (Matrix.mulVecLin P).ker = torusLabelledDependentPlaquetteGroundSpace D A q

/-- The ground space of a plaquette for site-dependent physical spaces, in the Euclidean space of
configurations. -/
def depPlaquetteGroundSpaceES [∀ v, Fintype (Phys v)]
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV) :
    Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig Phys (PR q))) :=
  (torusLabelledDependentPlaquetteGroundSpace D A q).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

/-- Canonical orthogonal projector onto `(torusLabelledDependentPlaquetteGroundSpace D A q)ᗮ`.
Source: SCP10, Section 5 and Theorem 5.7. -/
def torusLabelledDependentPlaquetteProjector [∀ v, Fintype (Phys v)]
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV) :
    Matrix (ManyBody.RegionConfig Phys (PR q)) (ManyBody.RegionConfig Phys (PR q)) ℂ := by
  classical
  exact (depPlaquetteGroundSpaceES D A q)ᗮ.starProjectionMatrix

/-- The canonical orthogonal projector is a valid plaquette parent interaction. SCP10, §5. -/
theorem isTorusLabelledDependentPlaquetteParent_projector [∀ v, Fintype (Phys v)]
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV) :
    IsTorusLabelledDependentPlaquetteParent D A q
      (torusLabelledDependentPlaquetteProjector D A q) := by
  classical
  refine ⟨Matrix.nonneg_iff_posSemidef.mp
    ((depPlaquetteGroundSpaceES D A q)ᗮ.isStarProjection_starProjectionMatrix).nonneg, ?_⟩
  ext ψ; change torusLabelledDependentPlaquetteProjector D A q *ᵥ ψ = 0 ↔ _
  have htoLp : WithLp.toLp 2 (torusLabelledDependentPlaquetteProjector D A q *ᵥ ψ) =
      (depPlaquetteGroundSpaceES D A q)ᗮ.starProjection (WithLp.toLp 2 ψ) := by
    change Matrix.toEuclideanLin (torusLabelledDependentPlaquetteProjector D A q) _ = _
    rw [torusLabelledDependentPlaquetteProjector, Submodule.toEuclideanLin_starProjectionMatrix]
    rfl
  rw [← WithLp.toLp_eq_zero (p := 2), htoLp,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  simp [depPlaquetteGroundSpaceES]

private theorem place_dep_mulVec_cutEquiv [∀ v, Fintype (Phys v)] [∀ v, DecidableEq (Phys v)]
    (q : TV) (P : Matrix (ManyBody.RegionConfig Phys (PR q)) (ManyBody.RegionConfig Phys (PR q)) ℂ)
    (Ψ : ManyBody.Config Phys → ℂ)
    (σ : ManyBody.RegionConfig Phys (PR q)) (τ : ManyBody.ComplConfig Phys (PR q)) :
    (ManyBody.place (X := Phys) (PR q) P *ᵥ Ψ) ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ)) =
      (P *ᵥ fun ν ↦ Ψ ((ManyBody.cutEquiv Phys (PR q)).symm (ν, τ))) σ := by
  rw [ManyBody.place_mulVec_apply]
  simp only [Equiv.apply_symm_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    congr 2; funext v; exact ManyBody.cutEquiv_symm_apply_mem σ τ v.property

private theorem place_depPlaquetteParent_mulVec_eq_zero_iff
    [∀ v, Fintype (Phys v)] [∀ v, DecidableEq (Phys v)]
    (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ) (q : TV)
    {P : Matrix (ManyBody.RegionConfig Phys (PR q)) (ManyBody.RegionConfig Phys (PR q)) ℂ}
    (hP : IsTorusLabelledDependentPlaquetteParent D A q P) (Ψ : ManyBody.Config Phys → ℂ) :
    ManyBody.place (X := Phys) (PR q) P *ᵥ Ψ = 0 ↔
      ∀ τ : ManyBody.ComplConfig Phys (PR q),
        (fun σ ↦ Ψ ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ))) ∈
          torusLabelledDependentPlaquetteGroundSpace D A q := by
  refine ⟨fun hzero τ ↦ ?_, fun hslice ↦ funext fun η ↦ ?_⟩
  · rw [← hP.2]; exact (LinearMap.mem_ker (f := Matrix.mulVecLin P)).mpr <| funext fun σ ↦
      (place_dep_mulVec_cutEquiv q P Ψ σ τ).symm.trans (congrFun hzero _)
  · obtain ⟨⟨σ, τ⟩, rfl⟩ := (ManyBody.cutEquiv Phys (PR q)).symm.surjective η
    rw [place_dep_mulVec_cutEquiv]
    exact congrFun ((LinearMap.mem_ker (f := Matrix.mulVecLin P)).mp (hP.2.symm ▸ hslice τ)) σ

omit [∀ e, Fintype (D e)] in
private theorem endpointSiteEquiv_plaquetteSplit_inside (q : TV) (x θ ω)
    (v : {v : TV // v ∈ PR q}) :
    endpointSiteEquiv tTail tHead D
        ((plaquetteEndpointSplitDep D q).symm (fun e ↦ (x e, x e), θ, ω)) v.val =
      torusLabelledDependentPlaquetteLocalConfig D q θ x v := by
  funext p; simp only [endpointSiteEquiv_apply, torusLabelledDependentPlaquetteLocalConfig]
  by_cases h1 : p.val.1 ∈ PB q
  · rw [plaquetteSplit_int D q _ θ ω ⟨p.val.1, h1⟩ p.val.2]; cases p.val.2 <;> simp [h1]
  · rw [plaquetteSplit_cut D q _ θ ω ⟨p.val.1, h1⟩ p.val.2]
    simp [h1, plaquetteCutEndpointVal, p.property.symm ▸ v.property]

omit [∀ e, Fintype (D e)] in
private theorem endpointSiteEquiv_plaquetteSplit_outside (q : TV) (ξ θ ω)
    (v : {v : TV // v ∉ PR q}) :
    endpointSiteEquiv tTail tHead D ((plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)) v.val =
      fun (p : IncidentEndpoint tTail tHead v.val) ↦ ω ⟨(⟨p.val.1,
        endpoint_mem_plaquetteCutBonds_of_not_mem_region q p.val
          (p.property.symm ▸ v.property)⟩, p.val.2),
        p.property.symm ▸ v.property⟩ := by
  funext p; have hv : endpointVertex tTail tHead p.val ∉ PR q := p.property.symm ▸ v.property
  rw [endpointSiteEquiv_apply, plaquetteSplit_cut D q ξ θ ω ⟨p.val.1,
    (mem_torusLabelledPlaquetteCutBonds_iff q p.val.1).mp
      (endpoint_mem_plaquetteCutBonds_of_not_mem_region q p.val hv)⟩ p.val.2]
  simp [plaquetteCutEndpointVal, hv]

omit [NeZero width] [NeZero height] in
private theorem sum_int_identity_collapse [∀ e, DecidableEq (D e)] (q : TV)
    (f : ((e : PInt q) → D e.val × D e.val) → ℂ) :
    (∑ ξ, (∏ e : PInt q, (1 : Matrix (D e.val) (D e.val) ℂ) (ξ e).1 (ξ e).2) * f ξ) =
      ∑ x : TorusLabelledPlaquetteInternalConfig (width := width) (height := height) D q,
        f (fun e ↦ (x e, x e)) := by
  rw [← (endpointPairEquiv (fun e : PInt q ↦ D e.val)).sum_comp]
  exact sum_identityWeight_mul (fun e : PInt q ↦ D e.val)
    (fun β ↦ f (endpointPairEquiv (fun e : PInt q ↦ D e.val) β))

private theorem prod_split_finset {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (f : α → ℂ) :
    (∏ x : α, f x) = (∏ x : {x : α // x ∈ s}, f x.val) * ∏ x : {x : α // x ∉ s}, f x.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s),
    Subsingleton.elim (Subtype.fintype (· ∈ s)) (Finset.Subtype.fintype s)]

private theorem network_slice_mem_depPlaquetteGroundSpace_of_internal_eq_one
    [∀ e, DecidableEq (D e)] (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ)
    (O : (e : TB) → Matrix (D e) (D e) ℂ) (q : TV)
    (hO : ∀ e ∈ PB q, O e = 1) (τ : ManyBody.ComplConfig Phys (PR q)) :
    (fun σ ↦ network tTail tHead D A O ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ))) ∈
      torusLabelledDependentPlaquetteGroundSpace D A q := by
  classical
  let cutFactor (θ : PBdy q) (ω : (p : PExt q) → D p.val.1.val) : ℂ :=
    (∏ e : {e : TB // e ∉ PB q},
        O e.val (plaquetteCutEndpointVal D q θ ω e true)
          (plaquetteCutEndpointVal D q θ ω e false)) *
      ∏ v : {v : TV // v ∉ PR q}, A v.val (fun p ↦ ω ⟨(⟨p.val.1,
        endpoint_mem_plaquetteCutBonds_of_not_mem_region q p.val
          (p.property.symm ▸ v.property)⟩, p.val.2),
        p.property.symm ▸ v.property⟩) (τ v)
  suffices heq :
      (fun σ ↦ network tTail tHead D A O ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ))) =
      ∑ θ, (∑ ω, cutFactor θ ω) • torusLabelledDependentPlaquetteOpenWeight D A q θ by
    rw [heq]; exact Submodule.sum_mem _ fun θ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)
  funext σ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, network]
  rw [← (plaquetteEndpointSplitDep D q).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hbw (ξ : (e : PInt q) → D e.val × D e.val) :
      let β := (plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)
      bondWeight D O β * ∏ v : TV, A v (endpointSiteEquiv tTail tHead D β v)
          ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ) v) =
      (∏ e : PInt q, (1 : Matrix (D e.val) (D e.val) ℂ) (ξ e).1 (ξ e).2) * (cutFactor θ ω *
        ∏ v : {v : TV // v ∈ PR q}, A v.val (endpointSiteEquiv tTail tHead D β v.val) (σ v)) := by
    intro β; rw [bondWeight, prod_split_finset (PB q), prod_split_finset (PR q)]
    have hInt : (∏ e : PInt q, O e.val (β (e.val, true)) (β (e.val, false))) =
        ∏ e : PInt q, (1 : Matrix (D e.val) (D e.val) ℂ) (ξ e).1 (ξ e).2 :=
      Finset.prod_congr rfl fun e _ ↦ by
        dsimp only [β]; rw [hO e.val e.property, plaquetteSplit_int, plaquetteSplit_int]; rfl
    have hCut : (∏ e : {e : TB // e ∉ PB q}, O e.val (β (e.val, true)) (β (e.val, false))) =
        ∏ e : {e : TB // e ∉ PB q},
          O e.val (plaquetteCutEndpointVal D q θ ω e true)
            (plaquetteCutEndpointVal D q θ ω e false) :=
      Finset.prod_congr rfl fun e _ ↦ by dsimp only [β]; rw [plaquetteSplit_cut, plaquetteSplit_cut]
    have hIn : (∏ v : {v : TV // v ∈ PR q}, A v.val (endpointSiteEquiv tTail tHead D β v.val)
          ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ) v.val)) =
        ∏ v : {v : TV // v ∈ PR q}, A v.val (endpointSiteEquiv tTail tHead D β v.val) (σ v) :=
      Finset.prod_congr rfl fun v _ ↦ by rw [ManyBody.cutEquiv_symm_apply_mem σ τ v.property]
    have hOut : (∏ v : {v : TV // v ∉ PR q}, A v.val (endpointSiteEquiv tTail tHead D β v.val)
          ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ) v.val)) =
        ∏ v : {v : TV // v ∉ PR q}, A v.val (fun p ↦ ω ⟨(⟨p.val.1,
          endpoint_mem_plaquetteCutBonds_of_not_mem_region q p.val
            (p.property.symm ▸ v.property)⟩, p.val.2),
          p.property.symm ▸ v.property⟩) (τ v) :=
      Finset.prod_congr rfl fun v _ ↦ by
        dsimp only [β]
        rw [endpointSiteEquiv_plaquetteSplit_outside,
          ManyBody.cutEquiv_symm_apply_not_mem σ τ v.property]
    rw [hInt, hCut, hIn, hOut]; dsimp only [cutFactor]; ac_rfl
  simp_rw [hbw]; rw [sum_int_identity_collapse D q, ← Finset.mul_sum]
  refine congrArg (_ * ·) ?_; unfold torusLabelledDependentPlaquetteOpenWeight
  exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun v _ ↦ by
    rw [endpointSiteEquiv_plaquetteSplit_inside]

private theorem mem_liftedCutSpace_of_depPlaquette_slices [∀ e, DecidableEq (D e)]
    (hD : ∀ e : TB, Nonempty (D e)) (A : (v : TV) → LocalConfig tTail tHead D v → Phys v → ℂ)
    (q : TV) {Ψ : ManyBody.Config Phys → ℂ}
    (hslice : ∀ τ : ManyBody.ComplConfig Phys (PR q),
      (fun σ ↦ Ψ ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ))) ∈
        torusLabelledDependentPlaquetteGroundSpace D A q) :
    Ψ ∈ liftedCutSpace tTail tHead D A (PR q) (PC q) := by
  classical
  have hcoeff : ∀ τ : ManyBody.ComplConfig Phys (PR q), ∃ c : PBdy q → ℂ,
      ∀ σ, Ψ ((ManyBody.cutEquiv Phys (PR q)).symm (σ, τ)) =
        ∑ θ, c θ * torusLabelledDependentPlaquetteOpenWeight D A q θ σ := fun τ ↦ by
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hslice τ)
    rw [Finsupp.sum_fintype f _ (by intro _; simp)] at hf
    exact ⟨fun θ ↦ f θ, fun σ ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hf.symm σ⟩
  choose c hc using hcoeff
  let ω₀ : (p : PExt q) → D p.val.1.val := fun p ↦ Classical.choice (hD p.val.1.val)
  let M : CutConfig (PC q) D × OutsidePhysicalConfig (PR q) Phys → ℂ := fun z ↦
    if ∀ p : PExt q, z.1 p.val = ω₀ p then
      c z.2 (fun p ↦ z.1 (⟨p.val.1,
        (mem_torusLabelledPlaquetteCutBonds_iff q p.val.1).mpr p.property.2⟩,
        p.val.2))
    else 0
  refine ⟨M, funext fun η ↦ ?_⟩
  change liftedCutCoeff tTail tHead D A (PR q) (PC q) M η = Ψ η; unfold liftedCutCoeff
  rw [← (plaquetteEndpointSplitDep D q).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Fintype.sum_prod_type]
  have hM (ξ θ ω) : M (cutRestriction D (PC q) ((plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)),
      outsidePhysicalRestriction (PR q) η) =
      if ω = ω₀ then c (outsidePhysicalRestriction (PR q) η) θ else 0 := by
    have hExt : (∀ p : PExt q, cutRestriction D (PC q)
        ((plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)) p.val = ω₀ p) ↔ ω = ω₀ := by
      rw [funext_iff]; refine forall_congr' fun p ↦ ?_
      rw [cutRestriction, plaquetteSplit_cut D q ξ θ ω
        ⟨p.val.1.val,
          (mem_torusLabelledPlaquetteCutBonds_iff q p.val.1.val).mp p.val.1.property⟩ p.val.2]
      simp [plaquetteCutEndpointVal, p.property]
    dsimp only [M]; rw [if_congr hExt rfl rfl]; split_ifs
    · congr 1; funext p
      rw [cutRestriction, plaquetteSplit_cut D q ξ θ ω ⟨p.val.1, p.property.2⟩ p.val.2]
      simp [plaquetteCutEndpointVal, p.property.1]
    · rfl
  have hW (ξ θ ω) : cutInteriorWeight D (PC q) ((plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)) =
      ∏ e : PInt q, (1 : Matrix (D e.val) (D e.val) ℂ) (ξ e).1 (ξ e).2 := by
    rw [cutInteriorWeight, prod_split_finset (PB q),
      Finset.prod_eq_one (s := Finset.univ)
        (f := fun e : {e : TB // e ∉ PB q} ↦
          if e.val ∈ PC q then (1 : ℂ) else (1 : Matrix (D e.val) (D e.val) ℂ) _ _)
        (fun e _ ↦ by simp [e.property]), mul_one]
    exact Finset.prod_congr rfl fun e _ ↦ by
      simp only [mem_torusLabelledPlaquetteCutBonds_iff, e.property, not_true_eq_false, ↓reduceIte]
      rw [plaquetteSplit_int, plaquetteSplit_int]; rfl
  simp_rw [hM, hW]
  have hcollapse (θ : PBdy q) :
      (∑ ω, ∑ ξ, ((if ω = ω₀ then c (outsidePhysicalRestriction (PR q) η) θ else 0) *
          ∏ e : PInt q, (1 : Matrix (D e.val) (D e.val) ℂ) (ξ e).1 (ξ e).2) *
          ∏ v ∈ PR q, A v (endpointSiteEquiv tTail tHead D
            ((plaquetteEndpointSplitDep D q).symm (ξ, θ, ω)) v) (η v)) =
      c (outsidePhysicalRestriction (PR q) η) θ *
        torusLabelledDependentPlaquetteOpenWeight D A q θ (fun v ↦ η v.val) := by
    rw [Finset.sum_eq_single ω₀ (fun ω _ hω ↦ by simp only [hω, ↓reduceIte, Finset.univ_eq_attach,
      zero_mul, Finset.sum_const_zero]) (by simp only [Finset.mem_univ,
      not_true_eq_false, ↓reduceIte, Finset.univ_eq_attach, IsEmpty.forall_iff])]
    simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum]; congr 1
    rw [sum_int_identity_collapse D q]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.prod_coe_sort (PR q)]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [endpointSiteEquiv_plaquetteSplit_inside]
  simp_rw [hcollapse]
  have hη := hc (outsidePhysicalRestriction (PR q) η) (fun v ↦ η v.val)
  change Ψ ((ManyBody.cutEquiv Phys (PR q)).symm (ManyBody.cutEquiv Phys (PR q) η)) = _ at hη
  rw [Equiv.symm_apply_apply] at hη; exact hη.symm

end LabelledDependentPlaquetteParent

/-! ### Full nonuniform labelled-bond parent classification (`width, height ≥ 2`) -/

section LabelledNonuniformClassification

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Finite G]
variable (D : TorusLabelledBond width height → Type*) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
variable {Phys : TorusVertex width height → Type*}
variable [∀ v, Fintype (Phys v)] [∀ v, DecidableEq (Phys v)]
variable (U : (e : TorusLabelledBond width height) → G →* Matrix (D e) (D e) ℂ)
variable (A : (v : TorusVertex width height) →
  LocalConfig (torusLabelledBondTail (width := width) (height := height))
    torusLabelledBondHead D v → Phys v → ℂ)
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "PC" => torusLabelledPlaquetteCutBonds (width := width) (height := height)

private theorem plaquetteBonds_not_mem_own_seamCut (q : TV) {e : TB}
    (he : e ∈ torusLabelledPlaquetteBonds q) : e ∉ torusSeamCutBonds q.1 q.2 := by
  simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp

omit [Fact (1 < width)] [Fact (1 < height)] [Finite G] in
private theorem mem_commutingClosureSpan_of_mem_iInf_plaquetteCutSpace [Fintype G]
    {Phys' : TorusVertex width height → Type*}
    (A' : (v : TorusVertex width height) → LocalConfig tTail tHead D v → Phys' v → ℂ)
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v g, localSiteMap tTail tHead D A' v ∘ₗ
      incidentRepresentation tTail tHead D U v g = localSiteMap tTail tHead D A' v)
    {χ : ManyBody.Config (fun v ↦ LocalConfig tTail tHead D v) → ℂ}
    (hχ : χ ∈ ⨅ q : TV, cutSpace tTail tHead D
      (DependentBondNetwork.averagingSite tTail tHead D U) (PC q)) :
    (Matrix.piKronecker
        (fun v ↦ LinearMap.toMatrix' (localSiteMap tTail tHead D A' v))).mulVecLin χ ∈
      torusLabelledDependentCommutingClosureSpan D U A' := by
  have hcuts : ∀ q : TV, χ ∈ cutSpace tTail tHead D
      (DependentBondNetwork.averagingSite tTail tHead D U) (PC q) := (Submodule.mem_iInf _).mp hχ
  have hfixed :
      averagingProjector tTail tHead D (incidentRepresentation tTail tHead D U) χ = χ := by
    obtain ⟨M, hM⟩ := hcuts 0; rw [← hM]; exact averagingProjector_cutMap tTail tHead D _ (PC 0) M
  have hproj : χ = ∑ p : TB → G, bondCoefficientExtraction tTail tHead D U p χ •
      averagingProjector tTail tHead D (incidentRepresentation tTail tHead D U)
        (representationBondProduct tTail tHead D U p) := by
    conv_lhs => rw [← hfixed, eq_sum_extracted_bondProducts_of_mem_cutSpaces tTail tHead D U hU PC
      exists_not_mem_torusLabelledPlaquetteCutBonds hcuts]
    rw [map_sum]; simp_rw [map_smul]
  rw [hproj, map_sum]; refine Submodule.sum_mem _ fun p _ ↦ ?_; rw [map_smul]
  rcases Classical.em
      (IsTorusFlat (torusLabelledBondPair p).1 (fun v ↦ ((torusLabelledBondPair p).2 v)⁻¹)) with
    hp | hp
  · obtain ⟨r, g, h, hgh, hr⟩ := exists_torusLabelledBondGauge_eq_closure p hp
    have hnet : averagingProjector tTail tHead D (incidentRepresentation tTail tHead D U)
          (representationBondProduct tTail tHead D U p) =
        torusLabelledDependentClosure D U
          (DependentBondNetwork.averagingSite tTail tHead D U) g h := by
      rw [show representationBondProduct tTail tHead D U p =
          network tTail tHead D (identitySite tTail tHead D) (fun e ↦ U e (p e)) from
        funext fun σ ↦ (network_identitySite tTail tHead D _ σ).symm,
        averagingProjector_network_identitySite]
      funext σ; have hg := network_averagingSite_vertexGauge tTail tHead D U p r σ
      simp_rw [hr] at hg; exact hg.symm
    rw [hnet, torusLabelledDependentClosure, physicalMap_network]
    unfold DependentBondNetwork.averagingSite
    rw [physicalMap_recover_representationAveragingSite tTail tHead D _ A' hA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(g, h), hgh⟩, rfl⟩)
  · have hzero : bondCoefficientExtraction tTail tHead D U p χ = 0 := by
      rw [isTorusFlat_iff_bond] at hp; obtain ⟨q, hq⟩ := not_forall.mp hp; by_contra hne
      obtain ⟨r, hr⟩ := exists_vertexLabels_of_bondCoefficientExtraction_ne_zero
        tTail tHead D U hU (PC q) p (hcuts q) hne
      exact hq (torusLabelledPlaquette_flat_of_relative p r q hr)
    rw [hzero, zero_smul]; exact Submodule.zero_mem _

/-- **SCP10 Theorem 5.5 on all labelled-bond tori `width, height ≥ 2`:** the intersection of all
plaquette cut spaces equals the span of commuting closures, for independent finite virtual/physical
alphabets, link-dependent semi-regular `U_e`, and site-dependent `G`-injective `A_v`.
Source: SCP10, Theorem 5.5, `Papers/1001.3807/paper_v3.tex`, lines 1424–1513. -/
theorem iInf_torusLabelledPlaquetteCutSpace_eq_commutingClosureSpan
    {Phys' : TorusVertex width height → Type*} [∀ v, Finite (Phys' v)]
    (A' : (v : TorusVertex width height) →
      LocalConfig tTail tHead D v → Phys' v → ℂ)
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A' v)) :
    (⨅ q : TV, cutSpace tTail tHead D A' (PC q)) =
      torusLabelledDependentCommutingClosureSpan D U A' := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · classical
    let _ := Fintype.ofFinite G
    let (v : TV) := Fintype.ofFinite (Phys' v)
    rw [iInf_cutSpace_eq_map_representationAveragingSite tTail tHead D (0 : TV)
      (incidentRepresentation tTail tHead D U) A' hA PC]
    rintro _ ⟨χ, hχ, rfl⟩
    exact mem_commutingClosureSpan_of_mem_iInf_plaquetteCutSpace D U A' hU
      (fun v ↦ (hA v).invariant) hχ
  · rintro _ ⟨⟨⟨g, h⟩, hgh⟩, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun q ↦ ?_
    obtain ⟨r, hr⟩ := exists_torusLabelledClosureGauge g h hgh q.1 q.2
    have hnet : torusLabelledDependentClosure D U A' g h =
        network tTail tHead D A' (fun e ↦ U e (torusLabelledClosureAt g h q.1 q.2 e)) := by
      unfold torusLabelledDependentClosure
      rw [← network_vertexGauge_of_invariant tTail tHead D U A' (fun v ↦ (hA v).invariant)
        (torusLabelledClosure g h) r]
      simp_rw [hr]
    dsimp only
    rw [hnet]
    refine network_mem_cutSpace_of_eq_one tTail tHead D A' (PC q) _ fun e he ↦ ?_
    rw [mem_torusLabelledPlaquetteCutBonds_iff, not_not] at he
    rw [torusLabelledClosureAt_eq_one_of_not_mem g h q.1 q.2 e
      (plaquetteBonds_not_mem_own_seamCut q he), map_one]

section ArbitraryParent

variable (P : (q : TorusVertex width height) →
  Matrix (ManyBody.RegionConfig Phys (torusLabelledPlaquetteRegion q))
    (ManyBody.RegionConfig Phys (torusLabelledPlaquetteRegion q)) ℂ)

/-- Every commuting nonuniform labelled-bond closure lies in the kernel of every complete positive
four-spin labelled plaquette parent Hamiltonian (`w, h ≥ 2`), requiring only local invariance.
Source: SCP10, Theorem 5.7, lines 1526–1560. -/
theorem torusLabelledDependentCommutingClosureSpan_le_parentKernel
    (hA : ∀ v g, localSiteMap tTail tHead D A v ∘ₗ
      incidentRepresentation tTail tHead D U v g = localSiteMap tTail tHead D A v)
    (hP : ∀ q, IsTorusLabelledDependentPlaquetteParent D A q (P q)) :
    torusLabelledDependentCommutingClosureSpan D U A ≤
      (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian).ker := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨⟨g, h⟩, hgh⟩, rfl⟩
  change (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian *ᵥ
    torusLabelledDependentClosure D U A g h = 0
  rw [ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
    (fun q ↦ ManyBody.posSemidef_place (hP q).1)]
  intro q
  rw [ManyBody.Interaction.ofPlace_term, place_depPlaquetteParent_mulVec_eq_zero_iff D A q (hP q)]
  intro τ; obtain ⟨r, hr⟩ := exists_torusLabelledClosureGauge g h hgh q.1 q.2
  unfold torusLabelledDependentClosure
  rw [← network_vertexGauge_of_invariant tTail tHead D U A hA (torusLabelledClosure g h) r]
  simp_rw [hr]
  refine network_slice_mem_depPlaquetteGroundSpace_of_internal_eq_one D A _ q (fun e he ↦ ?_) τ
  rw [torusLabelledClosureAt_eq_one_of_not_mem g h q.1 q.2 e
    (plaquetteBonds_not_mem_own_seamCut q he), map_one]

/-- **SCP10 Theorem 5.7 on all labelled-bond tori `width, height ≥ 2` (fully nonuniform):**
for link-dependent semi-regular `U_e`, independent finite physical spaces `Phys_v`, site-dependent
`G`-injective `A_v`, and any complete positive four-spin labelled plaquette parent `P_q`, the full
parent kernel equals the commuting closure span (no `w, h ≥ 3`, unitarity, or `G`-isometry).
Source: SCP10, Theorem 5.7, `Papers/1001.3807/paper_v3.tex`, lines 1526–1560. -/
theorem ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v))
    (hP : ∀ q, IsTorusLabelledDependentPlaquetteParent D A q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian).ker =
      torusLabelledDependentCommutingClosureSpan D U A := by
  let _ := Fintype.ofFinite G
  refine le_antisymm ?_ (torusLabelledDependentCommutingClosureSpan_le_parentKernel D U A P
    (fun v ↦ (hA v).invariant) hP)
  intro Ψ hΨ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
      (fun q ↦ ManyBody.posSemidef_place (hP q).1)] at hΨ
  have hlifted : Ψ ∈ ⨅ q : TV, liftedCutSpace tTail tHead D A (PR q) (PC q) :=
    (Submodule.mem_iInf _).mpr fun q ↦ mem_liftedCutSpace_of_depPlaquette_slices D
      (fun e ↦ ThreeBlockDependent.nonempty_of_isSemiRegular (U e) (hU e)) A q
      ((place_depPlaquetteParent_mulVec_eq_zero_iff D A q (hP q) Ψ).mp
        (by simpa only [ManyBody.Interaction.ofPlace_term] using hΨ q))
  rw [iInf_liftedCutSpace_eq_map_representationAveragingSite tTail tHead D (0 : TV)
    (incidentRepresentation tTail tHead D U) A hA PR PC
    endpoint_mem_plaquetteCutBonds_of_not_mem_region
    (fun v ↦ Or.inl ⟨v, by simp [torusLabelledPlaquetteRegion]⟩)] at hlifted
  obtain ⟨χ, hχ, hrec⟩ := hlifted
  rw [← hrec]
  exact mem_commutingClosureSpan_of_mem_iInf_plaquetteCutSpace D U A hU
    (fun v ↦ (hA v).invariant) hχ

/-- **SCP10 Theorem 5.9 on all labelled-bond tori `width, height ≥ 2` (fully nonuniform):**
ground-space dimension equals the simultaneous-conjugacy class count of commuting pairs. -/
theorem finrank_ker_torusLabelledDependentPlaquetteParent
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v))
    (hP : ∀ q, IsTorusLabelledDependentPlaquetteParent D A q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  rw [ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan D U A P hU hA hP]
  exact finrank_torusLabelledDependentCommutingClosureSpan D U A hU hA

omit [Finite G] in
/-- Centralizer-sum form of the nonuniform labelled-bond parent ground-space dimension (`w, h ≥ 2`).
Source: SCP10, Theorem 5.9, lines 1582–1621. -/
theorem finrank_ker_torusLabelledDependentPlaquetteParent_eq_sum_card_centralizer [Fintype G]
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v))
    (hP : ∀ q, IsTorusLabelledDependentPlaquetteParent D A q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian).ker =
      open Classical in
      ∑ C : ConjClasses G, Nat.card (ConjClasses (Subgroup.centralizer ({C.out} : Set G))) := by
  rw [finrank_ker_torusLabelledDependentPlaquetteParent D U A P hU hA hP]
  exact card_commutingPairConjugacyClass_eq_sum_card_centralizer

/-- **Nonuniform ground-state criterion without `G`-isometry (`width, height ≥ 2`):**
the total positive plaquette parent Hamiltonian annihilates
`torusLabelledDependentClosure D U A g h` if and only if `Commute g h`.
Source: SCP10, Theorems 5.5, 5.7, and 5.9. -/
theorem torusLabelledDependentPlaquetteHamiltonian_commutingClosure_iff
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v))
    (hP : ∀ q, IsTorusLabelledDependentPlaquetteParent D A q (P q)) (g h : G) :
    (ManyBody.Interaction.ofPlace (X := Phys) PR P).hamiltonian *ᵥ
      torusLabelledDependentClosure D U A g h = 0 ↔ Commute g h := by
  classical
  let _ := Fintype.ofFinite G
  refine ⟨fun hzero ↦ ?_, fun hgh ↦ LinearMap.mem_ker.mp <|
    torusLabelledDependentCommutingClosureSpan_le_parentKernel D U A P
      (fun v ↦ (hA v).invariant) hP (Submodule.subset_span ⟨⟨(g, h), hgh⟩, rfl⟩)⟩
  have hmem : torusLabelledDependentClosure D U A g h ∈
      torusLabelledDependentCommutingClosureSpan D U A :=
    (ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan D U A P hU hA hP) ▸
      LinearMap.mem_ker.mpr hzero
  rw [torusLabelledDependentCommutingClosureSpan,
    range_labelledDependentClosure_commuting D U A (fun v ↦ (hA v).invariant)] at hmem
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let f := torusLabelledDependentClosureClass D U A (fun v ↦ (hA v).invariant)
  have hl' : Finsupp.linearCombination ℂ f (l.mapDomain Subtype.val) =
      Finsupp.linearCombination ℂ f (Finsupp.single (pairConjugacyClass G (g, h)) 1) := by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, one_smul]; exact hl
  have hsupp : pairConjugacyClass G (g, h) ∈ (l.mapDomain Subtype.val).support := by
    rw [linearIndependent_torusLabelledDependentClosureClass D U A hU hA hl']; simp
  obtain ⟨⟨C, hC⟩, _, hEq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hsupp)
  dsimp only at hEq; rw [hEq] at hC; exact hC

end ArbitraryParent

/-- Canonical orthogonal projector specialization of the nonuniform labelled-bond kernel equality
and dimension formula (`width, height ≥ 2`). Source: SCP10, Theorems 5.7 and 5.9. -/
theorem ker_and_finrank_torusLabelledDependentPlaquetteProjector
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective (incidentRepresentation tTail tHead D U v)
      (localSiteMap tTail tHead D A v)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := Phys) PR
        (torusLabelledDependentPlaquetteProjector D A)).hamiltonian).ker =
      torusLabelledDependentCommutingClosureSpan D U A ∧
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := Phys) PR
        (torusLabelledDependentPlaquetteProjector D A)).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) :=
  ⟨ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan D U A _ hU hA
      (isTorusLabelledDependentPlaquetteParent_projector D A),
    finrank_ker_torusLabelledDependentPlaquetteParent D U A _ hU hA
      (isTorusLabelledDependentPlaquetteParent_projector D A)⟩

end LabelledNonuniformClassification

/-! ### Four-block (`2 × 2`) four-cut closure theorem (SCP10, Theorem 5.5) -/

section FourCutClosure

variable {G : Type*} [Group G] [Finite G]
variable (D : TorusLabelledBond 2 2 → Type*) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
variable {Phys : TorusVertex 2 2 → Type*}

/-- Intersection of the four seam-cut spaces on the `2 × 2` labelled-bond torus.
Source: SCP10, Theorem 5.5 and equation `eq:2d:closure-intersection`, lines 1424–1513. -/
def torusLabelledFourCutSpace
    (A : (v : TorusVertex 2 2) →
      LocalConfig (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D v → Phys v → ℂ) :
    Submodule ℂ (ManyBody.Config Phys → ℂ) :=
  ⨅ q : TorusVertex 2 2,
    cutSpace (torusLabelledBondTail (width := 2) (height := 2)) torusLabelledBondHead D A
      (torusSeamCutBonds q.1 q.2)

private theorem torusSeamCutBonds_two_eq_plaquetteCutBonds (q : TorusVertex 2 2) :
    torusSeamCutBonds (width := 2) (height := 2) q.1 q.2 =
      torusLabelledPlaquetteCutBonds (width := 2) (height := 2) q := by
  rcases q with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- **SCP10 Theorem 5.5 (four-block closure for independently sized `G`-injective tensors):**
the intersection of the four `2 × 2` seam-cut spaces equals the commuting closure span,
with no common virtual/physical dimension, unitarity, or `G`-isometry assumptions.
Source: SCP10, Theorem 5.5, `Papers/1001.3807/paper_v3.tex`, lines 1424–1513. -/
theorem torusLabelledFourCutSpace_eq_commutingClosureSpan [∀ v, Finite (Phys v)]
    (U : (e : TorusLabelledBond 2 2) → G →* Matrix (D e) (D e) ℂ)
    (A : (v : TorusVertex 2 2) →
      LocalConfig (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D v → Phys v → ℂ)
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective
      (incidentRepresentation (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D U v)
      (localSiteMap (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D A v)) :
    torusLabelledFourCutSpace D A = torusLabelledDependentCommutingClosureSpan D U A := by
  have : Fact (1 < 2) := ⟨by decide⟩
  rw [torusLabelledFourCutSpace]
  simp_rw [torusSeamCutBonds_two_eq_plaquetteCutBonds]
  exact iInf_torusLabelledPlaquetteCutSpace_eq_commutingClosureSpan D U A hU hA

/-- Exact dimension of the `2 × 2` four-cut space: number of commuting pair conjugacy classes.
Source: SCP10, Theorems 5.5 and 5.9, lines 1424–1621. -/
theorem finrank_torusLabelledFourCutSpace [∀ v, Finite (Phys v)]
    (U : (e : TorusLabelledBond 2 2) → G →* Matrix (D e) (D e) ℂ)
    (A : (v : TorusVertex 2 2) →
      LocalConfig (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D v → Phys v → ℂ)
    (hU : ∀ e, Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (U e)))
    (hA : ∀ v, IsGInjective
      (incidentRepresentation (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D U v)
      (localSiteMap (torusLabelledBondTail (width := 2) (height := 2))
        torusLabelledBondHead D A v)) :
    Module.finrank ℂ (torusLabelledFourCutSpace D A) =
      Nat.card (CommutingPairConjugacyClass G) := by
  rw [torusLabelledFourCutSpace_eq_commutingClosureSpan D U A hU hA]
  exact finrank_torusLabelledDependentCommutingClosureSpan D U A hU hA

end FourCutClosure

/-! ### Exact odd-period Kitaev checkerboard bipartiteness no-go -/

section CheckerboardObstruction

/-- Proper two-coloring (checkerboard bipartition) of `TorusLabelledBond width height`: every
bond joins two vertices of opposite color. Source: SCP10, Section 7.1, lines 2718–2827. -/
def IsTorusLabelledCheckerboardColoring {width height : ℕ}
    (c : TorusVertex width height → Bool) : Prop :=
  ∀ e : TorusLabelledBond width height, c (torusLabelledBondTail e) ≠ c (torusLabelledBondHead e)

/-- Canonical parity two-coloring assigning `true` to even coordinate sum `x.val + y.val`. -/
def torusLabelledCheckerboardColoring {width height : ℕ} (v : TorusVertex width height) : Bool :=
  decide (Even (v.1.val + v.2.val))

private theorem zmod_val_add_one_mod_two {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    (x + 1).val % 2 = (x.val + 1) % 2 := by
  rw [show (x + 1).val = (x.val + 1) % n by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.val_natCast _ _, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hn)]

/-- When both periods are even and positive, `torusLabelledCheckerboardColoring` is proper. -/
theorem isTorusLabelledCheckerboardColoring_parity {width height : ℕ}
    [NeZero width] [NeZero height] (hw : Even width) (hh : Even height) :
    IsTorusLabelledCheckerboardColoring
      (torusLabelledCheckerboardColoring (width := width) (height := height)) := by
  rintro ⟨⟨x, y⟩, b⟩; cases b <;>
    simp only [torusLabelledBondTail, torusLabelledBondHead, Bool.false_eq_true, ↓reduceIte,
      torusLabelledCheckerboardColoring, ne_eq, decide_eq_decide, Nat.even_iff]
  · have hx := zmod_val_add_one_mod_two hw x; omega
  · have hy := zmod_val_add_one_mod_two hh y; omega

private theorem even_of_zmod_alternating {n : ℕ} [NeZero n] (f : ZMod n → Bool)
    (hf : ∀ x, f (x + 1) ≠ f x) : Even n := by
  have hiter : ∀ k : ℕ, f (k : ZMod n) = if Even k then f 0 else !f 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hne := hf (k : ZMod n); rw [ih] at hne; rw [Nat.cast_add, Nat.cast_one]
      by_cases hk : Even k <;> simp only [hk, Nat.even_add_one, not_true_eq_false,
        not_false_eq_true, ↓reduceIte] at hne ⊢ <;>
        cases h0 : f 0 <;> cases h1 : f ((k : ZMod n) + 1) <;> simp_all
  have hn := hiter n; rw [ZMod.natCast_self] at hn
  by_contra hodd; simp only [hodd, ↓reduceIte] at hn; cases h0 : f 0 <;> simp [h0] at hn

/-- **Exact bipartiteness characterization of periodic square tori:** `TorusLabelledBond w h`
admits a proper checkerboard two-coloring iff both `width` and `height` are even. SCP10, §7.1. -/
theorem exists_torusLabelledCheckerboardColoring_iff {width height : ℕ}
    [NeZero width] [NeZero height] :
    (∃ c : TorusVertex width height → Bool, IsTorusLabelledCheckerboardColoring c) ↔
      Even width ∧ Even height :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨even_of_zmod_alternating (fun x ↦ c (x, 0)) fun x ↦ (hc ((x, 0), false)).symm,
      even_of_zmod_alternating (fun y ↦ c (0, y)) fun y ↦ hc ((0, y), true)⟩,
    fun ⟨hw, hh⟩ ↦ ⟨torusLabelledCheckerboardColoring,
      isTorusLabelledCheckerboardColoring_parity hw hh⟩⟩

/-- **Exact odd-period Kitaev checkerboard bipartiteness no-go:** whenever `width` or `height` is
odd, no proper two-coloring of `TorusLabelledBond width height` exists. SCP10, Section 7.1. -/
theorem not_exists_torusLabelledCheckerboardColoring_of_odd {width height : ℕ}
    [NeZero width] [NeZero height] (hodd : Odd width ∨ Odd height) :
    ¬ ∃ c : TorusVertex width height → Bool, IsTorusLabelledCheckerboardColoring c := by
  rw [exists_torusLabelledCheckerboardColoring_iff]; rintro ⟨hw, hh⟩
  rcases hodd with ho | ho <;> exact Nat.not_even_iff_odd.mpr ho (by assumption)

/-- **Simple-graph torus bipartiteness characterization (`width, height ≥ 2`):** `torusGraph w h`
admits a proper two-coloring if and only if both `width` and `height` are even. SCP10, §7.1. -/
theorem exists_torusGraph_twoColoring_iff {width height : ℕ}
    [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] :
    (∃ c : TorusVertex width height → Bool,
        ∀ u v, (torusGraph width height).Adj u v → c u ≠ c v) ↔
      Even width ∧ Even height := by
  rw [← exists_torusLabelledCheckerboardColoring_iff (width := width) (height := height)]
  refine exists_congr fun c ↦ ⟨fun h e ↦ ?_, fun h u v huv ↦ ?_⟩
  · rcases e with ⟨⟨x, y⟩, b⟩; cases b
    · exact h (x, y) (x + 1, y) (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact h (x, y + 1) (x, y) (Or.inr ⟨rfl, Or.inr rfl⟩)
  · rcases huv with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · rw [show v = (u.1 + 1, u.2) from Prod.ext hx.symm hy.symm]; exact h (u, false)
    · rw [show u = (v.1 + 1, v.2) from Prod.ext hx.symm hy]; exact (h (v, false)).symm
    · rw [show v = (u.1, u.2 + 1) from Prod.ext hx.symm hy.symm]; exact (h (u, true)).symm
    · rw [show u = (v.1, v.2 + 1) from Prod.ext hx hy.symm]; exact h (v, true)

/-- On every doubled-period torus `(width * 2) × (height * 2)`, the canonical checkerboard parity
coloring agrees with the Kitaev sublattice assignment `decide (p.2 = 0 ∨ p.2 = 2)` under
`kitaevPeriodicTilingEquiv`. Source: SCP10, Section 7.1, lines 2755–2827. -/
theorem torusLabelledCheckerboardColoring_kitaevPeriodicTilingEquiv {width height : ℕ}
    [NeZero width] [NeZero height] (p : TorusVertex width height × Fin 4) :
    torusLabelledCheckerboardColoring (kitaevPeriodicTilingEquiv p) =
      decide (p.2 = 0 ∨ p.2 = 2) := by
  rcases p with ⟨⟨x, y⟩, i⟩
  have hval (n : ℕ) [NeZero n] (z : ZMod n) (b : Fin 2) :
      (kitaevDoubleCoordinateEquiv n (z, b)).val = b.val + 2 * z.val := by
    rw [kitaevDoubleCoordinateEquiv_apply, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hz := ZMod.val_lt z; have hb := b.isLt; omega
  have hpar (a b : ℕ) : (a + 2 * x.val + (b + 2 * y.val)) % 2 = (a + b) % 2 := by omega
  fin_cases i <;>
    simp [torusLabelledCheckerboardColoring, kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
      hval, Nat.even_iff, hpar]

end CheckerboardObstruction

end TNLean.PEPS
