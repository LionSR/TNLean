/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.DependentProducts
public import TNLean.PEPS.Tensor.GraphState.RegularOpenRegion
public import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegion
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
public import TNLean.PEPS.Tensor.Region.RegionPhysicalMap

/-!
# Canonical projector coordinates for actual twisted regular regions

An oriented regular-bond operator multiplies the label at the larger endpoint.
The canonical physical row remains the original family's incident half-edge
coordinates (`RegionHalfEdgeConfig`). The same local physical maps expose these
coordinates and recover the original contracted tensor for every choice of bond
operators, including operators on crossing bonds and the untwisted case `u = 1`.
No connectedness or region Gram identity is used.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807,
`eq:2d:peps-with-ug-uh` and Observation `obs:iso:accessible-virt`,
`Papers/1001.3807/paper_v3.tex`, lines 1515–1525 and 1765–1920.

**Local fix (normalization):** The normalized adjoint is divided by the positive
site factor allowed by `IsGIsometric`, as documented in
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The physical coordinates exposed by the regular projector at the sites of
an open region: one group label on each incident half-edge. -/
abbrev RegionHalfEdgeConfig (G : Type*) (R : Finset V) :=
  (w : {w : V // w ∈ R}) → IncidentEdge Γ w.val → G

/-- With the canonical regular-projector coefficients, the local physical map
is exactly the regular averaging projector. -/
theorem regularSiteMap_regularLegProjector
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    regularSiteMap (fun η α : ι → G => regularLegProjector ι α η) =
      (regularLegRepresentation (G := G) ι).averageMap := by
  change Matrix.mulVecLin (LinearMap.toMatrix' _) = _
  exact LinearMap.mulVecLin_toMatrix' _

/-- The canonical coefficient map is regular G-isometric with factor one.
Source: SCP10, Observation `obs:iso:accessible-virt`, lines 1765–1784. -/
theorem isGIsometric_regularLegProjector
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsGIsometric (regularLegRepresentation (G := G) ι)
      (regularSiteMap (fun η α : ι → G => regularLegProjector ι α η)) := by
  rw [regularSiteMap_regularLegProjector]
  let ρ := regularLegRepresentation (G := G) ι
  have hinv : ∀ g, ρ.averageMap ∘ₗ ρ g = ρ.averageMap := by
    intro g
    change ρ.averageMap * ρ g = ρ.averageMap
    rw [Representation.averageMap, ← Representation.asAlgebraHom_single_one,
      ← map_mul, GroupAlgebra.mul_average_right]
  refine ⟨⟨hinv, ?_⟩, 1, zero_lt_one, ?_⟩
  · intro x hx hzero
    rwa [ρ.averageMap_id x hx] at hzero
  · intro x hx y hy
    rw [ρ.averageMap_id x hx, ρ.averageMap_id y hy]
    simp only [Complex.ofReal_one, one_mul]

/-- A local G-injective inverse recovers the canonical regular projector
coefficients. Source: SCP10, Definition 5.1(ii), lines 1278–1296. -/
theorem IsGInjective.exists_regularProjectorCoefficients
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {a : (ι → G) → κ → ℂ}
    (ha : IsGInjective (regularLegRepresentation ι) (regularSiteMap a)) :
    ∃ F : Matrix (ι → G) κ ℂ, ∀ α η : ι → G,
      (∑ s : κ, F α s * a η s) = regularLegProjector ι α η := by
  classical
  obtain ⟨-, L, hL⟩ := (isGInjective_iff_exists_leftInverse _ _).mp ha
  refine ⟨LinearMap.toMatrix' L, fun α η => ?_⟩
  have hmat := congrArg LinearMap.toMatrix' hL
  rw [LinearMap.toMatrix'_comp, toMatrix_regularSiteMap] at hmat
  exact congrFun (congrFun hmat α) η

/-- The adjoint coefficients of a regular isometric site recover the canonical
projector coefficients after division by its positive isometry factor. -/
theorem IsGIsometric.exists_regularProjectorCoefficients
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {a : (ι → G) → κ → ℂ}
    (ha : IsGIsometric (regularLegRepresentation ι) (regularSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ α η : ι → G,
      (∑ s : κ, ((c : ℂ)⁻¹ * star (a α s)) * a η s) =
        regularLegProjector ι α η := by
  obtain ⟨c, hc, h⟩ := ha.exists_regularSiteGram
  refine ⟨c, hc, fun α η => ?_⟩
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hgram : (∑ s : κ, star (a α s) * a η s) =
      (c : ℂ) * regularLegProjector ι α η := by
    rw [h, regularLegProjector_apply]
    simp only [div_eq_mul_inv, mul_assoc]
  calc
    _ = (c : ℂ)⁻¹ * ∑ s : κ, star (a α s) * a η s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact mul_assoc _ _ _
    _ = _ := by rw [hgram, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

/-- An invariant regular site is unchanged when its virtual projector is
inserted. This is the reverse local operation in SCP10 Observation
`obs:iso:accessible-virt`, lines 1765–1784. -/
theorem IsGInjective.regularSiteMap_projector_coefficients
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {a : (ι → G) → κ → ℂ}
    (ha : IsGInjective (regularLegRepresentation ι) (regularSiteMap a))
    (s : κ) (η : ι → G) :
    (∑ α : ι → G, a α s * regularLegProjector ι α η) = a η s := by
  have hmap : regularSiteMap a ∘ₗ (regularLegRepresentation ι).averageMap =
      regularSiteMap a := LinearMap.ext (apply_averageMap_of_forall_comp_eq ha.invariant)
  have hmat := congrArg LinearMap.toMatrix' hmap
  rw [LinearMap.toMatrix'_comp, toMatrix_regularSiteMap] at hmat
  exact congrFun (congrFun hmat s) η

/-- The canonical region matrix after insertion of arbitrary oriented regular
bond operators. Its physical rows are the original incident half-edge labels.
Source: SCP10, lines 1515–1525 and 1765–1820. -/
noncomputable def regularProjectorTwistedRegionMatrix (R : Finset V) (u : Edge Γ → G) :
    Matrix (RegionHalfEdgeConfig (Γ := Γ) G R)
      ({f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G) ℂ :=
  fun α θ => ∑ η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
    if (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
        η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ then
      ∏ w : {w : V // w ∈ R},
        regularLegProjector (IncidentEdge Γ w.val) (α w)
          (regularTwistedLabels u w.val
            (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩))
    else 0

/-- Literal canonical contraction with a scalar weight on the incident bond labels.
Source: SCP10, diagonal charge insertion, lines 2449–2486 and 2569–2581. -/
noncomputable def regularProjectorWeightedTwistedRegionMatrix (R : Finset V)
    (u : Edge Γ → G) (F : ({e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G) → ℂ) :
    Matrix (RegionHalfEdgeConfig (Γ := Γ) G R) ({e : Edge Γ //
      ManyBody.IsRegionBoundaryEdge R e} → G) ℂ :=
  fun α θ => ∑ η : {e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G,
    if (fun f : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
      η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ then
      F η * ∏ w : {v : V // v ∈ R}, regularLegProjector (IncidentEdge Γ w.val) (α w)
        (regularTwistedLabels u w.val
          (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩))
    else 0

/-- Expanding the actual weighted projector uses one independent translation per vertex.
Source: SCP10, lines 1765–1920 and 2569–2581. -/
theorem regularProjectorWeightedTwistedRegionMatrix_apply (R : Finset V) (u : Edge Γ → G)
    (F : ({e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G) → ℂ)
    (α : RegionHalfEdgeConfig (Γ := Γ) G R) (θ : {e : Edge Γ //
      ManyBody.IsRegionBoundaryEdge R e} → G) :
    regularProjectorWeightedTwistedRegionMatrix R u F α θ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card *
        ∑ p : ({e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G) × ({v : V // v ∈ R} → G),
          if (fun e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
              p.1 ⟨e.val, ManyBody.isRegionBoundaryEdge_touches R e.property⟩) = θ ∧
            (∀ w (f : IncidentEdge Γ w.val), α w f = p.2 w *
              regularTwistedLabels u w.val
                (fun e => p.1 ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) f)
          then F p.1 else 0 := by
  classical
  unfold regularProjectorWeightedTwistedRegionMatrix
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  by_cases hb : (fun f : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} =>
      η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ
  · simp only [hb, ↓reduceIte, true_and]
    simp only [regularLegProjector_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [Fintype.prod_sum_boole]
    simp only [funext_iff, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [mul_ite, mul_one, mul_zero, mul_comm]
  · simp only [hb, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero]

/-- The actual twisted canonical coefficients have the original local-average
normalization and one translation label per vertex. Source: SCP10,
`obs:iso:accessible-virt`, lines 1765–1820. -/
theorem regularProjectorTwistedRegionMatrix_apply (R : Finset V) (u : Edge Γ → G)
    (α : RegionHalfEdgeConfig (Γ := Γ) G R)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G) :
    regularProjectorTwistedRegionMatrix R u α θ =
      (Fintype.card G : ℂ)⁻¹ ^ R.card *
        ∑ η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
          ∑ q : {w : V // w ∈ R} → G,
            if (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
                  η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ ∧
                (∀ w : {w : V // w ∈ R}, α w = q w •
                  regularTwistedLabels u w.val
                    (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩))
            then 1 else 0 := by
  have h := regularProjectorWeightedTwistedRegionMatrix_apply R u (fun _ => 1) α θ
  rw [Fintype.sum_prod_type] at h
  simpa only [regularProjectorWeightedTwistedRegionMatrix, regularProjectorTwistedRegionMatrix,
    one_mul, funext_iff, Pi.smul_apply, smul_eq_mul] using h

variable {d : ℕ}

omit [Fintype V] [DecidableEq G] in
/-- Encoding the group labels does not alter the prescribed boundary condition. -/
theorem regionIncidentBoundaryLabel_regularGroup_iff
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (R : Finset V) (η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G) :
    regionIncidentBoundaryLabel (groupBondTensor a) R
        (regularRegionIncidentConfigEquiv a R η) =
          (fun f => Fintype.equivFin G (θ f)) ↔
      (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
        η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = θ :=
  (Equiv.piCongrRight (fun _ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
    Fintype.equivFin G)).injective.eq_iff

/-- The original local physical inverse exposes canonical projector coordinates
for every twist assignment, without any condition on crossing bonds.
Source: SCP10, lines 1515–1525 and 1765–1820. -/
theorem regionPhysicalMap_eq_regularProjectorTwistedRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (F : (v : V) → Matrix (IncidentEdge Γ v → G) (Fin d) ℂ)
    (hF : ∀ v α η, (∑ s : Fin d, F v α s * a v η s) =
      regularLegProjector (IncidentEdge Γ v) α η)
    (R : Finset V) (u : Edge Γ → G)
    (α : RegionHalfEdgeConfig (Γ := Γ) G R)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G) :
    regionPhysicalMap R F (openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
      (fun f => Fintype.equivFin G (θ f))) α =
      regularProjectorTwistedRegionMatrix R u α θ := by
  classical
  rw [regionPhysicalMap_openRegionWeight,
    ← Equiv.sum_comp (regularRegionIncidentConfigEquiv (regularTwistedSite a u) R)]
  unfold regularProjectorTwistedRegionMatrix
  apply Finset.sum_congr rfl
  intro η _
  simp only [regionIncidentBoundaryLabel_regularGroup_iff]
  split_ifs
  · apply Finset.prod_congr rfl
    intro w _
    simpa only [groupBondTensor, regularRegionIncidentConfigEquiv,
      Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, regularTwistedSite] using
      hF w.val (α w) (regularTwistedLabels u w.val
        (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩))
  · rfl

/-- In an enumeration of the crossing bonds, the product of the local physical
matrices with the actual ordered twisted open-region matrix is the canonical
twisted projector matrix. -/
theorem regionPhysicalProductMatrix_mul_regularTwistedOpenRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (F : (v : V) → Matrix (IncidentEdge Γ v → G) (Fin d) ℂ)
    (hF : ∀ v α η, (∑ s : Fin d, F v α s * a v η s) =
      regularLegProjector (IncidentEdge Γ v) α η)
    (R : Finset V) (u : Edge Γ → G) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    regionPhysicalProductMatrix R F * regularTwistedOpenRegionMatrix a u R e =
      fun α x => regularProjectorTwistedRegionMatrix R u α (fun f => x (e f)) := by
  ext α x
  change regionPhysicalMap R F (fun σ => regularTwistedOpenRegionMatrix a u R e σ x) α = _
  exact regionPhysicalMap_eq_regularProjectorTwistedRegionMatrix a F hF R u α (fun f => x (e f))

/-- Recovering the original physical coefficients reverses the canonical
coordinate map for every twist. Source: SCP10, lines 1515–1525 and 1765–1820.
Only the original site's G-injectivity is used. -/
theorem regionPhysicalMap_regularProjectorTwistedRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (u : Edge Γ → G)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G) :
    regionPhysicalMap R (fun v => Matrix.of (fun s α => a v α s))
      (fun α => regularProjectorTwistedRegionMatrix R u α θ) =
      openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
        (fun f => Fintype.equivFin G (θ f)) := by
  classical
  choose F hF using fun v => (ha v).exists_regularProjectorCoefficients
  let A (v : V) : Matrix (Fin d) (IncidentEdge Γ v → G) ℂ :=
    Matrix.of (fun s α => a v α s)
  have hFA (v : V) : F v * A v = regularLegProjector (IncidentEdge Γ v) := by
    ext α η
    exact hF v α η
  have hAP (v : V) : A v * regularLegProjector (IncidentEdge Γ v) = A v := by
    ext s η
    exact (ha v).regularSiteMap_projector_coefficients s η
  have hAFA (v : V) : (A v * F v) * A v = A v := by
    rw [Matrix.mul_assoc, hFA, hAP]
  have hforward : regionPhysicalMap R F
      (openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
        (fun f => Fintype.equivFin G (θ f))) =
      fun α => regularProjectorTwistedRegionMatrix R u α θ := by
    funext α
    exact regionPhysicalMap_eq_regularProjectorTwistedRegionMatrix a F hF R u α θ
  rw [← hforward]
  change (regionPhysicalMap R A ∘ₗ regionPhysicalMap R F) _ = _
  rw [regionPhysicalMap_comp]
  funext σ
  rw [regionPhysicalMap_openRegionWeight]
  unfold openRegionWeight
  apply Finset.sum_congr rfl
  intro η _
  split_ifs
  · unfold regionIncidentWeight
    apply Finset.prod_congr rfl
    intro w _
    change ((A w.val * F w.val) * A w.val) (σ w)
      (regularTwistedLabels u w.val (fun f => (Fintype.equivFin G).symm
        (η ⟨f.val, isRegionIncidentEdge_of_regionVertex R w f⟩))) = _
    rw [hAFA]
    rfl
  · rfl

/-- A regular G-injective family has one collection of local physical inverse
matrices that exposes every twisted canonical region. This is an algebraic
extension of SCP10's accessibility argument, without a unitary assertion. -/
theorem exists_regularProjectorTwistedRegionMatrix_of_isGInjective
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) :
    ∃ F : (v : V) → Matrix (IncidentEdge Γ v → G) (Fin d) ℂ,
      ∀ (R : Finset V) (u : Edge Γ → G)
        (α : RegionHalfEdgeConfig (Γ := Γ) G R)
        (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G),
      regionPhysicalMap R F
        (openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
          (fun f => Fintype.equivFin G (θ f))) α =
        regularProjectorTwistedRegionMatrix R u α θ := by
  classical
  choose F hF using fun v => (ha v).exists_regularProjectorCoefficients
  exact ⟨F, fun R u α θ =>
    regionPhysicalMap_eq_regularProjectorTwistedRegionMatrix a F hF R u α θ⟩

/-- All twists share the same normalized local-adjoint physical maps.
Source: SCP10, `obs:iso:accessible-virt`, lines 1765–1820. -/
theorem exists_regularProjectorTwistedRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) :
    ∃ c : V → ℝ, (∀ v, 0 < c v) ∧ ∀ (R : Finset V) (u : Edge Γ → G)
      (α : RegionHalfEdgeConfig (Γ := Γ) G R)
      (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G),
      regionPhysicalMap R (fun v α s => (c v : ℂ)⁻¹ * star (a v α s))
        (openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
          (fun f => Fintype.equivFin G (θ f))) α =
        regularProjectorTwistedRegionMatrix R u α θ := by
  classical
  choose c hc h using fun v => (ha v).exists_regularProjectorCoefficients
  refine ⟨c, hc, fun R u α θ => ?_⟩
  exact regionPhysicalMap_eq_regularProjectorTwistedRegionMatrix a _ h R u α θ

end TNLean.PEPS
