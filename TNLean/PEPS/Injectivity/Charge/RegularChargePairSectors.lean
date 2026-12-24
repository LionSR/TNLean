/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.RegionBonds
public import QICLean.Representation.Character.SemiRegularGroupAlgebra
public import TNLean.PEPS.Injectivity.Charge.RegularPhysicalChargePairCreation
public import TNLean.PEPS.Injectivity.Charge.RegularTwoSitePhysicalChargeMeasurement

/-!
# The two character slices of the actual correlated charge pair

Fixing the middle bond gives a translated original character on the top bond.
Fixing the top bond gives a translated contragredient character on the middle
bond. The correlated weight is retained throughout. Source: SCP10,
arXiv:1001.3807, charge-pair creation, lines 2505–2558.

It also contains the following results.

* `TNLean.PEPS.regularChargePairEndpointAction`,
  `TNLean.PEPS.exists_regularChargePairEndpointMeasurements`: two-spin charge outcomes of a
  correlated regional pair.
-/

@[expose] public section

section RegularChargePairSectors

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Every actual regular charge label has an actual regular contragredient label.
No character table is assumed. Source: SCP10, conjugate charge, lines 2514–2518. -/
theorem regularChargeLabels_inv_mem (χ : G → ℂ)
    (hχ : χ ∈ regularChargeLabels (G := G)) :
    (fun g => χ g⁻¹) ∈ regularChargeLabels (G := G) := by
  obtain ⟨S, hS, rfl, _⟩ := exists_unitary_irreducible_regularChargeLabel χ hχ
  let := hS
  let := Representation.isIrreducible_dual S.toRepresentation
  have hc : S.toRepresentation.dual.character =
      fun g => S.toRepresentation.character g⁻¹ :=
    funext (Representation.char_dual S.toRepresentation)
  rw [← hc]
  exact character_mem_regularChargeLabels S.toRepresentation.dual

omit [Fintype G] [DecidableEq G] in
/-- The top-bond slice is a translated character of the original charge.
Source: SCP10, correlated pair equation, lines 2505–2513. -/
theorem regularChargePairCoefficient_top (χ : G → ℂ) (p middle top : G) :
    regularChargePairCoefficient χ p (top,middle) = χ ((p * middle⁻¹) * top) := rfl

omit [Fintype G] [DecidableEq G] in
/-- Cyclicity identifies the middle-bond slice with a translated dual character.
Source: SCP10, the conjugate charge of the created pair, lines 2514–2518. -/
theorem regularChargePairCoefficient_middle
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (σ : Representation ℂ G E) (p top middle : G) :
    regularChargePairCoefficient σ.character p (top,middle) =
      σ.dual.character ((top * p)⁻¹ * middle) := by
  rw [Representation.char_dual]
  simp only [regularChargePairCoefficient, mul_inv_rev, inv_inv, mul_assoc]
  simpa only [mul_assoc] using Representation.char_mul_comm σ (middle⁻¹ * top) p

/-- The actual contragredient label of a charge of the regular representation.
Source: SCP10, conjugate charge, lines 2514–2518. -/
def regularDualChargeLabel (χ : regularChargeLabels (G := G)) :
    regularChargeLabels (G := G) :=
  ⟨fun g => χ.val g⁻¹, regularChargeLabels_inv_mem χ.val χ.property⟩

private theorem middle_label_slice (χ : regularChargeLabels (G := G))
    (p top middle : G) :
    χ.val (p * middle⁻¹ * top) =
      (regularDualChargeLabel χ).val ((top * p)⁻¹ * middle) := by
  obtain ⟨S, _, hχ, _⟩ := exists_unitary_irreducible_regularChargeLabel χ.val χ.property
  change χ.val (p * middle⁻¹ * top) = χ.val (((top * p)⁻¹ * middle)⁻¹)
  rw [hχ]
  simpa only [regularChargePairCoefficient, Representation.char_dual] using
    regularChargePairCoefficient_middle S.toRepresentation p top middle

open scoped Classical in
/-- The same complete original-spin two-site detector distinguishes both actual
character slices of the correlated pair. The top slice has charge χ; the middle
slice has its actual contragredient label. The measurement precedes all charge
and internal parameters and every remaining boundary configuration.
Source: SCP10, charge-pair creation, lines 2505–2558. This is a shared-bond
slice assertion before its embedding into the six-spin regional contraction. -/
theorem exists_regularPhysicalChargePairSliceMeasurement
    {ι κ A B : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] (i : ι) (j : κ)
    (a : (ι → G) → A → ℂ) (b : (κ → G) → B → ℂ)
    (ha : IsGIsometric (regularLegRepresentation ι) (regularSiteMap a))
    (hb : IsGIsometric (regularLegRepresentation κ) (regularSiteMap b)) :
    ∃ Q : Option (regularChargeLabels (G := G)) → Matrix (A × B) (A × B) ℂ,
      (∀ r, (Q r).IsHermitian ∧ (Q r).PosSemidef) ∧
      (∀ r s, Q r * Q s = if r = s then Q r else 0) ∧ (∑ r, Q r = 1) ∧
      (∀ (χ : regularChargeLabels (G := G)) r p middle θ,
        Q r *ᵥ regularTwoSitePhysicalChargeColumn i j a b
            (fun k => χ.val (p * middle⁻¹ * k)) 1 θ =
          if r = some χ then regularTwoSitePhysicalChargeColumn i j a b
            (fun k => χ.val (p * middle⁻¹ * k)) 1 θ else 0) ∧
      (∀ (χ : regularChargeLabels (G := G)) r p top θ,
        Q r *ᵥ regularTwoSitePhysicalChargeColumn i j a b
            (fun k => χ.val (p * k⁻¹ * top)) 1 θ =
          if r = some (regularDualChargeLabel χ) then regularTwoSitePhysicalChargeColumn i j a b
            (fun k => χ.val (p * k⁻¹ * top)) 1 θ else 0) := by
  obtain ⟨Q, hQh, hQQ, hsum, hact⟩ :=
    exists_regularTwoSitePhysicalAllChargeMeasurement i j a b ha hb
  refine ⟨Q, hQh, hQQ, hsum, ?_, ?_⟩
  · intro χ r p middle θ
    have hc : regularTwoSitePhysicalChargeColumn i j a b
        (fun k => χ.val (p * middle⁻¹ * k)) 1 θ =
        regularTwoSitePhysicalChargeColumn i j a b χ.val (p * middle⁻¹) θ := by
      funext s
      unfold regularTwoSitePhysicalChargeColumn
      simp only [one_mul]
    rw [hc]
    exact hact χ r (p * middle⁻¹) θ
  · intro χ r p top θ
    have hc : regularTwoSitePhysicalChargeColumn i j a b
        (fun k => χ.val (p * k⁻¹ * top)) 1 θ =
        regularTwoSitePhysicalChargeColumn i j a b (regularDualChargeLabel χ).val
          (top * p)⁻¹ θ := by
      funext s
      simp only [regularTwoSitePhysicalChargeColumn, one_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [middle_label_slice]
    rw [hc]
    exact hact (regularDualChargeLabel χ) r (top * p)⁻¹ θ
end TNLean.PEPS

end

end RegularChargePairSectors

section RegularChargePairRegionalReadout

/-!
## Two-spin charge outcomes of a correlated regional pair

The two-bond weight remains inside the actual contraction. Splitting one shared
bond and its two physical endpoint factors expresses every column as a sum of
literal two-site character columns. The complete detector therefore selects the
original charge on the first bond and its contragredient on the second, while
leaving every other physical spin fixed.

Source: SCP10, arXiv:1001.3807, charge-pair creation, lines 2505–2558.
**Scope restriction (auxiliary finite-region readout):** The bonds are distinct
internal bonds of a finite simple graph with regular local G-isometric sites.
No native lattice geometry or parent-Hamiltonian membership is asserted here.
See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace TNLean.PEPS
variable {W : Type*} [Fintype W] [DecidableEq W]
private abbrev PairRest (w₀ w₁ : W) (hne : w₀ ≠ w₁) :=
  {w : {w : W // w ≠ w₀} // w ≠ ⟨w₁,hne.symm⟩}
private theorem prod_split_two (w₀ w₁ : W) (hne : w₀ ≠ w₁) (f : W → ℂ) :
    ∏ w, f w = f w₀ * f w₁ * ∏ w : PairRest w₀ w₁ hne, f w.val.val := by
  classical
  have h₀ := Fintype.prod_subtype_mul_prod_subtype (fun w : W => w = w₀) f
  have h₁ := Fintype.prod_subtype_mul_prod_subtype
    (fun w : {w : W // w ≠ w₀} => w = ⟨w₁,hne.symm⟩) (fun w => f w.val)
  simp only [Fintype.prod_unique] at h₀ h₁
  have hd₀ := (default : {w : W // w = w₀}).property
  have hd₁ := congrArg Subtype.val
    (default : {w : {w : W // w ≠ w₀} // w = ⟨w₁,hne.symm⟩}).property
  rw [hd₀] at h₀
  rw [hd₁] at h₁
  rw [← h₀, ← h₁, ← mul_assoc]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
private def bondIndex (R : Finset V) (e : RegionInternalEdge Γ R) : RegionIncidentEdge Γ R :=
  ⟨e.val,Or.inl e.property.1⟩
private def splitLabels (R : Finset V) (e : RegionInternalEdge Γ R)
    (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G) (k : G) :
    RegionIncidentEdge Γ R → G := (Equiv.funSplitAt (bondIndex R e) G).symm (k,ξ)
omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] [DecidableEq G] in
private theorem splitLabels_same (R : Finset V) (e : RegionInternalEdge Γ R)
    (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G) (k l : G)
    (f : RegionIncidentEdge Γ R) (hf : f ≠ bondIndex R e) :
    splitLabels R e ξ k f = splitLabels R e ξ l f := by
  simp [splitLabels, Equiv.funSplitAt, Equiv.piSplitAt, hf]
omit [Fintype V] [DecidableRel Γ.Adj] [Group G] [Fintype G] [DecidableEq G] in
private theorem splitLabels_bond (R : Finset V) (e : RegionInternalEdge Γ R)
    (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G) (k : G) :
    splitLabels R e ξ k (bondIndex R e) = k := by
  exact congrArg Prod.fst ((Equiv.funSplitAt (bondIndex R e) G).apply_symm_apply (k,ξ))

/-- The first endpoint of an internal bond. -/
def tailVertex (R : Finset V) (e : RegionInternalEdge Γ R) : {v // v ∈ R} :=
  ⟨e.val.val.1,e.property.1⟩

/-- The second endpoint of an internal bond. -/
def headVertex (R : Finset V) (e : RegionInternalEdge Γ R) : {v // v ∈ R} :=
  ⟨e.val.val.2,e.property.2⟩
private def tailLeg {R : Finset V} (e : RegionInternalEdge Γ R) : IncidentEdge Γ e.val.val.1 :=
    ⟨e.val,Or.inl rfl⟩
private def headLeg {R : Finset V} (e : RegionInternalEdge Γ R) : IncidentEdge Γ e.val.val.2 :=
    ⟨e.val,Or.inr rfl⟩
omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem endpoints_ne (R : Finset V) (e : RegionInternalEdge Γ R) :
    tailVertex R e ≠ headVertex R e :=
  fun h => (ne_of_lt e.val.property.1) (congrArg Subtype.val h)

/-- The physical configuration `s` with the labels at the two ends of the bond `e` replaced by `t`.
-/
def replacePair (R : Finset V) (e : RegionInternalEdge Γ R)
    (s : {v // v ∈ R} → Fin d) (t : Fin d × Fin d) : {v // v ∈ R} → Fin d :=
  fun w => if w = tailVertex R e then t.1 else if w = headVertex R e then t.2 else s w
private def labelsAt (R : Finset V) (η : RegionIncidentEdge Γ R → G)
    (w : {v // v ∈ R}) : IncidentEdge Γ w.val → G :=
  fun f => η ⟨f.val,isRegionIncidentEdge_of_regionVertex R w f⟩
private def pairBoundary (R : Finset V) (e : RegionInternalEdge Γ R)
    (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G) :
    ({f : IncidentEdge Γ e.val.val.1 // f ≠ tailLeg e} → G) ×
    ({f : IncidentEdge Γ e.val.val.2 // f ≠ headLeg e} → G) :=
  (fun f => labelsAt R (splitLabels R e ξ 1) (tailVertex R e) f.val,
   fun f => labelsAt R (splitLabels R e ξ 1) (headVertex R e) f.val)
omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem endpointLabels (R : Finset V) (e : RegionInternalEdge Γ R)
    (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G) (k : G) :
    labelsAt R (splitLabels R e ξ k) (tailVertex R e) =
      (Equiv.funSplitAt (tailLeg e) G).symm (k,(pairBoundary R e ξ).1) ∧
    labelsAt R (splitLabels R e ξ k) (headVertex R e) =
      (Equiv.funSplitAt (headLeg e) G).symm (k,(pairBoundary R e ξ).2) := by
  constructor
  · apply (Equiv.funSplitAt (tailLeg e) G).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact splitLabels_bond R e ξ k
    · funext f
      exact splitLabels_same R e ξ k 1 _
        (fun h => f.property (Subtype.ext (congrArg (fun b : RegionIncidentEdge Γ R => b.val) h)))
  · apply (Equiv.funSplitAt (headLeg e) G).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact splitLabels_bond R e ξ k
    · funext f
      exact splitLabels_same R e ξ k 1 _
        (fun h => f.property (Subtype.ext (congrArg (fun b : RegionIncidentEdge Γ R => b.val) h)))

private def weightedColumn
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (e f : RegionInternalEdge Γ R) (weight : G → G → ℂ)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
    (s : {v // v ∈ R} → Fin d) : ℂ :=
  ∑ η : RegionIncidentEdge Γ R → G,
    if (fun b : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
        η ⟨b.val,ManyBody.isRegionBoundaryEdge_touches R b.property⟩) = θ then
      weight (η (bondIndex R e)) (η (bondIndex R f)) *
        ∏ w : {v // v ∈ R}, a w.val (labelsAt R η w) (s w)
    else 0
private def restCoefficient
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (e : RegionInternalEdge Γ R) (ξ : {f : RegionIncidentEdge Γ R // f ≠ bondIndex R e} → G)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
    (s : {v // v ∈ R} → Fin d) : ℂ :=
  if (fun b : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
      splitLabels R e ξ 1 ⟨b.val,ManyBody.isRegionBoundaryEdge_touches R b.property⟩) = θ then
    ∏ w : PairRest (tailVertex R e) (headVertex R e) (endpoints_ne R e),
      a w.val.val.val (labelsAt R (splitLabels R e ξ 1) w.val.val) (s w.val.val)
  else 0
private theorem shared_expansion
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (e f : RegionInternalEdge Γ R) (hne : e ≠ f) (weight : G → G → ℂ)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
    (s : {v // v ∈ R} → Fin d) (t : Fin d × Fin d) :
    weightedColumn a R e f weight θ (replacePair R e s t) =
      ∑ ξ : {b : RegionIncidentEdge Γ R // b ≠ bondIndex R e} → G,
        restCoefficient a R e ξ θ s *
          regularTwoSitePhysicalChargeColumn (tailLeg e) (headLeg e)
            (a e.val.val.1) (a e.val.val.2)
            (fun k => weight k (splitLabels R e ξ 1 (bondIndex R f))) 1
            (pairBoundary R e ξ) t := by
  classical
  unfold weightedColumn
  rw [← (Equiv.funSplitAt (bondIndex R e) G).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [regularTwoSitePhysicalChargeColumn, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hb : (fun b : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
      splitLabels R e ξ k ⟨b.val,ManyBody.isRegionBoundaryEdge_touches R b.property⟩) =
      (fun b : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
      splitLabels R e ξ 1 ⟨b.val,ManyBody.isRegionBoundaryEdge_touches R b.property⟩) := by
    funext b
    apply splitLabels_same
    intro h
    have he : b.val = e.val := congrArg Subtype.val h
    have hbad := b.property
    rw [he] at hbad
    rcases hbad with hbad | hbad
    · exact hbad.2 e.property.2
    · exact hbad.1 e.property.1
  have hf : bondIndex R f ≠ bondIndex R e :=
    fun h => hne (Subtype.ext (congrArg Subtype.val h).symm)
  have hl := endpointLabels R e ξ k
  have hr (w : PairRest (tailVertex R e) (headVertex R e) (endpoints_ne R e)) :
      labelsAt R (splitLabels R e ξ k) w.val.val =
        labelsAt R (splitLabels R e ξ 1) w.val.val := by
    funext b
    apply splitLabels_same
    intro h
    have he : b.val = e.val := congrArg Subtype.val h
    have hinc := b.property
    rw [he] at hinc
    rcases hinc with hinc | hinc
    · exact w.val.property (Subtype.ext hinc.symm)
    · exact w.property (Subtype.ext (Subtype.ext hinc.symm))
  change (if (fun b => splitLabels R e ξ k ⟨b.val,_⟩) = θ then _ else 0) = _
  rw [hb]
  unfold restCoefficient
  split_ifs
  · change weight (splitLabels R e ξ k (bondIndex R e))
        (splitLabels R e ξ k (bondIndex R f)) *
        (∏ w, a w.val (labelsAt R (splitLabels R e ξ k) w) (replacePair R e s t w)) = _
    rw [splitLabels_bond, splitLabels_same R e ξ k 1 _ hf,
      prod_split_two (tailVertex R e) (headVertex R e) (endpoints_ne R e)]
    simp only [replacePair, ite_true, endpoints_ne R e, ite_false, hl.1, hl.2]
    have hrest : (∏ w : PairRest (tailVertex R e) (headVertex R e) (endpoints_ne R e),
        a w.val.val.val (labelsAt R (splitLabels R e ξ k) w.val.val)
          (if w.val.val = tailVertex R e then t.1
           else if w.val.val = headVertex R e then t.2 else s w.val.val)) =
        ∏ w : PairRest (tailVertex R e) (headVertex R e) (endpoints_ne R e),
          a w.val.val.val (labelsAt R (splitLabels R e ξ 1) w.val.val) (s w.val.val) := by
      apply Finset.prod_congr rfl
      intro w _
      rw [ite_eq_right w.val.property, ite_eq_right (fun h => w.property (Subtype.ext h)), hr]
    rw [hrest]
    simp only [(endpoints_ne R e).symm, ite_false]
    dsimp only [tailVertex, headVertex]
    ring
  · simp

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem replacePair_current (R : Finset V) (e : RegionInternalEdge Γ R)
    (s : {v // v ∈ R} → Fin d) :
    replacePair R e s (s (tailVertex R e),s (headVertex R e)) = s := by
  funext w
  simp only [replacePair]
  split_ifs <;> subst_vars <;> rfl
private theorem action_of_shared_slices
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (e f : RegionInternalEdge Γ R) (hne : e ≠ f) (weight : G → G → ℂ)
    (θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G)
    (Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (selected : Prop) [Decidable selected]
    (hact : ∀ ξ : {b : RegionIncidentEdge Γ R // b ≠ bondIndex R e} → G,
      Q *ᵥ regularTwoSitePhysicalChargeColumn (tailLeg e) (headLeg e)
        (a e.val.val.1) (a e.val.val.2)
        (fun k => weight k (splitLabels R e ξ 1 (bondIndex R f))) 1 (pairBoundary R e ξ) =
      if selected then regularTwoSitePhysicalChargeColumn (tailLeg e) (headLeg e)
        (a e.val.val.1) (a e.val.val.2)
        (fun k => weight k (splitLabels R e ξ 1 (bondIndex R f))) 1 (pairBoundary R e ξ)
      else 0)
    (s : {v // v ∈ R} → Fin d) :
    (∑ t : Fin d × Fin d, Q (s (tailVertex R e),s (headVertex R e)) t *
      weightedColumn a R e f weight θ (replacePair R e s t)) =
      if selected then weightedColumn a R e f weight θ s else 0 := by
  classical
  simp_rw [shared_expansion a R e f hne]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcurrent := shared_expansion a R e f hne weight θ s
    (s (tailVertex R e),s (headVertex R e))
  rw [replacePair_current] at hcurrent
  rw [hcurrent]
  have hs (ξ : {b : RegionIncidentEdge Γ R // b ≠ bondIndex R e} → G) :
      (∑ t, Q (s (tailVertex R e),s (headVertex R e)) t *
        (restCoefficient a R e ξ θ s * regularTwoSitePhysicalChargeColumn
          (tailLeg e) (headLeg e) (a e.val.val.1) (a e.val.val.2)
          (fun k => weight k (splitLabels R e ξ 1 (bondIndex R f))) 1
          (pairBoundary R e ξ) t)) =
      restCoefficient a R e ξ θ s * (Q *ᵥ regularTwoSitePhysicalChargeColumn
        (tailLeg e) (headLeg e) (a e.val.val.1) (a e.val.val.2)
        (fun k => weight k (splitLabels R e ξ 1 (bondIndex R f))) 1
        (pairBoundary R e ξ)) (s (tailVertex R e),s (headVertex R e)) := by
    change (Q *ᵥ (restCoefficient a R e ξ θ s • _)) _ = _
    rw [Matrix.mulVec_smul]
    rfl
  simp_rw [hs, hact]
  by_cases h : selected <;> simp [h]

/-- Apply a two-spin operator at the ordered endpoints of one actual internal
bond, leaving every other physical spin fixed. Source: SCP10, the two local
charge readouts after charge-pair preparation, lines 2514–2558. -/
def regularChargePairEndpointAction (R : Finset V)
    (e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R})
    (Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (ψ : ({v // v ∈ R} → Fin d) → ℂ) (s : {v // v ∈ R} → Fin d) : ℂ :=
  ∑ t : Fin d × Fin d, Q (s ⟨e.val.val.1,e.property.1⟩,s ⟨e.val.val.2,e.property.2⟩) t *
    ψ (replacePair R e s t)

open scoped Classical in
/-- The actual correlated two-bond contraction lies in the original charge
sector on its first bond and the contragredient sector on its second bond.
Each complete measurement acts only on the two endpoint spins of its bond.
Both measurements precede all charge, internal and boundary labels.
Source: SCP10, charge-pair preparation and its two charge outcomes,
lines 2505–2558; auxiliary finite-region form. -/
theorem exists_regularChargePairEndpointMeasurements
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (e₀ e₁ : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R}) (hne : e₀ ≠ e₁) :
    ∃ Q : Bool → Option (regularChargeLabels (G := G)) →
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      (∀ n r, (Q n r).IsHermitian ∧ (Q n r).PosSemidef) ∧
      (∀ n r s, Q n r * Q n s = if r = s then Q n r else 0) ∧
      (∀ n, ∑ r, Q n r = 1) ∧
      ∀ n (χ : regularChargeLabels (G := G)) r p θ,
        regularChargePairEndpointAction R (if n then e₁ else e₀) (Q n r)
            (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ.val p s θ) =
          if r = some (if n then regularDualChargeLabel χ else χ) then
            (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ.val p s θ) else 0 := by
  obtain ⟨Q₀,hH₀,hO₀,hI₀,hT₀,_⟩ :=
    exists_regularPhysicalChargePairSliceMeasurement (tailLeg e₀) (headLeg e₀)
      (a e₀.val.val.1) (a e₀.val.val.2) (ha _) (ha _)
  obtain ⟨Q₁,hH₁,hO₁,hI₁,_,hT₁⟩ :=
    exists_regularPhysicalChargePairSliceMeasurement (tailLeg e₁) (headLeg e₁)
      (a e₁.val.val.1) (a e₁.val.val.2) (ha _) (ha _)
  let Q := fun n : Bool => if n then Q₁ else Q₀
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro n
    cases n <;> simp only [Q,Bool.false_eq_true,ite_false,ite_true] <;> assumption
  · intro n
    cases n <;> simp only [Q,Bool.false_eq_true,ite_false,ite_true] <;> assumption
  · intro n
    cases n with
    | false =>
      change (∑ r, Q₀ r) = 1
      refine hI₀.trans ?_
      ext x y
      simp only [Matrix.one_apply]
      split_ifs <;> rfl
    | true =>
      change (∑ r, Q₁ r) = 1
      refine hI₁.trans ?_
      ext x y
      simp only [Matrix.one_apply]
      split_ifs <;> rfl
  · intro n χ r p θ
    funext s
    cases n with
    | false =>
      change (∑ t, Q₀ r (s (tailVertex R e₀),s (headVertex R e₀)) t *
        weightedColumn a R e₀ e₁ (fun k m => χ.val (p * m⁻¹ * k)) θ
          (replacePair R e₀ s t)) = _
      have h := action_of_shared_slices a R e₀ e₁ hne
        (fun k m => χ.val (p * m⁻¹ * k)) θ (Q₀ r) (r = some χ)
        (fun ξ => hT₀ χ r p (splitLabels R e₀ ξ 1 (bondIndex R e₁))
          (pairBoundary R e₀ ξ)) s
      simp only [Bool.false_eq_true,ite_false,ite_apply,Pi.zero_apply]
      convert h using 1
      rfl
    | true =>
      change (∑ t, Q₁ r (s (tailVertex R e₁),s (headVertex R e₁)) t *
        weightedColumn a R e₁ e₀ (fun k m => χ.val (p * k⁻¹ * m)) θ
          (replacePair R e₁ s t)) = _
      have h := action_of_shared_slices a R e₁ e₀ hne.symm
        (fun k m => χ.val (p * k⁻¹ * m)) θ (Q₁ r)
        (r = some (regularDualChargeLabel χ))
        (fun ξ => hT₁ χ r p (splitLabels R e₁ ξ 1 (bondIndex R e₀))
          (pairBoundary R e₁ ξ)) s
      simp only [ite_true,ite_apply,Pi.zero_apply]
      convert h using 1
      rfl
end TNLean.PEPS

end

end RegularChargePairRegionalReadout
