/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveNearestNeighborParent
public import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondCoordinates
public import TNLean.PEPS.ParentHamiltonian.Injective.VertexInverseRegionSlice

/-!
# Internal Bell constraints from actual regional virtual contractions

Every internal edge of a region carries one common bond label in its
actual virtual contraction. Its coefficients vanish when the two endpoint
labels differ and are unchanged when both labels are permuted together.
These identities imply the Bell-vector condition on each fixed-complement
bond slice of a global vector satisfying the actual regional virtual
support conditions. No positivity of bond dimensions is assumed.

Source: CPGSV21, arXiv:2011.12127, Section IV.C.1, the independent
virtual-bond constraints and site inverses, lines 2017–2044.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
-/

@[expose] public section

open ManyBody (assembleDependentRegionConfig)

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- Permute the labels of one bond and leave every other bond unchanged.
Source: the independent virtual Bell pair in CPGSV21, lines 2017–2028. -/
noncomputable def edgeLabelPerm (A : Tensor Γ d) (e : Edge Γ)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (f : Edge Γ) :
    Equiv.Perm (Fin (A.bondDim f)) := by
  classical
  exact if h : f = e then h ▸ σ else Equiv.refl _

/-- Simultaneously permute both half-edge labels of one bond in a region.
Source: the common label of each virtual pair in CPGSV21, lines 2017–2028. -/
noncomputable def regionVertexEdgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (σ : Equiv.Perm (Fin (A.bondDim e))) :
    Equiv.Perm (RegionVertexVirtualConfig A R) :=
  Equiv.piCongrRight (fun _ => Equiv.piCongrRight (fun f => edgeLabelPerm A e σ f.val))

private noncomputable def regionIncidentEdgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (σ : Equiv.Perm (Fin (A.bondDim e))) :
    Equiv.Perm (RegionIncidentConfig A R) :=
  Equiv.piCongrRight (fun f => edgeLabelPerm A e σ f.val)

omit [Fintype V] in
private theorem edgeLabelPerm_apply_self (A : Tensor Γ d) (e : Edge Γ)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (a : Fin (A.bondDim e)) :
    edgeLabelPerm A e σ e a = σ a := by
  simp only [edgeLabelPerm, dite_true]

omit [Fintype V] in
private theorem edgeLabelPerm_apply_of_ne (A : Tensor Γ d) (e f : Edge Γ)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (h : f ≠ e) (a : Fin (A.bondDim f)) :
    edgeLabelPerm A e σ f a = a := by
  simp only [edgeLabelPerm, dite_false, h, Equiv.refl_apply]

omit [Fintype V] in
private theorem regionIncidentVertexConfig_edgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (σ : Equiv.Perm (Fin (A.bondDim e))) (η : RegionIncidentConfig A R) :
    regionIncidentVertexConfig A R (regionIncidentEdgeLabelPerm A R e σ η) =
      regionVertexEdgeLabelPerm A R e σ (regionIncidentVertexConfig A R η) := rfl

omit [Fintype V] in
private theorem regionIncidentBoundaryLabel_edgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (η : RegionIncidentConfig A R) :
    regionIncidentBoundaryLabel A R (regionIncidentEdgeLabelPerm A R e σ η) =
      regionIncidentBoundaryLabel A R η := by
  funext f
  change edgeLabelPerm A e σ f.val _ = _
  apply edgeLabelPerm_apply_of_ne
  intro h
  have hf := f.property
  rw [h] at hf
  simp [ManyBody.IsRegionBoundaryEdge, hfirst, hsecond] at hf

/-- The actual virtual coefficient is unchanged by permuting both labels
of an internal edge together. Source: the independent Bell-bond summation
of CPGSV21, Section IV.C.1, lines 2017–2028. -/
theorem regionVirtualBondWeight_edgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (μ : RegionBoundaryConfig A R)
    (α : RegionVertexVirtualConfig A R) :
    regionVirtualBondWeight A R μ (regionVertexEdgeLabelPerm A R e σ α) =
      regionVirtualBondWeight A R μ α := by
  classical
  unfold regionVirtualBondWeight
  simp only [Finset.sum_apply, ite_apply, Pi.single_apply, Pi.zero_apply]
  conv_lhs => rw [← Equiv.sum_comp (regionIncidentEdgeLabelPerm A R e σ)]
  apply Finset.sum_congr rfl
  intro η _
  rw [regionIncidentBoundaryLabel_edgeLabelPerm A R e hfirst hsecond σ,
    regionIncidentVertexConfig_edgeLabelPerm]
  simp only [(regionVertexEdgeLabelPerm A R e σ).injective.eq_iff]

/-- The actual virtual coefficient vanishes if an internal edge has
unequal endpoint labels. Source: the virtual Bell-bond constraint of
CPGSV21, Section IV.C.1, lines 2017–2028. -/
theorem regionVirtualBondWeight_eq_zero_of_internal_off_diagonal
    (A : Tensor Γ d) (R : Finset V) (e : Edge Γ)
    (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R) (μ : RegionBoundaryConfig A R)
    (α : RegionVertexVirtualConfig A R)
    (hne : α ⟨e.val.1, hfirst⟩ ⟨e, Or.inl rfl⟩ ≠
      α ⟨e.val.2, hsecond⟩ ⟨e, Or.inr rfl⟩) :
    regionVirtualBondWeight A R μ α = 0 := by
  classical
  have hn (η : RegionIncidentConfig A R) : regionIncidentVertexConfig A R η ≠ α := by
    intro h
    apply hne
    have h₁ := congrFun (congrFun h ⟨e.val.1, hfirst⟩) ⟨e, Or.inl rfl⟩
    have h₂ := congrFun (congrFun h ⟨e.val.2, hsecond⟩) ⟨e, Or.inr rfl⟩
    exact h₁.symm.trans h₂
  simp [regionVirtualBondWeight, ite_apply, hn]

/-- Every vector in the genuine regional virtual bond range has the
simultaneous internal-label permutation symmetry.
Source: linear consequence of the virtual Bell-bond contraction in
CPGSV21, Section IV.C.1, lines 2017–2028. -/
theorem regionVirtualBondMap_range_edgeLabelPerm (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    (σ : Equiv.Perm (Fin (A.bondDim e))) {q : RegionVertexVirtualConfig A R → ℂ}
    (hq : q ∈ (regionVirtualBondMap A R).range) (α : RegionVertexVirtualConfig A R) :
    q (regionVertexEdgeLabelPerm A R e σ α) = q α := by
  obtain ⟨x, rfl⟩ := hq
  simp only [regionVirtualBondMap, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, regionVirtualBondWeight_edgeLabelPerm A R e hfirst hsecond σ]

/-- Every vector in the genuine regional virtual bond range vanishes
at an inconsistent internal endpoint pair.
Source: linear consequence of the Bell-bond contraction in CPGSV21,
Section IV.C.1, lines 2017–2028. -/
theorem regionVirtualBondMap_range_eq_zero_of_internal_off_diagonal
    (A : Tensor Γ d) (R : Finset V) (e : Edge Γ)
    (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {q : RegionVertexVirtualConfig A R → ℂ} (hq : q ∈ (regionVirtualBondMap A R).range)
    (α : RegionVertexVirtualConfig A R)
    (hne : α ⟨e.val.1, hfirst⟩ ⟨e, Or.inl rfl⟩ ≠
      α ⟨e.val.2, hsecond⟩ ⟨e, Or.inr rfl⟩) : q α = 0 := by
  obtain ⟨x, rfl⟩ := hq
  simp only [regionVirtualBondMap, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply,
    regionVirtualBondWeight_eq_zero_of_internal_off_diagonal A R e hfirst hsecond _ α hne,
    smul_zero, Finset.sum_const_zero]

private theorem assembleDependentRegionConfig_restrict (A : Tensor Γ d) (R : Finset V)
    (ξ : RegionVertexVirtualConfig A Finset.univ) :
    assembleDependentRegionConfig R
      (fun w => ξ ⟨w.val, Finset.mem_univ w.val⟩)
      (fun w => ξ ⟨w.val, Finset.mem_univ w.val⟩) = ξ := by
  funext w
  simp only [assembleDependentRegionConfig]
  split_ifs <;> rfl

private theorem regionVertexEdgeLabelPerm_assemble (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (α : RegionVertexVirtualConfig A R)
    (τ : RegionVertexVirtualConfig A (Finset.univ \ R)) :
    regionVertexEdgeLabelPerm A Finset.univ e σ (assembleDependentRegionConfig R α τ) =
      assembleDependentRegionConfig R (regionVertexEdgeLabelPerm A R e σ α) τ := by
  classical
  funext w f
  by_cases hw : w.val ∈ R
  · simp only [regionVertexEdgeLabelPerm, Equiv.piCongrRight_apply, Pi.map_apply,
      assembleDependentRegionConfig, hw, dite_true]
  · have hfe : f.val ≠ e := by
      intro h
      rcases f.property with hf | hf
      · rw [h] at hf
        exact hw (hf ▸ hfirst)
      · rw [h] at hf
        exact hw (hf ▸ hsecond)
    simp only [regionVertexEdgeLabelPerm, Equiv.piCongrRight_apply, Pi.map_apply,
      assembleDependentRegionConfig, hw, dite_false,
      edgeLabelPerm_apply_of_ne A e f.val σ hfe]

/-- Regional virtual support implies simultaneous internal-bond label
permutation symmetry of the global independent-vertex coefficient vector.
Source: the actual virtual Bell-bond constraints of CPGSV21,
Section IV.C.1, lines 2017–2044. -/
theorem vertexVirtual_edgeLabelPerm_of_regionSlices (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ R),
      dependentRegionSlice R τ ξ ∈ (regionVirtualBondMap A R).range)
    (σ : Equiv.Perm (Fin (A.bondDim e))) (α : RegionVertexVirtualConfig A Finset.univ) :
    ξ (regionVertexEdgeLabelPerm A Finset.univ e σ α) = ξ α := by
  let β : RegionVertexVirtualConfig A R := fun w => α ⟨w.val, Finset.mem_univ w.val⟩
  let τ : RegionVertexVirtualConfig A (Finset.univ \ R) :=
    fun w => α ⟨w.val, Finset.mem_univ w.val⟩
  have ha : assembleDependentRegionConfig R β τ = α :=
    assembleDependentRegionConfig_restrict A R α
  have h := regionVirtualBondMap_range_edgeLabelPerm A R e hfirst hsecond σ (hξ τ) β
  change ξ (assembleDependentRegionConfig R (regionVertexEdgeLabelPerm A R e σ β) τ) =
    ξ (assembleDependentRegionConfig R β τ) at h
  rw [← regionVertexEdgeLabelPerm_assemble A R e hfirst hsecond σ, ha] at h
  exact h

/-- Global virtual coefficients vanish on inconsistent internal endpoints
whenever all complementary regional slices lie in the actual virtual bond range.
Source: the actual Bell-bond constraint in CPGSV21,
Section IV.C.1, lines 2017–2044. -/
theorem vertexVirtual_eq_zero_of_regionSlices_off_diagonal (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ R),
      dependentRegionSlice R τ ξ ∈ (regionVirtualBondMap A R).range)
    (α : RegionVertexVirtualConfig A Finset.univ)
    (hne : α ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Or.inl rfl⟩ ≠
      α ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Or.inr rfl⟩) : ξ α = 0 := by
  let β : RegionVertexVirtualConfig A R := fun w => α ⟨w.val, Finset.mem_univ w.val⟩
  let τ : RegionVertexVirtualConfig A (Finset.univ \ R) :=
    fun w => α ⟨w.val, Finset.mem_univ w.val⟩
  have h := regionVirtualBondMap_range_eq_zero_of_internal_off_diagonal A R e
    hfirst hsecond (hξ τ) β hne
  change ξ (assembleDependentRegionConfig R β τ) = 0 at h
  rwa [assembleDependentRegionConfig_restrict] at h

/-- A simultaneous vertex-label permutation changes exactly one endpoint
pair under the original graph coordinate equivalence.
Source: the independent virtual pair of CPGSV21, lines 2017–2028. -/
theorem fullRegionVertexConfigEquivEdgePair_edgeLabelPerm (A : Tensor Γ d)
    (e : Edge Γ) (σ : Equiv.Perm (Fin (A.bondDim e)))
    (α : RegionVertexVirtualConfig A Finset.univ) :
    fullRegionVertexConfigEquivEdgePair A (regionVertexEdgeLabelPerm A Finset.univ e σ α) =
      Function.update (fullRegionVertexConfigEquivEdgePair A α) e
        (σ ((fullRegionVertexConfigEquivEdgePair A α e).1),
          σ ((fullRegionVertexConfigEquivEdgePair A α e).2)) := by
  classical
  funext f
  by_cases hf : f = e
  · subst f
    rw [Function.update_self]
    change (edgeLabelPerm A e σ e _, edgeLabelPerm A e σ e _) = _
    simp only [edgeLabelPerm_apply_self]
    rfl
  · rw [Function.update_of_ne hf]
    change (edgeLabelPerm A e σ f _, edgeLabelPerm A e σ f _) = _
    simp only [edgeLabelPerm_apply_of_ne A e f σ hf]
    rfl

/-- In global endpoint-pair coordinates, every inconsistent internal
bond coefficient vanishes under the actual regional virtual conditions.
Source: the Bell-bond constraints of CPGSV21, lines 2017–2044. -/
theorem edgePair_eq_zero_of_regionSlices_off_diagonal (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ R),
      dependentRegionSlice R τ ξ ∈ (regionVirtualBondMap A R).range)
    (ζ : EdgePairVirtualConfig A) (hne : (ζ e).1 ≠ (ζ e).2) :
    fullRegionVertexVectorEquivEdgePair A ξ ζ = 0 := by
  let α := (fullRegionVertexConfigEquivEdgePair A).symm ζ
  change ξ α = 0
  have hp := congrFun ((fullRegionVertexConfigEquivEdgePair A).apply_symm_apply ζ) e
  change (α ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Or.inl rfl⟩,
    α ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Or.inr rfl⟩) = ζ e at hp
  apply vertexVirtual_eq_zero_of_regionSlices_off_diagonal A R e hfirst hsecond hξ α
  simpa only [← congrArg Prod.fst hp, ← congrArg Prod.snd hp] using hne

/-- Simultaneously replacing the two equal endpoint labels of an internal
bond leaves every global coefficient unchanged under actual regional virtual
support conditions. Source: CPGSV21, lines 2017–2044. -/
theorem edgePair_diagonal_update_eq_of_regionSlices (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ R),
      dependentRegionSlice R τ ξ ∈ (regionVirtualBondMap A R).range)
    (ζ : EdgePairVirtualConfig A) (a b : Fin (A.bondDim e)) :
    fullRegionVertexVectorEquivEdgePair A ξ (Function.update ζ e (a, a)) =
      fullRegionVertexVectorEquivEdgePair A ξ (Function.update ζ e (b, b)) := by
  classical
  let α := (fullRegionVertexConfigEquivEdgePair A).symm (Function.update ζ e (a, a))
  let σ := Equiv.swap a b
  have hα : regionVertexEdgeLabelPerm A Finset.univ e σ α =
      (fullRegionVertexConfigEquivEdgePair A).symm (Function.update ζ e (b, b)) := by
    apply (fullRegionVertexConfigEquivEdgePair A).injective
    rw [fullRegionVertexConfigEquivEdgePair_edgeLabelPerm, Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply, Function.update_self, σ, Equiv.swap_apply_left,
      Function.update_idem]
  have h := vertexVirtual_edgeLabelPerm_of_regionSlices A R e hfirst hsecond hξ σ α
  rw [hα] at h
  exact h.symm

/-- Every internal edge has the genuine Bell-vector slice condition in
global pair coordinates when the original regional virtual slice conditions
hold. No positivity or injectivity assumption is needed.
Source: the independent-bond step of CPGSV21, lines 2017–2044. -/
theorem virtualBondSlice_mem_span_of_regionVirtualSlices (A : Tensor Γ d) (R : Finset V)
    (e : Edge Γ) (hfirst : e.val.1 ∈ R) (hsecond : e.val.2 ∈ R)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ R),
      dependentRegionSlice R τ ξ ∈ (regionVirtualBondMap A R).range)
    (ζ : EdgePairVirtualConfig A) :
    virtualBondSlice A.bondDim e ζ (fullRegionVertexVectorEquivEdgePair A ξ) ∈
      Submodule.span ℂ {virtualBondBell A.bondDim e} := by
  classical
  apply Submodule.mem_span_singleton.mpr
  refine ⟨fullRegionVertexVectorEquivEdgePair A ξ
    (Function.update ζ e ((ζ e).1, (ζ e).1)), funext fun p => ?_⟩
  change _ * virtualBondBell A.bondDim e p =
    fullRegionVertexVectorEquivEdgePair A ξ (Function.update ζ e p)
  by_cases hp : p.1 = p.2
  · simp only [virtualBondBell, hp, ite_true, mul_one]
    have hdiag : p = (p.1, p.1) := Prod.ext rfl hp.symm
    rw [hdiag]
    exact edgePair_diagonal_update_eq_of_regionSlices A R e hfirst hsecond hξ ζ _ _
  · simp only [virtualBondBell, hp, ite_false, mul_zero]
    exact (edgePair_eq_zero_of_regionSlices_off_diagonal A R e hfirst hsecond hξ
      (Function.update ζ e p) (by simpa only [Function.update_self] using hp)).symm

/-- The actual two-vertex virtual support condition forces the Bell
constraint on the edge joining those vertices. Source: the nearest-neighbour
virtual-bond step of CPGSV21, Section IV.C.1, lines 2017–2044. -/
theorem virtualBondSlice_mem_span_of_twoVertexRegionSlices (A : Tensor Γ d)
    (e : Edge Γ) {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ∀ τ : RegionVertexVirtualConfig A (Finset.univ \ {e.val.1, e.val.2}),
      dependentRegionSlice {e.val.1, e.val.2} τ ξ ∈
        (regionVirtualBondMap A {e.val.1, e.val.2}).range)
    (ζ : EdgePairVirtualConfig A) :
    virtualBondSlice A.bondDim e ζ (fullRegionVertexVectorEquivEdgePair A ξ) ∈
      Submodule.span ℂ {virtualBondBell A.bondDim e} := by
  apply virtualBondSlice_mem_span_of_regionVirtualSlices A {e.val.1, e.val.2} e
    (by simp) (by simp) hξ ζ

/-- Regional virtual conditions whose regions contain both endpoints of
every edge imply all independent Bell-bond conditions on the original graph.
Source: the simultaneous virtual-pair conditions in CPGSV21,
Section IV.C.1, lines 2017–2044. -/
theorem edgePair_mem_virtualBondGroundSpace_of_vertexVirtualParentGroundSpace
    {ι : Type*} (A : Tensor Γ d) (R : ι → Finset V)
    (hcover : ∀ e : Edge Γ, ∃ i, e.val.1 ∈ R i ∧ e.val.2 ∈ R i)
    {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ}
    (hξ : ξ ∈ vertexVirtualParentGroundSpace A R) :
    fullRegionVertexVectorEquivEdgePair A ξ ∈ virtualBondGroundSpace A.bondDim := by
  rw [mem_virtualBondGroundSpace_iff]
  intro e ζ
  obtain ⟨i, hfirst, hsecond⟩ := hcover e
  exact virtualBondSlice_mem_span_of_regionVirtualSlices A (R i) e hfirst hsecond
    ((mem_vertexVirtualParentGroundSpace_iff A R ξ).mp hξ i) ζ

/-- **The conditions of an edge in both coordinates.** A virtual vector satisfies the conditions of
the region formed by the two endpoints of the edge `e` if and only if each of its slices on `e` is
a multiple of the Bell vector. One direction is `virtualBondSlice_mem_span_of_regionVirtualSlices`;
the other uses that no bond space is zero and that the graph is simple, so that `e` is the only
edge between its endpoints. Source: CPGSV21, arXiv:2011.12127, lines 2017–2044. -/
theorem dependentRegionSlice_edgePairRegion_mem_range_iff {A : Tensor Γ d}
    (hA : ∀ e, 0 < A.bondDim e) (e : Edge Γ) {ξ : RegionVertexVirtualConfig A Finset.univ → ℂ} :
    (∀ τ : RegionVertexVirtualConfig A (Finset.univ \ edgePairRegion e),
      dependentRegionSlice (edgePairRegion e) τ ξ ∈
        (regionVirtualBondMap A (edgePairRegion e)).range) ↔
    ∀ ζ, virtualBondSlice A.bondDim e ζ (fullRegionVertexVectorEquivEdgePair A ξ) ∈
      Submodule.span ℂ {virtualBondBell A.bondDim e} := by
  classical
  refine ⟨virtualBondSlice_mem_span_of_regionVirtualSlices A _ e (by simp [edgePairRegion])
    (by simp [edgePairRegion]), fun hξ ↦ ?_⟩
  set R := edgePairRegion e
  intro τ
  have hu : e.val.1 ∈ R := by simp [R, edgePairRegion]
  have hv : e.val.2 ∈ R := by simp [R, edgePairRegion]
  set q := dependentRegionSlice R τ ξ
  -- the coordinates of a slice
  let Z (α : RegionVertexVirtualConfig A R) : EdgePairVirtualConfig A :=
    fullRegionVertexConfigEquivEdgePair A (assembleDependentRegionConfig R α τ)
  have hq (α) : q α = fullRegionVertexVectorEquivEdgePair A ξ (Z α) := by
    change _ = ξ ((fullRegionVertexConfigEquivEdgePair A).symm
      (fullRegionVertexConfigEquivEdgePair A _))
    rw [Equiv.symm_apply_apply]
    rfl
  have hmem (α) (w : V) (hw : w ∈ R) (f : IncidentEdge Γ w) :
      assembleDependentRegionConfig R α τ ⟨w, Finset.mem_univ w⟩ f = α ⟨w, hw⟩ f := by
    rw [assembleDependentRegionConfig, dite_eq_left hw]
  have hnot (α β) (w : V) (hw : w ∉ R) (f : IncidentEdge Γ w) :
      assembleDependentRegionConfig R α τ ⟨w, Finset.mem_univ w⟩ f =
        assembleDependentRegionConfig R β τ ⟨w, Finset.mem_univ w⟩ f := by
    rw [assembleDependentRegionConfig, assembleDependentRegionConfig, dite_eq_right hw,
      dite_eq_right hw]
  have hZe (α) : Z α e = (α ⟨_, hu⟩ ⟨e, Or.inl rfl⟩, α ⟨_, hv⟩ ⟨e, Or.inr rfl⟩) :=
    Prod.ext (hmem α _ hu _) (hmem α _ hv _)
  have hZ (α β) (h : ∀ w f, f.val ≠ e → α w f = β w f) (f : Edge Γ) (hf : f ≠ e) :
      Z α f = Z β f := by
    refine Prod.ext ?_ ?_
    · by_cases hw : f.val.1 ∈ R
      · exact (hmem α _ hw _).trans ((h _ _ hf).trans (hmem β _ hw _).symm)
      · exact hnot α β _ hw _
    · by_cases hw : f.val.2 ∈ R
      · exact (hmem α _ hw _).trans ((h _ _ hf).trans (hmem β _ hw _).symm)
      · exact hnot α β _ hw _
  have hbell (ζ : EdgePairVirtualConfig A) : ∃ c : ℂ, ∀ ζ' : EdgePairVirtualConfig A,
      (∀ f ≠ e, ζ' f = ζ f) →
      fullRegionVertexVectorEquivEdgePair A ξ ζ' = if (ζ' e).1 = (ζ' e).2 then c else 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hξ ζ)
    refine ⟨c, fun ζ' h ↦ ?_⟩
    have h1 := congrFun hc (ζ' e)
    have h2 : Function.update ζ e (ζ' e) = ζ' := by
      funext f
      by_cases hf : f = e
      · subst hf; simp
      · rw [Function.update_of_ne hf, h f hf]
    change c * (if _ then (1 : ℂ) else 0) = fullRegionVertexVectorEquivEdgePair A ξ
      (Function.update ζ e (ζ' e)) at h1
    rw [h2] at h1
    rw [← h1, mul_ite, mul_one, mul_zero]
  -- a labelling with prescribed boundary labels
  let ext' (μ : RegionBoundaryConfig A R) : RegionIncidentConfig A R := fun f ↦
    if h : ManyBody.IsRegionBoundaryEdge R f.val then μ ⟨f.val, h⟩ else ⟨0, hA _⟩
  have hin (f : Edge Γ) (h1 : f.val.1 ∈ R) (h2 : f.val.2 ∈ R) : f = e := by
    have h3 := f.property.1
    have h4 := e.property.1
    simp only [R, edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · rw [h1, h2] at h3; exact absurd h3 h4.asymm
        · rw [h1, h2] at h3; exact absurd h3 (lt_irrefl _)
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · rw [h1, h2] at h3; exact absurd h3 (lt_irrefl _)
        · rw [h1, h2] at h3; exact absurd h3 h4.asymm
      · exact h2
  have hcfg (η : RegionIncidentConfig A R) :
      q (regionIncidentVertexConfig A R (ext' (regionIncidentBoundaryLabel A R η))) =
        q (regionIncidentVertexConfig A R η) := by
    obtain ⟨c, hc⟩ := hbell (Z (regionIncidentVertexConfig A R η))
    rw [hq, hq, hc _ fun f hf ↦ hZ _ _ (fun w f hf ↦ ?_) f hf, hc _ fun _ _ ↦ rfl, hZe, hZe]
    · exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
    · refine dite_eq_left ?_
      by_contra hb
      rcases f.property with h | h
      · exact hf (hin _ (h.symm ▸ w.property)
          (by_contra fun h' ↦ hb (Or.inl ⟨h.symm ▸ w.property, h'⟩)))
      · exact hf (hin _ (by_contra fun h' ↦ hb (Or.inr ⟨h', h.symm ▸ w.property⟩))
          (h.symm ▸ w.property))
  refine ⟨fun μ ↦ q (regionIncidentVertexConfig A R (ext' μ)), funext fun α ↦ ?_⟩
  have h1 : regionVirtualBondMap A R (fun μ ↦ q (regionIncidentVertexConfig A R (ext' μ))) α =
      ∑ η : RegionIncidentConfig A R,
        if α = regionIncidentVertexConfig A R η then q α else 0 := by
    simp only [regionVirtualBondMap, Fintype.linearCombination_apply, Finset.sum_apply,
      Pi.smul_apply, regionVirtualBondWeight, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_eq_single (regionIncidentBoundaryLabel A R η) (fun μ _ hμ ↦ by
      rw [ite_eq_right hμ.symm]; simp) (by simp), ite_eq_left rfl, hcfg, Pi.single_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [h1]
  by_cases hα : ∃ η, α = regionIncidentVertexConfig A R η
  · obtain ⟨η, rfl⟩ := hα
    rw [Finset.sum_eq_single η (fun η' _ hη' ↦ ite_eq_right fun h ↦ hη' ?_) (by simp),
      ite_eq_left rfl]
    funext f
    rcases f.property with hf | hf
    · exact (congrFun (congrFun h ⟨_, hf⟩) ⟨f.val, Or.inl rfl⟩).symm
    · exact (congrFun (congrFun h ⟨_, hf⟩) ⟨f.val, Or.inr rfl⟩).symm
  · push Not at hα
    rw [Finset.sum_eq_zero fun η _ ↦ ite_eq_right (hα η)]
    obtain ⟨c, hc⟩ := hbell (Z α)
    rw [hq, hc _ fun _ _ ↦ rfl, hZe, ite_eq_right]
    intro h
    refine hα (fun f ↦ if h : f.val.val.1 ∈ R then α ⟨_, h⟩ ⟨f.val, Or.inl rfl⟩ else
      α ⟨_, f.property.resolve_left h⟩ ⟨f.val, Or.inr rfl⟩) ?_
    have key (f : Edge Γ) (h1 : f.val.2 ∈ R) : α ⟨_, h1⟩ ⟨f, Or.inr rfl⟩ =
        if h : f.val.1 ∈ R then α ⟨_, h⟩ ⟨f, Or.inl rfl⟩ else α ⟨_, h1⟩ ⟨f, Or.inr rfl⟩ := by
      split_ifs with h'
      · have h3 (f : Edge Γ) (hf : f = e) (h1 : f.val.2 ∈ R) (h' : f.val.1 ∈ R) :
            α ⟨_, h1⟩ ⟨f, Or.inr rfl⟩ = α ⟨_, h'⟩ ⟨f, Or.inl rfl⟩ := by
          subst hf
          exact h.symm
        exact h3 f (hin f h' h1) h1 h'
      · rfl
    have key' (w : V) (hw : w ∈ R) (f : Edge Γ) (hf : f.val.1 = w ∨ f.val.2 = w) :
        α ⟨w, hw⟩ ⟨f, hf⟩ = if h : f.val.1 ∈ R then α ⟨_, h⟩ ⟨f, Or.inl rfl⟩ else
          α ⟨f.val.2, hf.elim (fun h2 ↦ absurd (h2.symm ▸ hw) h) fun h2 ↦ h2.symm ▸ hw⟩
            ⟨f, Or.inr rfl⟩ := by
      rcases hf with rfl | rfl
      · rw [dite_eq_left hw]
      · exact key f hw
    funext w f
    exact key' w.val w.property f.val f.property

end TNLean.PEPS
