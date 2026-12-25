/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondRegionConstraint
public import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction
import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveCoveringParentGroundSpace

/-!
# Nearest-neighbor parents of injective PEPS

Edge-pair regions cover every vertex when the graph has no isolated vertices.
On an arbitrary finite graph, add singleton regions at precisely the isolated
vertices. Both families then give the actual closed PEPS span as their common
regional space, and as the kernel of every positive exact-kernel parent family.

Source: CPGSV21, arXiv:2011.12127, Section IV.C.1, the nearest-neighbor
virtual-pair uniqueness argument, lines 2017–2044.

**Local fix (isolated vertices):** Edge interactions do not constrain an
isolated site's unused physical directions. The edge-only statements assume
that every vertex has a neighbor; the unrestricted graph statements include
isolated-site singleton parents. See
`docs/paper-gaps/cpgsv21_injective_parent_reconstruction.tex`.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond
spaces as nonzero (arXiv:1804.04964, lines 582 and 1037 of
`Papers/1804.04964/paper_normal.tex`) without listing this among the
hypotheses. The four one-dimensionality theorems here take
`Tensor.IsInjective`, whose field `bondDim_pos` carries the convention; with a
zero-dimensional bond the closed PEPS vector is zero. The span and kernel
theorems take vertex injectivity alone. Documented in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
-/

@[expose] public section

open ManyBody (Edge assembleDependentRegionConfig)

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The two endpoints of an actual graph edge. Source: the nearest-neighbor
regions in CPGSV21, Section IV.C.1, lines 2032–2044. -/
def edgePairRegion (e : Edge Γ) : Finset V := {e.val.1, e.val.2}

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Every edge is covered by its own endpoint region. -/
theorem edgePairRegion_covers_edges (e : Edge Γ) :
    ∃ f : Edge Γ, e.val.1 ∈ edgePairRegion f ∧ e.val.2 ∈ edgePairRegion f := by
  exact ⟨e, by simp [edgePairRegion], by simp [edgePairRegion]⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- An adjacent vertex belongs to the corresponding unordered endpoint region. -/
theorem mem_edgePairRegion_of_adj {v w : V} (h : Γ.Adj v w) :
    v ∈ edgePairRegion (ManyBody.Edge.ofAdj h) := by
  rcases ManyBody.Edge.ofAdj_endpoints h with h | h <;> simp [edgePairRegion, h.1, h.2]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Edge-pair regions cover the vertices if every vertex has a neighbor. -/
theorem edgePairRegion_covers_vertices
    (hneighbors : ∀ v, ∃ w, Γ.Adj v w) : ∀ v, ∃ e : Edge Γ, v ∈ edgePairRegion e := by
  intro v
  obtain ⟨w, h⟩ := hneighbors v
  exact ⟨ManyBody.Edge.ofAdj h, mem_edgePairRegion_of_adj h⟩

/-- Edge-pair regions together with singleton regions at isolated vertices.
Source: the graph parent construction of CPGSV21, Section IV.C.1,
lines 2003–2044, with the isolated-site coverage convention above. -/
def edgeAndIsolatedRegion : Edge Γ ⊕ {v : V // ¬ ∃ w, Γ.Adj v w} → Finset V
  | .inl e => edgePairRegion e
  | .inr v => {v.val}

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Edge-pair and isolated-site regions cover every vertex of an arbitrary graph. -/
theorem edgeAndIsolatedRegion_covers_vertices :
    ∀ v, ∃ i, v ∈ edgeAndIsolatedRegion (Γ := Γ) i := by
  classical
  intro v
  by_cases h : ∃ w, Γ.Adj v w
  · obtain ⟨w, hw⟩ := h
    exact ⟨Sum.inl (ManyBody.Edge.ofAdj hw), mem_edgePairRegion_of_adj hw⟩
  · exact ⟨Sum.inr ⟨v, h⟩, Finset.mem_singleton_self v⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Every edge is covered by the edge-pair part of the augmented family. -/
theorem edgeAndIsolatedRegion_covers_edges (e : Edge Γ) :
    ∃ i, e.val.1 ∈ edgeAndIsolatedRegion (Γ := Γ) i ∧
      e.val.2 ∈ edgeAndIsolatedRegion (Γ := Γ) i := by
  exact ⟨Sum.inl e, by simp [edgeAndIsolatedRegion, edgePairRegion],
    by simp [edgeAndIsolatedRegion, edgePairRegion]⟩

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

/-- The number of edges that contain a vertex is its degree. -/
theorem card_filter_mem_edgePairRegion (v : V) :
    (Finset.univ.filter fun e : Edge Γ ↦ v ∈ edgePairRegion e).card = Γ.degree v := by
  rw [← card_incidentEdge Γ v, Fintype.card_subtype]
  simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton, eq_comm]

/-- Without isolated vertices, actual nearest-neighbor regional conditions
select exactly the closed injective PEPS span. Source: CPGSV21,
Section IV.C.1, the nearest-neighbor uniqueness argument, lines 2032–2044. -/
theorem regionParentGroundSpace_edgePairs_eq_span
    (A : Tensor Γ d) (hA : IsVertexInjective A)
    (hneighbors : ∀ v, ∃ w, Γ.Adj v w) :
    regionParentGroundSpace A (edgePairRegion (Γ := Γ)) = Submodule.span ℂ {stateCoeff A} :=
  regionParentGroundSpace_eq_span_of_isVertexInjective_of_cover A hA edgePairRegion
    (edgePairRegion_covers_vertices hneighbors) edgePairRegion_covers_edges

/-- An injective PEPS has a one-dimensional nearest-neighbor parent space
on a graph without isolated vertices. Source: CPGSV21, Section IV.C.1,
the nearest-neighbor uniqueness argument, lines 2032–2044. -/
theorem finrank_regionParentGroundSpace_edgePairs_eq_one
    (A : Tensor Γ d) (hA : A.IsInjective) (hneighbors : ∀ v, ∃ w, Γ.Adj v w) :
    Module.finrank ℂ (regionParentGroundSpace A (edgePairRegion (Γ := Γ))) = 1 :=
  finrank_regionParentGroundSpace_eq_one_of_isInjective_of_cover A hA edgePairRegion
    (edgePairRegion_covers_vertices hneighbors) edgePairRegion_covers_edges

/-- Every positive exact-kernel nearest-neighbor parent has the closed
injective PEPS span as its kernel, provided no vertex is isolated.
Source: CPGSV21, Section IV.C.1, lines 2032–2044. -/
theorem ker_hamiltonian_ofPlace_edgePairs_eq_span
    (A : Tensor Γ d) (hA : IsVertexInjective A)
    (hneighbors : ∀ v, ∃ w, Γ.Adj v w)
    (H : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ)
    (hH : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) :
    (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) edgePairRegion H).hamiltonian).ker =
      Submodule.span ℂ {stateCoeff A} :=
  ker_hamiltonian_ofPlace_eq_span_of_isVertexInjective_of_cover A hA edgePairRegion
    (edgePairRegion_covers_vertices hneighbors) edgePairRegion_covers_edges H hH

/-- On an arbitrary graph, edge-pair conditions and isolated-site conditions
select exactly the closed injective PEPS span. Source: the finite-graph
covering-region consequence of CPGSV21, Section IV.C.1, lines 2017–2044. -/
theorem regionParentGroundSpace_edgeAndIsolated_eq_span
    (A : Tensor Γ d) (hA : IsVertexInjective A) :
    regionParentGroundSpace A (edgeAndIsolatedRegion (Γ := Γ)) = Submodule.span ℂ {stateCoeff A} :=
  regionParentGroundSpace_eq_span_of_isVertexInjective_of_cover A hA edgeAndIsolatedRegion
    edgeAndIsolatedRegion_covers_vertices edgeAndIsolatedRegion_covers_edges

/-- An injective PEPS has a one-dimensional augmented nearest-neighbor parent
space on every finite graph. Source: the covering-region consequence of
CPGSV21, Section IV.C.1, lines 2017–2044. -/
theorem finrank_regionParentGroundSpace_edgeAndIsolated_eq_one
    (A : Tensor Γ d) (hA : A.IsInjective) :
    Module.finrank ℂ (regionParentGroundSpace A (edgeAndIsolatedRegion (Γ := Γ))) = 1 :=
  finrank_regionParentGroundSpace_eq_one_of_isInjective_of_cover A hA
    edgeAndIsolatedRegion edgeAndIsolatedRegion_covers_vertices
    edgeAndIsolatedRegion_covers_edges

/-- Arbitrary positive exact-kernel parents on the edge-pair and isolated-site
regions have precisely the closed injective PEPS span as their kernel.
Source: finite-graph covering-region consequence of CPGSV21,
Section IV.C.1, lines 2003–2044. -/
theorem ker_hamiltonian_ofPlace_edgeAndIsolated_eq_span
    (A : Tensor Γ d) (hA : IsVertexInjective A)
    (H : (i : Edge Γ ⊕ {v : V // ¬ ∃ w, Γ.Adj v w}) →
      Matrix (RegionPhysicalConfig (d := d) (edgeAndIsolatedRegion i))
        (RegionPhysicalConfig (d := d) (edgeAndIsolatedRegion i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction A (edgeAndIsolatedRegion i) (H i)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        edgeAndIsolatedRegion H).hamiltonian).ker =
      Submodule.span ℂ {stateCoeff A} := by
  classical
  exact ker_hamiltonian_ofPlace_eq_span_of_isVertexInjective_of_cover A hA
    edgeAndIsolatedRegion edgeAndIsolatedRegion_covers_vertices
    edgeAndIsolatedRegion_covers_edges H hH

/-- For an injective PEPS, every exact-kernel nearest-neighbor Hamiltonian
has a one-dimensional kernel on a graph without isolated vertices.
Source: CPGSV21, Section IV.C.1, lines 2032–2044. -/
theorem finrank_ker_hamiltonian_ofPlace_edgePairs_eq_one
    (A : Tensor Γ d) (hA : A.IsInjective) (hneighbors : ∀ v, ∃ w, Γ.Adj v w)
    (H : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ)
    (hH : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) :
    Module.finrank ℂ (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) edgePairRegion H).hamiltonian).ker =
      1 := by
  rw [ker_hamiltonian_ofPlace A edgePairRegion H hH]
  exact finrank_regionParentGroundSpace_edgePairs_eq_one A hA hneighbors

/-- For an injective PEPS, every exact-kernel augmented nearest-neighbor
Hamiltonian has a one-dimensional kernel on an arbitrary finite graph.
Source: covering-region consequence of CPGSV21, Section IV.C.1, lines 2017–2044. -/
theorem finrank_ker_hamiltonian_ofPlace_edgeAndIsolated_eq_one
    (A : Tensor Γ d) (hA : A.IsInjective)
    (H : (i : Edge Γ ⊕ {v : V // ¬ ∃ w, Γ.Adj v w}) →
      Matrix (RegionPhysicalConfig (d := d) (edgeAndIsolatedRegion i))
        (RegionPhysicalConfig (d := d) (edgeAndIsolatedRegion i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction A (edgeAndIsolatedRegion i) (H i)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        edgeAndIsolatedRegion H).hamiltonian).ker =
      1 := by
  classical
  rw [ker_hamiltonian_ofPlace A edgeAndIsolatedRegion H hH]
  exact finrank_regionParentGroundSpace_edgeAndIsolated_eq_one A hA

end TNLean.PEPS
