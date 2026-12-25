/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction
public import TNLean.PEPS.Tensor.Region.CoherentSumRegion
public import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveNearestNeighborParent
import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveCoveringParentGroundSpace
import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondState

/-!
# Parent Hamiltonians of PEPS with a GHZ-type structure

Let `A k` be finitely many PEPS tensors on a connected graph such that at every vertex the vectors
of all the `A k` together are linearly independent: their direct sum is injective on the
block-diagonal virtual boundary conditions. The parent Hamiltonian of the direct sum, with terms on
pairs of neighbouring vertices, has the ground space spanned by the states of the `A k`, and its
degeneracy is the number of blocks.

The site matrices that select the block `k` at `v` act on the ground space of a region in the same
way for all vertices `v` of the region. By connectivity they split a ground state into parts that
are ground states of the single blocks, and each block has one ground state.

**Local fix (injectivity of all blocks):** the source asks for "injectivity of all block". If each
block is injective separately, the statement fails: for the product states of `|0⟩`, `|1⟩` and
`|+⟩` on a triangle the ground space has dimension four. The hypothesis here is injectivity of all
blocks together. Documented in `docs/paper-gaps/cpgsv21_ghz_type_peps_injectivity.tex`.

The regions must have a crossing bond. A region without one, such as a whole graph of two vertices,
only sees the sum of the blocks.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section IV.C.2, line 2132]
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {V κ : Type*} [Fintype V] [LinearOrder V] [Fintype κ]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The matrix `Q` on the site `v` of a register with sites `X`. -/
private def siteOp {X : Type*} [DecidableEq X] (v : X) (Q : Matrix (Fin d) (Fin d) ℂ) :
    ((X → Fin d) → ℂ) →ₗ[ℂ] ((X → Fin d) → ℂ) where
  toFun ψ σ := ∑ s, Q (σ v) s * ψ (Function.update σ v s)
  map_add' ψ φ := by funext σ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by funext σ; simp [Finset.mul_sum, mul_left_comm]

private lemma siteOp_apply {X : Type*} [DecidableEq X] (v : X) (Q : Matrix (Fin d) (Fin d) ℂ)
    (ψ : (X → Fin d) → ℂ) (σ : X → Fin d) :
    siteOp v Q ψ σ = ∑ s, Q (σ v) s * ψ (Function.update σ v s) := rfl

private lemma siteOp_prod {X : Type*} [Fintype X] [DecidableEq X] (v : X)
    {Q : Matrix (Fin d) (Fin d) ℂ} {f : X → Fin d → ℂ} {c : ℂ}
    (h : Q.mulVec (f v) = c • f v) :
    siteOp v Q (fun σ ↦ ∏ w, f w (σ w)) = c • fun σ : X → Fin d ↦ ∏ w, f w (σ w) := by
  funext σ
  have h1 (s : Fin d) : ∏ w, f w (Function.update σ v s w) =
      f v s * ∏ w ∈ Finset.univ.erase v, f w (σ w) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun w hw ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  have h2 := congrFun h (σ v)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
  simp only [siteOp_apply, h1, ← mul_assoc, ← Finset.sum_mul, h2, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, Finset.mul_prod_erase _ (fun w ↦ f w (σ w)) (Finset.mem_univ v)]

/-- A site matrix that multiplies all vectors of the tensor at `v ∈ R` by `c` multiplies the
ground space of the region `R` by `c`. -/
private lemma siteOp_of_mem_regionGroundSpace {A : Tensor Γ d} {R : Finset V} {v : V} (hv : v ∈ R)
    {Q : Matrix (Fin d) (Fin d) ℂ} {c : ℂ}
    (h : ∀ η, Q.mulVec (A.component v η) = c • A.component v η)
    {q : RegionPhysicalConfig (d := d) R → ℂ} (hq : q ∈ regionGroundSpace A R) :
    siteOp ⟨v, hv⟩ Q q = c • q := by
  rw [regionGroundSpace_eq_span] at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    have h1 : openRegionWeight A R μ = ∑ η : RegionIncidentConfig A R,
        (if regionIncidentBoundaryLabel A R η = μ then (1 : ℂ) else 0) •
          fun σ ↦ regionIncidentWeight A R η σ := by
      funext σ
      simp only [openRegionWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul,
        zero_mul]
    rw [h1, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [map_smul, smul_comm c]
    congr 1
    exact siteOp_prod (f := fun w : {w : V // w ∈ R} ↦ A.component w.val
      (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩)) ⟨v, hv⟩ (h _)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

private lemma regionSliceMap_siteOp {R : Finset V} {v : V} (hv : v ∈ R)
    (Q : Matrix (Fin d) (Fin d) ℂ) (ψ : (V → Fin d) → ℂ)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ R)) :
    regionSliceMap R τ (siteOp v Q ψ) = siteOp ⟨v, hv⟩ Q (regionSliceMap R τ ψ) := by
  funext σ
  change ∑ s, Q (assembleRegionσ R σ τ v) s * ψ (Function.update (assembleRegionσ R σ τ) v s) =
    ∑ s, Q (σ ⟨v, hv⟩) s * ψ (assembleRegionσ R (Function.update σ ⟨v, hv⟩ s) τ)
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : assembleRegionσ R σ τ v = σ ⟨v, hv⟩ := assembleRegionσ_mem R σ τ ⟨v, hv⟩
  have h2 : Function.update (assembleRegionσ R σ τ) v s =
      assembleRegionσ R (Function.update σ ⟨v, hv⟩ s) τ := by
    funext w
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self, assembleRegionσ_mem R _ τ ⟨w, hv⟩, Function.update_self]
    · rw [Function.update_of_ne hwv]
      by_cases hw : w ∈ R
      · rw [assembleRegionσ_mem R _ τ ⟨w, hw⟩, assembleRegionσ_mem R _ τ ⟨w, hw⟩,
          Function.update_of_ne (fun h ↦ hwv (congrArg Subtype.val h))]
      · simp only [assembleRegionσ, dite_eq_right hw]
  rw [h1, h2]

/-- Vectors with the same slices on a region agree. -/
private lemma eq_of_regionSliceMap_eq (R : Finset V) {ψ φ : (V → Fin d) → ℂ}
    (h : ∀ τ, regionSliceMap R τ ψ = regionSliceMap R τ φ) : ψ = φ := by
  funext η
  obtain ⟨⟨σ, τ⟩, rfl⟩ := (regionConfigEquiv (d := d) R).symm.surjective η
  exact congrFun (h τ) σ

omit [Fintype V] [Fintype κ] in
/-- Site matrices that select one tensor of the family. -/
private lemma exists_selector {A : κ → Tensor Γ d} [DecidableEq κ] (v : V)
    (hA : LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) :
    ∃ Q : κ → Matrix (Fin d) (Fin d) ℂ, ∀ k j η,
      (Q k).mulVec ((A j).component v η) =
        (if j = k then (1 : ℂ) else 0) • (A j).component v η := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) (LinearMap.ker_eq_bot.mpr hA)
  have hL' (p : (k : κ) × LocalVirtualConfig (A k) v) :
      L ((A p.1).component v p.2) = Finsupp.single p 1 := by
    have := LinearMap.congr_fun hL (Finsupp.single p 1)
    simpa using this
  refine ⟨fun k ↦ LinearMap.toMatrix' ((Finsupp.linearCombination ℂ
    fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (if p.1 = k then (1 : ℂ) else 0) • (A p.1).component v p.2) ∘ₗ L), fun k j η ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hL' ⟨j, η⟩]
  simp

omit [Fintype V] [Fintype κ] in
private lemma isVertexInjective_of_family (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) (k : κ) : IsVertexInjective (A k) := fun v ↦
  (hA v).comp (fun η ↦ (⟨k, η⟩ : (k : κ) × LocalVirtualConfig (A k) v))
    fun _ _ h ↦ by simpa using h

omit [Fintype κ] in
/-- **Ground space of a sum of injective PEPS.** Let `A k` be tensors on a connected graph for which
at every vertex the vectors of all the tensors together are linearly independent. The vectors whose
slices on every region lie in the sum of the ground spaces of the `A k` are the linear combinations
of the states of the `A k`, if the regions are not empty and cover all vertices and edges.
Source: CPGSV21, line 2132. -/
theorem iInf_comap_iSup_regionGroundSpace_eq_span [Nonempty V] [Finite κ]
    (hΓ : Γ.Preconnected)
    (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) {ι : Type*} (R : ι → Finset V) (hR : ∀ i, (R i).Nonempty)
    (hvertices : ∀ v, ∃ i, v ∈ R i)
    (hedges : ∀ e : Edge Γ, ∃ i, e.val.1 ∈ R i ∧ e.val.2 ∈ R i) :
    (⨅ i, ⨅ τ, (⨆ k, regionGroundSpace (A k) (R i)).comap (regionSliceMap (R i) τ)) =
      Submodule.span ℂ (Set.range fun k ↦ stateCoeff (A k)) := by
  classical
  have := Fintype.ofFinite κ
  apply le_antisymm
  swap
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap]
    exact fun i τ ↦ Submodule.mem_iSup_of_mem k
      (stateCoeff_slice_mem_regionGroundSpace (A k) (R i) τ)
  intro ψ hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  choose Q hQ using fun v ↦ exists_selector v (hA v)
  -- on the sum of the regional spaces the site matrices are the projections onto the summands
  have hreg (i : ι) {q : RegionPhysicalConfig (d := d) (R i) → ℂ}
      (hq : q ∈ ⨆ k, regionGroundSpace (A k) (R i)) :
      (∀ k v (hv : v ∈ R i), siteOp ⟨v, hv⟩ (Q v k) q ∈ regionGroundSpace (A k) (R i)) ∧
      (∀ k v (hv : v ∈ R i) w (hw : w ∈ R i),
        siteOp ⟨v, hv⟩ (Q v k) q = siteOp ⟨w, hw⟩ (Q w k) q) ∧
      ∀ v (hv : v ∈ R i), ∑ k, siteOp ⟨v, hv⟩ (Q v k) q = q := by
    induction hq using Submodule.iSup_induction' with
    | mem j x hx =>
      have h1 (k v) (hv : v ∈ R i) : siteOp ⟨v, hv⟩ (Q v k) x =
          (if j = k then (1 : ℂ) else 0) • x :=
        siteOp_of_mem_regionGroundSpace hv (hQ v k j) hx
      refine ⟨fun k v hv ↦ ?_, fun k v hv w hw ↦ by rw [h1, h1], fun v hv ↦ by simp [h1]⟩
      rw [h1]
      split_ifs with h
      · subst h; simpa using hx
      · simp
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨fun k v hv ↦ ?_, fun k v hv w hw ↦ ?_, fun v hv ↦ ?_⟩
      · rw [map_add]; exact add_mem (hx.1 k v hv) (hy.1 k v hv)
      · rw [map_add, map_add, hx.2.1 k v hv w hw, hy.2.1 k v hv w hw]
      · simp only [map_add, Finset.sum_add_distrib, hx.2.2 v hv, hy.2.2 v hv]
  have hpair (i : ι) {v w : V} (hv : v ∈ R i) (hw : w ∈ R i) (k : κ) :
      siteOp v (Q v k) ψ = siteOp w (Q w k) ψ :=
    eq_of_regionSliceMap_eq (R i) fun τ ↦ by
      rw [regionSliceMap_siteOp hv, regionSliceMap_siteOp hw]
      exact (hreg i (hψ i τ)).2.1 k v hv w hw
  have hconst (k : κ) (v w : V) : siteOp v (Q v k) ψ = siteOp w (Q w k) ψ := by
    apply Relation.reflTransGen_le_of_equivalence_of_le
      (Setoid.ker fun v ↦ siteOp v (Q v k) ψ).iseqv _ v w
      ((SimpleGraph.reachable_iff_reflTransGen v w).mp (hΓ v w))
    intro x y hxy
    obtain ⟨i, h1, h2⟩ := hedges (ManyBody.Edge.ofAdj hxy)
    rcases ManyBody.Edge.ofAdj_endpoints hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact hpair i (hx ▸ h1) (hy ▸ h2) k
    · exact hpair i (hx ▸ h2) (hy ▸ h1) k
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum : ∑ k, siteOp v₀ (Q v₀ k) ψ = ψ := by
    obtain ⟨i, hi⟩ := hvertices v₀
    refine eq_of_regionSliceMap_eq (R i) fun τ ↦ ?_
    simp only [map_sum, regionSliceMap_siteOp hi]
    exact (hreg i (hψ i τ)).2.2 v₀ hi
  rw [← hsum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hmem : siteOp v₀ (Q v₀ k) ψ ∈ regionParentGroundSpace (A k) R := by
    simp only [regionParentGroundSpace, Submodule.mem_iInf, Submodule.mem_comap]
    intro i τ
    obtain ⟨v, hv⟩ := hR i
    rw [hconst k v₀ v, regionSliceMap_siteOp hv]
    exact (hreg i (hψ i τ)).1 k v hv
  rw [regionParentGroundSpace_eq_span_of_isVertexInjective_of_cover (A k)
    (isVertexInjective_of_family A hA k) R hvertices
    hedges] at hmem
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self k)) hmem

/-- The selecting site matrices act on the closed states as on the site vectors. -/
private lemma siteOp_stateCoeff {A : Tensor Γ d} {v : V} {Q : Matrix (Fin d) (Fin d) ℂ} {c : ℂ}
    (h : ∀ η, Q.mulVec (A.component v η) = c • A.component v η) :
    siteOp v Q (stateCoeff A) = c • stateCoeff A :=
  eq_of_regionSliceMap_eq {v} fun τ ↦ by
    rw [regionSliceMap_siteOp (Finset.mem_singleton_self v), map_smul]
    exact siteOp_of_mem_regionGroundSpace _ h (stateCoeff_slice_mem_regionGroundSpace A {v} τ)

omit [Fintype κ] in
/-- The states of the blocks are linearly independent if no bond space is zero. -/
theorem linearIndependent_stateCoeff_of_vertex [Nonempty V] [Finite κ] (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) (hpos : ∀ k e, 0 < (A k).bondDim e) :
    LinearIndependent ℂ fun k ↦ stateCoeff (A k) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨Q, hQ⟩ := exists_selector v (hA v)
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h1 := congrArg (siteOp v (Q k)) hg
  simp only [map_sum, map_smul, siteOp_stateCoeff (hQ k _), map_zero] at h1
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [ite_eq_right hj, zero_smul, smul_zero])
    (by simp), ite_eq_left rfl, one_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_right
    ((stateCoeff_ne_zero_iff_bondDim_pos_of_isVertexInjective (A k)
      (isVertexInjective_of_family A hA k)).mpr (hpos k))

omit [DecidableRel Γ.Adj] in
/-- A nonempty proper region of a connected graph has a crossing edge. -/
private lemma exists_isRegionBoundaryEdge (hΓ : Γ.Preconnected) {R : Finset V} (hne : R.Nonempty)
    (hR : R ≠ Finset.univ) : ∃ e : Edge Γ, ManyBody.IsRegionBoundaryEdge R e := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ R := by
    by_contra h
    exact hR (Finset.eq_univ_of_forall fun v ↦ not_not.mp fun hv ↦ h ⟨v, hv⟩)
  obtain ⟨p⟩ := hΓ u v
  obtain ⟨⟨⟨x, y⟩, hxy⟩, -, hx, hy⟩ := p.exists_boundary_dart (R : Set V) hu hv
  have hx' : x ∈ R := hx
  have hy' : y ∉ R := hy
  refine ⟨ManyBody.Edge.ofAdj hxy, ?_⟩
  rcases ManyBody.Edge.ofAdj_endpoints hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rwa [h1], by rwa [h2]⟩
  · exact Or.inr ⟨by rwa [h1], by rwa [h2]⟩

/-- **Ground space of a GHZ-type PEPS.** The parent conditions of the direct sum of the `A k` on
connected proper regions that cover all vertices and edges of a connected graph select the
linear combinations of the states of the `A k`. The nonzero coefficients `c k` of the blocks do not
matter. Source: CPGSV21, line 2132. -/
theorem regionParentGroundSpace_coherentSum_eq_span (hΓ : Γ.Connected) (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) {c : κ → ℂ} (hc : ∀ k, c k ≠ 0) (root : V)
    {ι : Type*} (R : ι → Finset V) (hR : ∀ i, (Γ.induce (R i : Set V)).Connected)
    (hproper : ∀ i, R i ≠ Finset.univ) (hvertices : ∀ v, ∃ i, v ∈ R i)
    (hedges : ∀ e : Edge Γ, ∃ i, e.val.1 ∈ R i ∧ e.val.2 ∈ R i) :
    regionParentGroundSpace (Tensor.coherentSum A c root) R =
      Submodule.span ℂ (Set.range fun k ↦ stateCoeff (A k)) := by
  have := hΓ.nonempty
  have hne (i : ι) : (R i).Nonempty :=
    let ⟨v⟩ := (hR i).nonempty
    ⟨v.val, v.property⟩
  rw [← iInf_comap_iSup_regionGroundSpace_eq_span hΓ.preconnected A hA R hne hvertices hedges]
  simp only [regionParentGroundSpace]
  refine iInf_congr fun i ↦ iInf_congr fun τ ↦ ?_
  rw [Tensor.regionGroundSpace_coherentSum (hne i) (hR i).preconnected A hc root
    (exists_isRegionBoundaryEdge hΓ.preconnected (hne i) (hproper i))]

/-- **Two-vertex parent Hamiltonian of a GHZ-type PEPS.** On a connected graph with at least three
vertices, every parent Hamiltonian of the direct sum with one term on each pair of neighbours has
the ground space spanned by the states of the blocks. Source: CPGSV21, line 2132. -/
theorem ker_hamiltonian_ofPlace_edgePairs_coherentSum_eq_span (hΓ : Γ.Connected)
    (hV : 3 ≤ Fintype.card V) (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) {c : κ → ℂ} (hc : ∀ k, c k ≠ 0) (root : V)
    (H : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ)
    (hH : ∀ e, IsRegionParentInteraction (Tensor.coherentSum A c root) (edgePairRegion e) (H e)) :
    (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) edgePairRegion H).hamiltonian).ker =
      Submodule.span ℂ (Set.range fun k ↦ stateCoeff (A k)) := by
  rw [ker_hamiltonian_ofPlace _ edgePairRegion H hH]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine regionParentGroundSpace_coherentSum_eq_span hΓ A hA hc root edgePairRegion (fun e ↦ ?_)
    (fun e h ↦ ?_) (edgePairRegion_covers_vertices fun v ↦ ?_) edgePairRegion_covers_edges
  · have h1 : (edgePairRegion e : Set V) = {e.val.1, e.val.2} := by simp [edgePairRegion]
    rw [h1]
    exact SimpleGraph.induce_pair_connected_of_adj e.property.2
  · have h1 : (edgePairRegion e).card ≤ 2 := Finset.card_le_two
    rw [h, Finset.card_univ] at h1
    omega
  · exact hΓ.preconnected.exists_adj_of_nontrivial v

/-- The degeneracy is the number of blocks, if no bond space is zero. -/
theorem finrank_span_stateCoeff_eq_card [Nonempty V] (A : κ → Tensor Γ d)
    (hA : ∀ v, LinearIndependent ℂ fun p : (k : κ) × LocalVirtualConfig (A k) v ↦
      (A p.1).component v p.2) (hpos : ∀ k e, 0 < (A k).bondDim e) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun k ↦ stateCoeff (A k))) = Fintype.card κ :=
  finrank_span_eq_card (linearIndependent_stateCoeff_of_vertex A hA hpos)

end TNLean.PEPS
