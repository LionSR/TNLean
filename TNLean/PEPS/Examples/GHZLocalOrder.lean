/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import TNLean.PEPS.ParentHamiltonian.Injective.DirectSumParentGroundSpace
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import TNLean.PEPS.Tensor.Region.CoherentSumRegion

/-!
# The GHZ state has a commuting parent Hamiltonian without local topological order

On a connected graph with at least three vertices consider the PEPS that is the direct sum of the
product states `|k⋯k⟩`, `k < d`, with nonzero amplitudes. Its state is the GHZ state `∑ₖ cₖ |k⋯k⟩`.
The projections `1 - ∑ₖ |kk⟩⟨kk|` on the pairs of neighbours form a parent Hamiltonian of this PEPS,
and they commute. For `d ≥ 2` local topological quantum order fails for every distance on the graph:
the operator `|0⟩⟨0|` on one site is the identity on one ground state and vanishes on another, so
the error function is at least `1 / 2` at every distance. A uniform field moves the energies of the
two ground states apart by the number of sites times its strength.

**Local fix (commuting parent Hamiltonians):** the source says that local topological quantum order
holds for PEPS with commuting parent Hamiltonians. This example, on a torus for instance, shows that
commuting terms are not enough. The GHZ state is in none of the isometric classes that the source
names. Documented in `docs/paper-gaps/cpgsv21_commuting_parent_local_order.tex`.

## Main results

* `TNLean.PEPS.half_le_of_hasLocalTQO`: two ground states that a local operator tells apart.
* `TNLean.PEPS.isRegionParentInteraction_ghzEdgeTerm`, `TNLean.PEPS.commute_ghzInteraction_term`:
  the commuting parent Hamiltonian.
* `TNLean.PEPS.half_le_of_hasLocalTQO_ghzInteraction`: local topological quantum order fails.
* `TNLean.PEPS.ghzInteraction_add_field_mulVec`: the splitting in a field.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section IV.C.3, line 2256]
* [Michalakis, Zwolak, *Stability of frustration-free Hamiltonians*, arXiv:1109.1588,
  Definition `def:local_tqo`]
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS

section Criterion

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

/-- Let `ψ` and `φ` be nonzero vectors that all terms of a positive interaction annihilate, and let
`O` be an operator of norm at most one on a ball with `O ψ = ψ` and `O φ = 0`. Then the error
function in the condition of local topological quantum order is at least `1 / 2`. -/
theorem half_le_of_hasLocalTQO {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef)
    {Λ : SimpleGraph V} {Δ : ℕ → ℝ} {M : ℕ} (h : Φ.HasLocalTQO Λ Δ M)
    {ψ φ : Config X → ℂ} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) (hψ0 : ∀ i, Φ.term i *ᵥ ψ = 0)
    (hφ0 : ∀ i, Φ.term i *ᵥ φ = 0) {u : V} {r l : ℕ} (hr : r ≤ M) (hl : 1 ≤ l) (hlM : l ≤ M)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X (graphBall Λ u r))
    (hO1 : ‖O‖ ≤ 1) (hOψ : O *ᵥ ψ = ψ) (hOφ : O *ᵥ φ = 0) : 1 / 2 ≤ Δ l := by
  have h1 := h u r l hr hl hlM O hO
  set P := Φ.regionGroundProjection (graphBall Λ u (r + l))
  set z := (P * O).trace / P.trace
  have hP {χ : Config X → ℂ} (hχ : ∀ i, Φ.term i *ᵥ χ = 0) : P *ᵥ χ = χ :=
    (Interaction.regionGroundProjection_mulVec_eq_self_iff hΦ).mpr fun i _ ↦ hχ i
  have key {χ : Config X → ℂ} (hχ0 : χ ≠ 0) {c : ℂ} (hc : (P * O * P - z • P) *ᵥ χ = c • χ) :
      ‖c‖ ≤ ‖P * O * P - z • P‖ := by
    have h2 := l2_opNorm_mulVec (P * O * P - z • P) (WithLp.toLp 2 χ)
    rw [hc] at h2
    replace h2 : ‖c • WithLp.toLp 2 χ‖ ≤ _ := h2
    rw [norm_smul] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr fun h ↦ hχ0 (congrArg WithLp.ofLp h))
  have h2 := key hψ (c := 1 - z) (by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, hP hψ0, hOψ, hP hψ0, sub_smul,
      one_smul])
  have h3 := key hφ (c := -z) (by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, hP hφ0, hOφ, mulVec_zero,
      zero_sub, neg_smul])
  have h4 : (1 : ℝ) ≤ ‖1 - z‖ + ‖-z‖ := by
    simpa using norm_sub_le (1 - z) (-z)
  have h5 : 0 ≤ ‖P * O * P - z • P‖ := norm_nonneg _
  have h6 : 1 / 2 ≤ ‖O‖ * Δ l := by linarith
  have h7 : 0 < Δ l := by
    by_contra! h7
    nlinarith [norm_nonneg O]
  nlinarith [norm_nonneg O]

end Criterion

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] {d : ℕ}

/-- The product state `|k⋯k⟩` as a PEPS with bonds of dimension one. -/
def constantTensor (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (d : ℕ) (k : Fin d) : Tensor Γ d where
  bondDim _ := 1
  component _ _ s := if s = k then 1 else 0

/-- The projection `1 - ∑ₖ |k⋯k⟩⟨k⋯k|` on the sites of a region. -/
def ghzEdgeTerm (d : ℕ) (R : Finset V) :
    Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ :=
  diagonal fun σ ↦ if ∃ k, ∀ v, σ v = k then 0 else 1

/-- The ground space of a region for a product state. -/
private lemma regionGroundSpace_constantTensor (k : Fin d) (R : Finset V) :
    regionGroundSpace (constantTensor Γ d k) R =
      Submodule.span ℂ {fun σ ↦ if ∀ v, σ v = k then 1 else 0} := by
  have : Unique (RegionBoundaryConfig (constantTensor Γ d k) R) :=
    inferInstanceAs (Unique (∀ _, Fin 1))
  have : Unique (RegionIncidentConfig (constantTensor Γ d k) R) :=
    inferInstanceAs (Unique (∀ _, Fin 1))
  rw [regionGroundSpace_eq_span, Set.range_unique]
  congr 2
  funext σ
  rw [openRegionWeight, Fintype.sum_unique, ite_eq_left (Subsingleton.elim _ _)]
  simp [regionIncidentWeight, constantTensor, Finset.prod_boole]

private lemma isRegionParentInteraction_ghzEdgeTerm_region (hΓ : Γ.Connected) {R : Finset V}
    (hne : R.Nonempty) (hR : (Γ.induce (R : Set V)).Connected) (hproper : R ≠ Finset.univ)
    {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) (root : V) :
    IsRegionParentInteraction (Tensor.coherentSum (constantTensor Γ d) c root) R
      (ghzEdgeTerm d R) := by
  refine ⟨posSemidef_diagonal_iff.mpr fun σ ↦ by split_ifs <;> simp, ?_⟩
  rw [Tensor.regionGroundSpace_coherentSum hne hR.preconnected _ hc root
    (exists_isRegionBoundaryEdge hΓ.preconnected hne hproper)]
  simp only [regionGroundSpace_constantTensor]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range]
  obtain ⟨w, hw⟩ := hne
  ext ψ
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro h
    refine ⟨fun k ↦ ψ fun _ ↦ k, funext fun σ ↦ ?_⟩
    have hσ := congrFun h σ
    rw [ghzEdgeTerm, mulVec_diagonal] at hσ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hk : ∃ k, ∀ v, σ v = k
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right fun h' ↦
        hj ((h' ⟨w, hw⟩).symm.trans (hk _))) (by simp), ite_eq_left hk]
      exact congrArg ψ (funext fun v ↦ (hk v).symm)
    · rw [ite_eq_right hk, one_mul] at hσ
      rw [hσ]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h' ↦ hk ⟨k, h'⟩
  · rintro ⟨a, rfl⟩
    funext σ
    rw [ghzEdgeTerm, mulVec_diagonal]
    split_ifs with hk
    · exact zero_mul _
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h' ↦ hk ⟨k, h'⟩

/-- The projections `1 - ∑ₖ |kk⟩⟨kk|` on all pairs of neighbours. -/
noncomputable def ghzInteraction (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (d : ℕ) :
    Interaction (fun _ : V ↦ Fin d) (edgePairRegion (Γ := Γ)) :=
  Interaction.ofPlace edgePairRegion fun e ↦ ghzEdgeTerm d (edgePairRegion e)

private lemma ghzInteraction_term (e : Edge Γ) :
    (ghzInteraction Γ d).term e = diagonal fun σ ↦ if σ e.val.1 = σ e.val.2 then 0 else 1 := by
  rw [ghzInteraction, Interaction.ofPlace_term, ghzEdgeTerm]
  ext σ τ
  rw [place_apply]
  have h (σ : V → Fin d) : (∃ k, ∀ v : {v // v ∈ edgePairRegion e}, σ v = k) ↔
      σ e.val.1 = σ e.val.2 := by
    constructor
    · rintro ⟨k, hk⟩
      exact (hk ⟨_, by simp [edgePairRegion]⟩).trans (hk ⟨_, by simp [edgePairRegion]⟩).symm
    · refine fun h ↦ ⟨σ e.val.1, fun v ↦ ?_⟩
      obtain ⟨v, hv⟩ := v
      obtain rfl | rfl := by simpa [edgePairRegion] using hv
      · rfl
      · exact h.symm
  by_cases hστ : σ = τ
  · subst hστ
    rw [ite_eq_left fun _ _ ↦ rfl, diagonal_apply_eq, diagonal_apply_eq]
    exact if_congr (h σ) rfl rfl
  · rw [diagonal_apply_ne _ hστ]
    split_ifs with h1
    · refine diagonal_apply_ne _ fun h2 ↦ hστ (funext fun v ↦ ?_)
      by_cases hv : v ∈ edgePairRegion e
      · exact congrFun h2 ⟨v, hv⟩
      · exact h1 v hv
    · rfl

/-- On a connected graph with at least three vertices the projections `1 - ∑ₖ |kk⟩⟨kk|` on the pairs
of neighbours form a parent Hamiltonian of the GHZ state. -/
theorem isRegionParentInteraction_ghzEdgeTerm (hΓ : Γ.Connected) (hV : 3 ≤ Fintype.card V)
    {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) (root : V) (e : Edge Γ) :
    IsRegionParentInteraction (Tensor.coherentSum (constantTensor Γ d) c root)
      (edgePairRegion e) (ghzEdgeTerm d (edgePairRegion e)) := by
  refine isRegionParentInteraction_ghzEdgeTerm_region hΓ ⟨e.val.1, by simp [edgePairRegion]⟩ ?_ ?_
    hc root
  · have h1 : (edgePairRegion e : Set V) = {e.val.1, e.val.2} := by simp [edgePairRegion]
    rw [h1]
    exact SimpleGraph.induce_pair_connected_of_adj e.property.2
  · intro h
    have h1 : (edgePairRegion e).card ≤ 2 := Finset.card_le_two
    rw [h, Finset.card_univ] at h1
    omega

/-- The terms of the parent Hamiltonian of the GHZ state are projections. -/
theorem isStarProjection_ghzInteraction_term (e : Edge Γ) :
    IsStarProjection ((ghzInteraction Γ d).term e) := by
  rw [ghzInteraction_term]
  refine ⟨?_, isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ ?_)⟩
  · rw [IsIdempotentElem, diagonal_mul_diagonal]
    congr 1
    funext σ
    split_ifs <;> simp
  · change star _ = _
    split_ifs <;> simp

/-- The terms of the parent Hamiltonian of the GHZ state commute. -/
theorem commute_ghzInteraction_term (e f : Edge Γ) :
    Commute ((ghzInteraction Γ d).term e) ((ghzInteraction Γ d).term f) := by
  rw [ghzInteraction_term, ghzInteraction_term]
  exact commute_diagonal _ _

private lemma ghzInteraction_term_mulVec_single (k : Fin d) (e : Edge Γ) :
    (ghzInteraction Γ d).term e *ᵥ Pi.single (fun _ ↦ k) 1 = 0 := by
  rw [ghzInteraction_term, diagonal_mulVec_single]
  simp

/-- **No local topological quantum order for the GHZ state.** If the condition holds up to the scale
`M` for the distance of any graph `Λ` on the sites, then its error function is at least `1 / 2` at
all distances from `1` to `M`. -/
theorem half_le_of_hasLocalTQO_ghzInteraction [Nonempty V] (hd : 2 ≤ d) {Λ : SimpleGraph V}
    {Δ : ℕ → ℝ} {M : ℕ} (h : (ghzInteraction Γ d).HasLocalTQO Λ Δ M) {l : ℕ} (hl : 1 ≤ l)
    (hlM : l ≤ M) : 1 / 2 ≤ Δ l := by
  obtain ⟨u⟩ := ‹Nonempty V›
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, hd⟩
  have hk : k₁ ≠ k₀ := by simp [k₀, k₁]
  refine half_le_of_hasLocalTQO (O := diagonal fun σ ↦ if σ u = k₀ then 1 else 0) (u := u) (r := 0)
    (fun e ↦ ?_) h (ψ := Pi.single (fun _ ↦ k₀) 1) (φ := Pi.single (fun _ ↦ k₁) 1)
    (by simp) (by simp) (ghzInteraction_term_mulVec_single k₀)
    (ghzInteraction_term_mulVec_single k₁) (Nat.zero_le _) hl hlM ?_ ?_ ?_ ?_
  · rw [ghzInteraction_term]
    exact posSemidef_diagonal_iff.mpr fun σ ↦ by split_ifs <;> simp
  · exact diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h u (mem_graphBall.mpr (by simp))]
  · rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by split_ifs <;> simp
  · rw [diagonal_mulVec_single]; simp
  · rw [diagonal_mulVec_single]; simp [hk]

/-- In the field `ε ∑ᵥ |j⟩⟨j|ᵥ` the ground state `|k⋯k⟩` keeps the energy zero for `k ≠ j` and gets
the energy `ε |V|` for `k = j`. -/
theorem ghzInteraction_add_field_mulVec (ε : ℂ) (j k : Fin d) :
    ((ghzInteraction Γ d).hamiltonian +
        ε • diagonal fun σ : V → Fin d ↦ ∑ v, if σ v = j then 1 else 0) *ᵥ
      Pi.single (fun _ ↦ k) 1 =
      (if k = j then ε * Fintype.card V else 0) • Pi.single (fun _ ↦ k) 1 := by
  rw [add_mulVec, LocalInteraction.hamiltonian, sum_mulVec,
    Finset.sum_eq_zero fun e _ ↦ ghzInteraction_term_mulVec_single k e, zero_add, smul_mulVec,
    diagonal_mulVec_single]
  split_ifs with h
  · simp [h, ← Pi.single_smul]
  · simp

end TNLean.PEPS
