/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.NormalBondDimension
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
import TNLean.PEPS.Injectivity.Region.OverlapUnion
import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.NormalPhysicalSymmetry

/-!
# A blocking around an edge needs that edge as its whole bond

The Fundamental Theorem for normal PEPS (arXiv:1804.04964, theorem labelled `normal`,
lines 1576--1583 of `Papers/1804.04964/paper_normal.tex`) assumes that the two networks can
be blocked into a three-partite injective MPS around every edge. The formal theorem reads
this with the edge as the entire bond between the first two blocks (`hsingle` in
`fundamentalTheorem_normalPEPS`). This file shows that the condition cannot be dropped: if
the two blocks may share a second edge, the conclusion fails on a connected graph with all
bond dimensions equal to two.

Take the triangle `0, 1, 2` with a further vertex `3` joined to `2`. Vertices `0` and `2`
share two maximally entangled pairs, one along the edge `02` and one through vertex `1`,
whose tensor is the identity from the edge `01` to the edge `12`. Vertices `2` and `3` share
a third pair along the edge `23`. In the first tensor the first qubit of vertex `0` uses the
path through `1` and the second qubit the edge `02`; in the second tensor the two paths are
exchanged at both ends. The states agree. The regions `{0}`, `{2}`, `{3}`, `{0, 1}` and
`{1, 2}` are injective, which gives all the blockings and one-site comparisons, but the
exchange of two bonds is not a product of gauges on the two bonds.

Documented in `docs/paper-gaps/peps_normal_ft_section3_route.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

section IndicatorTensor

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open scoped Classical in
/-- A tensor whose entries are the indicators of local relations is injective on a region
when every boundary configuration is realized there and the physical configuration
determines the boundary configuration. -/
theorem regionBlockedTensorInjective_of_indicator (A : Tensor G d)
    (P : V → VirtualConfig A → Fin d → Prop)
    (hA : ∀ v ζ s, A.component v (fun ie ↦ ζ ie.val) s = if P v ζ s then 1 else 0)
    (hpos : ∀ e, 0 < A.bondDim e) (R : Finset V)
    (hex : ∀ ζ : VirtualConfig A, ∃ (ζ' : VirtualConfig A) (τ : V → Fin d),
      (∀ f, ManyBody.IsRegionBoundaryEdge (G := G) R f → ζ' f = ζ f) ∧
        ∀ w ∈ R, P w ζ' (τ w))
    (huniq : ∀ (ζ ζ' : VirtualConfig A) (τ : V → Fin d), (∀ w ∈ R, P w ζ (τ w)) →
      (∀ w ∈ R, P w ζ' (τ w)) → ∀ f, ManyBody.IsRegionBoundaryEdge (G := G) R f → ζ f = ζ' f) :
    RegionBlockedTensorInjective (G := G) A R := by
  have hprod (ζ : VirtualConfig A) (τ : V → Fin d) :
      (∏ w : {w : V // w ∈ R}, A.component w.val (fun ie ↦ ζ ie.val) (τ w.val)) =
        if ∀ w ∈ R, P w ζ (τ w) then 1 else 0 := by
    simp only [hA, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies,
      Subtype.forall]
  have hreal (β : RegionBoundaryConfig (G := G) A R) : ∃ (ζ : VirtualConfig A) (τ : V → Fin d),
      regionBoundaryLabel (G := G) A R ζ = β ∧ ∀ w ∈ R, P w ζ (τ w) := by
    obtain ⟨ζ, τ, hζ, hP⟩ := hex fun e ↦
      if h : ManyBody.IsRegionBoundaryEdge (G := G) R e then β ⟨e, h⟩ else ⟨0, hpos e⟩
    exact ⟨ζ, τ, funext fun f ↦ by
      rw [regionBoundaryLabel_apply, hζ f.val f.property, dite_eq_left f.property], hP⟩
  choose z t hz ht using hreal
  rw [RegionBlockedTensorInjective, Fintype.linearIndependent_iff]
  intro c hc β
  have h := congrFun hc fun w ↦ t β w.val
  rw [Finset.sum_apply, Finset.sum_eq_single β] at h
  · refine (mul_eq_zero.mp h).resolve_right ?_
    change regionBlockedWeight (G := G) A R β _ ≠ 0
    simp only [regionBlockedWeight, hprod, Finset.sum_boole]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (a := z β) 
      (Finset.mem_filter.mpr ⟨by simp [hz β], ht β⟩))
  · intro γ _ hγ
    change c γ * regionBlockedWeight (G := G) A R γ _ = 0
    simp only [regionBlockedWeight, hprod]
    rw [Finset.sum_eq_zero, mul_zero]
    intro ζ hζ
    refine ite_eq_right fun hP ↦ hγ ?_
    rw [← (Finset.mem_filter.mp hζ).2, ← hz β]
    exact funext fun f ↦ huniq ζ (z β) (t β) hP (ht β) f.val f.property
  · simp

end IndicatorTensor

namespace ParallelBond

/-- The triangle `0, 1, 2` with the edge `23` attached. -/
def graph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ (a ≠ 3 ∨ b = 2) ∧ (b ≠ 3 ∨ a = 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ (a ≠ 3 ∨ b = 2) ∧ (b ≠ 3 ∨ a = 2)))

/-- The edge between vertices `0` and `1`. -/
def e01 : Edge graph := ⟨(0, 1), by decide⟩
/-- The edge between vertices `1` and `2`. -/
def e12 : Edge graph := ⟨(1, 2), by decide⟩
/-- The edge between vertices `0` and `2`. -/
def e02 : Edge graph := ⟨(0, 2), by decide⟩
/-- The edge between vertices `2` and `3`. -/
def e23 : Edge graph := ⟨(2, 3), by decide⟩

private theorem edge_cases (e : Edge graph) : e = e01 ∨ e = e12 ∨ e = e02 ∨ e = e23 := by
  revert e; decide

/-- Three bits as one physical label. -/
def bits (x y z : Fin 2) : Fin 8 := ⟨x + 2 * y + 4 * z, by omega⟩

private theorem bits_inj {x y z x' y' z' : Fin 2} :
    bits x y z = bits x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  simp only [bits, Fin.ext_iff]; omega

/-- The local relations. The switch `s` exchanges the two paths at the vertices `0` and `2`. -/
def rel (s : Bool) : Fin 4 → (Edge graph → Fin 2) → Fin 8 → Prop
  | 0, ζ, σ => σ = cond s (bits (ζ e02) (ζ e01) 0) (bits (ζ e01) (ζ e02) 0)
  | 1, ζ, σ => ζ e01 = ζ e12 ∧ σ = 0
  | 2, ζ, σ => σ = cond s (bits (ζ e02) (ζ e12) (ζ e23)) (bits (ζ e12) (ζ e02) (ζ e23))
  | 3, ζ, σ => σ = bits (ζ e23) 0 0

/-- The labels at a vertex, extended by zero to the other edges. -/
def extend (v : Fin 4) (η : IncidentEdge graph v → Fin 2) (e : Edge graph) : Fin 2 :=
  if h : e.val.1 = v ∨ e.val.2 = v then η ⟨e, h⟩ else 0

open scoped Classical in
/-- The tensor with the two paths unexchanged (`s = false`) or exchanged (`s = true`). -/
noncomputable abbrev tensor (s : Bool) : Tensor graph 8 where
  bondDim _ := 2
  component v η σ := if rel s v (extend v η) σ then 1 else 0

private theorem rel_extend (s : Bool) (v : Fin 4) (ζ : Edge graph → Fin 2) (σ : Fin 8) :
    rel s v (extend v fun ie ↦ ζ ie.val) σ ↔ rel s v ζ σ := by
  fin_cases v <;> simp [rel, extend, e01, e12, e02, e23]

open scoped Classical in
private theorem tensor_component (s : Bool) (v : Fin 4) (ζ : Edge graph → Fin 2) (σ : Fin 8) :
    (tensor s).component v (fun ie ↦ ζ ie.val) σ = if rel s v ζ σ then 1 else 0 :=
  if_congr (rel_extend s v ζ σ) rfl rfl

/-- Exchanging the labels of the two paths. -/
private def exchange (ζ : Edge graph → Fin 2) (e : Edge graph) : Fin 2 :=
  if e = e02 then ζ e01 else if e = e23 then ζ e23 else ζ e02

private theorem rel_exchange {s : Bool} {ζ : Edge graph → Fin 2} {σ : Fin 4 → Fin 8}
    (h : ∀ v, rel s v ζ (σ v)) : ∀ v, rel (!s) v (exchange ζ) (σ v) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have : exchange ζ e01 = ζ e02 ∧ exchange ζ e12 = ζ e02 ∧ exchange ζ e02 = ζ e01 ∧
      exchange ζ e23 = ζ e23 := by
    simp [exchange, e01, e02, e12, e23]
  intro v
  cases s <;> fin_cases v <;> simp_all [rel]

private theorem exchange_exchange {s : Bool} {ζ : Edge graph → Fin 2} {σ : Fin 4 → Fin 8}
    (h : ∀ v, rel s v ζ (σ v)) : exchange (exchange ζ) = ζ := by
  have h1 : ζ e01 = ζ e12 := (h 1).1
  funext e
  rcases edge_cases e with rfl | rfl | rfl | rfl <;>
    grind [exchange, e01, e02, e12, e23]

/-- The two tensors generate the same state. -/
theorem sameState : SameState (tensor false) (tensor true) := by
  classical
  have hstate (s : Bool) (σ : Fin 4 → Fin 8) : stateCoeff (tensor s) σ =
      ∑ ζ : Edge graph → Fin 2, if ∀ v, rel s v ζ (σ v) then 1 else 0 := by
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [Finset.prod_congr rfl fun v _ ↦ tensor_component s v ζ (σ v)]
    simp [Finset.prod_ite_zero]
  intro σ
  rw [hstate, hstate, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' exchange exchange ?_ ?_ ?_ ?_ fun _ _ ↦ rfl <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact fun ζ h ↦ rel_exchange h
  · exact fun ζ h ↦ rel_exchange h
  · exact fun ζ h ↦ exchange_exchange h
  · exact fun ζ h ↦ exchange_exchange h

/-- The physical labels read off from the labels of the bonds. -/
private def label (ζ : Edge graph → Fin 2) : Fin 4 → Fin 8
  | 0 => bits (ζ e01) (ζ e02) 0
  | 1 => 0
  | 2 => bits (ζ e12) (ζ e02) (ζ e23)
  | 3 => bits (ζ e23) 0 0

private theorem boundary_eq (R : Finset (Fin 4))
    (hR : R = {0} ∨ R = {2} ∨ R = {3} ∨ R = {0, 1} ∨ R = {1, 2})
    (ζ ζ' : Edge graph → Fin 2) (τ : Fin 4 → Fin 8) (h : ∀ w ∈ R, rel false w ζ (τ w))
    (h' : ∀ w ∈ R, rel false w ζ' (τ w)) (f : Edge graph)
    (hf : ManyBody.IsRegionBoundaryEdge (G := graph) R f) : ζ f = ζ' f := by
  rcases hR with rfl | rfl | rfl | rfl | rfl <;>
    rcases edge_cases f with rfl | rfl | rfl | rfl <;> first
    | exact absurd hf (by decide)
    | simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, rel,
        Bool.cond_false] at h h'
      grind [bits_inj]

private theorem injective_of (R : Finset (Fin 4))
    (hR : R = {0} ∨ R = {2} ∨ R = {3} ∨ R = {0, 1} ∨ R = {1, 2}) :
    RegionBlockedTensorInjective (G := graph) (tensor false) R := by
  refine regionBlockedTensorInjective_of_indicator _ (rel false) (tensor_component false)
    (fun _ ↦ two_pos) R (fun ζ ↦ ?_) (fun ζ ζ' τ ↦ boundary_eq R hR ζ ζ' τ)
  let ζ' : Edge graph → Fin 2 := fun e ↦
    if e = e01 ∧ R = {0, 1} then ζ e12 else if e = e12 ∧ R = {1, 2} then ζ e01 else ζ e
  refine ⟨ζ', label ζ', fun f hf ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hR with rfl | rfl | rfl | rfl | rfl <;>
      rcases edge_cases f with rfl | rfl | rfl | rfl <;> first
      | rfl
      | exact absurd hf (by decide)
  · rcases hR with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first
      | rfl
      | exact absurd hw (by decide)
      | exact ⟨rfl, rfl⟩

/-- The regions of the first tensor whose injectivity the blockings use. Each is a union of
the regions in `injective_of`. -/
private theorem injective_of_mem (R : Finset (Fin 4))
    (hR : R ∈ ({{0}, {2}, {3}, {0, 1}, {1, 2}, {0, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3},
      {1, 2, 3}} : Finset (Finset (Fin 4)))) :
    RegionBlockedTensorInjective (G := graph) (tensor false) R := by
  have hU {S T : Finset (Fin 4)} (hS : RegionBlockedTensorInjective (G := graph) (tensor false) S)
      (hT : RegionBlockedTensorInjective (G := graph) (tensor false) T) :
      RegionBlockedTensorInjective (G := graph) (tensor false) (S ∪ T) :=
    regionBlockedTensorInjective_union_overlap hS hT fun _ ↦ two_pos
  have h0 := injective_of {0} (by simp)
  have h2 := injective_of {2} (by simp)
  have h3 := injective_of {3} (by simp)
  have h01 := injective_of {0, 1} (by simp)
  have h12 := injective_of {1, 2} (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h0, h2, h3, h01, h12, hU h0 h3, hU h2 h3, hU h01 h2, hU h01 h3, hU h12 h3]

/-- The first block around an edge. -/
private def red (e : Edge graph) : Finset (Fin 4) :=
  if e = e12 then {0, 1} else if e = e23 then {2} else {0}

/-- The second block around an edge. -/
private def blue (e : Edge graph) : Finset (Fin 4) :=
  if e = e12 then {2} else if e = e23 then {3} else {1, 2}

/-- The remaining block around an edge. -/
private def rest (e : Edge graph) : Finset (Fin 4) := if e = e23 then {0, 1} else {3}

/-- The comparison region without the given vertex. -/
private def without : Fin 4 → Finset (Fin 4)
  | 0 => {3}
  | 1 => {0}
  | 2 => {3}
  | 3 => {0}

/-- The first tensor with its blockings around the edges and its one-site comparisons. -/
private noncomputable def blockings : NormalPEPSPairHypotheses (tensor false) (tensor false) where
  edgeBlocking := ⟨fun e ↦
    { red := red e
      blue := blue e
      complement := rest e
      left_mem_red := by revert e; decide
      right_mem_blue := by revert e; decide
      red_injective := by
        constructor <;> exact injective_of_mem _ (by revert e; decide)
      blue_injective := by
        constructor <;> exact injective_of_mem _ (by revert e; decide)
      complement_injective := by
        constructor <;> exact injective_of_mem _ (by revert e; decide)
      red_disjoint_blue := by revert e; decide
      red_disjoint_complement := by revert e; decide
      blue_disjoint_complement := by revert e; decide
      cover_univ := by revert e; decide }⟩
  oneSiteSeparation :=
    { withSite := fun v ↦ insert v (without v)
      withoutSite := without
      withSite_injective := fun v ↦ by
        constructor <;> exact injective_of_mem _ (by revert v; decide)
      withoutSite_injective := fun v ↦ by
        constructor <;> exact injective_of_mem _ (by revert v; decide)
      withSite_complement_injective := fun v ↦ by
        constructor <;> exact injective_of_mem _ (by revert v; decide)
      withoutSite_complement_injective := fun v ↦ by
        constructor <;> exact injective_of_mem _ (by revert v; decide)
      site_mem_withSite := by simp
      site_notMem_withoutSite := by decide
      agree_away := by intro v w hw; simp [hw] }
  bondDim_pos_left _ := two_pos
  bondDim_pos_right _ := two_pos

/-- At vertex `0` a gauge acts on the first tensor through the entries of its two matrices. -/
private theorem gaugeVertex_zero (X : Edge graph → GL (Fin 2) ℂ)
    (x y x' y' : Fin 2) :
    gaugeVertex (tensor false) X 0
        (fun ie ↦ if ie.val = e01 then x else y) (bits x' y' 0) =
      (X e01 : Matrix (Fin 2) (Fin 2) ℂ) x x' * (X e02 : Matrix (Fin 2) (Fin 2) ℂ) y y' := by
  classical
  have hne : (⟨e01, .inl rfl⟩ : IncidentEdge graph 0) ≠ ⟨e02, .inl rfl⟩ := by decide
  have huniv : (Finset.univ : Finset (IncidentEdge graph 0)) =
      {⟨e01, .inl rfl⟩, ⟨e02, .inl rfl⟩} := by decide
  unfold gaugeVertex
  rw [Finset.sum_eq_single (fun ie : IncidentEdge graph 0 ↦ if ie.val = e01 then x' else y')]
  · rw [huniv, Finset.prod_pair hne]
    simp [edgeGaugeAt, tensor, rel, extend, e01, e02]
  · intro η _ hη
    refine mul_eq_zero_of_right _ (ite_eq_right fun h ↦ hη ?_)
    simp only [rel, extend, e01, e02, Bool.cond_false, bits_inj] at h
    funext ie
    have : ie ∈ ({⟨e01, .inl rfl⟩, ⟨e02, .inl rfl⟩} : Finset (IncidentEdge graph 0)) :=
      huniv ▸ Finset.mem_univ ie
    rcases Finset.mem_insert.mp this with rfl | h'
    · simpa [e01] using h.1.symm
    · obtain rfl := Finset.mem_singleton.mp h'
      simpa [e01, e02] using h.2.1.symm
  · simp

/-- The two tensors are not related by a gauge on each edge. -/
theorem not_gaugeEquiv : ¬ GaugeEquiv (tensor false) (tensor true) := by
  classical
  rintro ⟨_, X, hX⟩
  change Edge graph → GL (Fin 2) ℂ at X
  have key (x y x' y' : Fin 2) :
      (X e01 : Matrix (Fin 2) (Fin 2) ℂ) x x' * (X e02 : Matrix (Fin 2) (Fin 2) ℂ) y y' =
        if x' = y ∧ y' = x then 1 else 0 := by
    rw [← gaugeVertex_zero, ← hX]
    have := tensor_component true 0 (fun e ↦ if e = e01 then x else y) (bits x' y' 0)
    refine this.trans (if_congr ?_ rfl rfl)
    simp [rel, bits_inj, e01, e02]
  have h1 := key 0 1 1 0
  have h2 := key 0 0 0 0
  have h3 := key 0 0 1 0
  simp only [and_self, ite_true, one_ne_zero, false_and, ite_false] at h1 h2 h3
  rcases mul_eq_zero.mp h3 with h | h
  · simp [h] at h1
  · simp [h] at h2

/-- **The edge must be the whole bond between the first two blocks.** On a connected graph
there are two tensors with all bond dimensions two that generate the same state, have common
blockings into three nonempty injective regions around every edge, and have common injective
regions with injective complements that differ in one given site, but are not related by a
gauge on each edge. The blocks around the edges `01` and `02` share both of these edges.

Compare arXiv:1804.04964, theorem labelled `normal`, lines 1576--1583 of
`Papers/1804.04964/paper_normal.tex`, and `fundamentalTheorem_normalPEPS`, where
`hsingle` excludes this. See `docs/paper-gaps/peps_normal_ft_section3_route.tex`. -/
theorem exists_connected_normalPEPS_sameState_not_gaugeEquiv :
    ∃ (A B : Tensor graph 8) (h : NormalPEPSPairHypotheses A B),
      graph.Connected ∧ (∀ e, A.bondDim e = 2) ∧
      (∀ e, (h.edgeBlocking.complement e).Nonempty) ∧
      SameState A B ∧ ¬ GaugeEquiv A B := by
  refine ⟨tensor false, tensor true,
    normalPairHypothesesOfSameStateOfBondDimEq _ _ blockings rfl sameState, ?_, fun _ ↦ rfl,
    fun e ↦ ?_, sameState, not_gaugeEquiv⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨2, fun v ↦ if h : v = 2 then h ▸ .rfl else
      SimpleGraph.Adj.reachable (by revert v; decide)⟩
  · change (rest e).Nonempty
    revert e; decide

end ParallelBond

end TNLean.PEPS
