/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Region.OpenRegionContraction
public import TNLean.PEPS.Examples.Cluster.HoneycombCluster
import TNLean.PEPS.Examples.Cluster.HoneycombPlaquette

/-!
# Graph-generic six-site hexagonal face of the graph-state PEPS

For any finite simple graph `G` and any six-site cycle `v : Fin 6 → V` in which each vertex `v i`
is adjacent exactly to its two cyclic neighbours `v (i - 1)`, `v (i + 1)` and one exterior vertex
`ext i ∉ R`, this module proves algebraically (without finite enumeration) that the open-region
coefficient matrix of `graphStatePEPS G` on `R = Finset.univ.image v` has column Gram matrix
`(2 : ℂ)⁻¹ ^ 6 • I`.

Consequently, both the open-region map `openRegionMap (graphStatePEPS G) R` and the
blocked-region tensor family `RegionBlockedTensorInjective (graphStatePEPS G) R` are injective.
These graph-generic results are instantiated on brick-wall honeycomb tori in
`HoneycombPlaquettePartition` and used to build the vertex-injective plaquette-blocked PEPS in
`HoneycombBlockedPEPS`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Section IV, lines 1445--1452
- `docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`
-/

@[expose] public section

open ManyBody (Edge IsRegionBoundaryEdge IsRegionIncidentEdge isRegionBoundaryEdge_touches)
open scoped BigOperators

namespace TNLean.PEPS

/-- A six-site hexagonal face inside a simple graph `G`: six distinct vertices arranged in a
cyclic hexagon, each adjacent to its two cyclic neighbours and one exterior vertex outside
the face. -/
structure HexFace {V : Type*} (G : SimpleGraph V) where
  /-- Counterclockwise enumeration of the six face vertices. -/
  vertex : Fin 6 → V
  /-- Exterior neighbour of each face vertex. -/
  exterior : Fin 6 → V
  /-- The six face vertices are pairwise distinct. -/
  vertex_injective : Function.Injective vertex
  /-- No exterior neighbour belongs to the face. -/
  exterior_ne_vertex : ∀ i j, exterior i ≠ vertex j
  /-- Each face vertex has exactly three neighbours: its two cyclic neighbours on the face
  and its exterior neighbour. -/
  adj_iff : ∀ (i : Fin 6) (w : V),
    G.Adj (vertex i) w ↔ w = vertex (i - 1) ∨ w = vertex (i + 1) ∨ w = exterior i

namespace HexFace

section Combinatorics

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable (F : HexFace G)

/-- The six-site vertex region of the hexagonal face. -/
def region : Finset V := Finset.univ.image F.vertex

/-- Membership in `F.region`. -/
theorem mem_region_iff (w : V) : w ∈ F.region ↔ ∃ i : Fin 6, F.vertex i = w := by
  simp [region]

/-- Every face vertex belongs to `F.region`. -/
theorem vertex_mem_region (i : Fin 6) : F.vertex i ∈ F.region :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private theorem exterior_notMem_region (i : Fin 6) : F.exterior i ∉ F.region := by
  rw [mem_region_iff]
  rintro ⟨j, hj⟩
  exact F.exterior_ne_vertex i j hj.symm

/-- The `i`-th internal edge of the face, joining `vertex i` to `vertex (i + 1)`. -/
def inner (i : Fin 6) : Edge G :=
  ManyBody.Edge.ofAdj ((F.adj_iff i (F.vertex (i + 1))).2 (Or.inr (Or.inl rfl)))

/-- The `i`-th boundary edge of the face, joining `vertex i` to `exterior i`. -/
def outer (i : Fin 6) : Edge G :=
  ManyBody.Edge.ofAdj ((F.adj_iff i (F.exterior i)).2 (Or.inr (Or.inr rfl)))

private theorem inner_endpoints (i : Fin 6) :
    ((F.inner i).val.1 = F.vertex i ∧ (F.inner i).val.2 = F.vertex (i + 1)) ∨
      ((F.inner i).val.1 = F.vertex (i + 1) ∧ (F.inner i).val.2 = F.vertex i) :=
  ManyBody.Edge.ofAdj_endpoints _

/-- Endpoints of the `i`-th boundary edge of `F`. -/
theorem outer_endpoints (i : Fin 6) :
    ((F.outer i).val.1 = F.vertex i ∧ (F.outer i).val.2 = F.exterior i) ∨
      ((F.outer i).val.1 = F.exterior i ∧ (F.outer i).val.2 = F.vertex i) :=
  ManyBody.Edge.ofAdj_endpoints _

/-- Both endpoints of an internal edge lie in `F.region`. -/
theorem inner_mem_region (i : Fin 6) :
    (F.inner i).val.1 ∈ F.region ∧ (F.inner i).val.2 ∈ F.region := by
  rcases F.inner_endpoints i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> exact ⟨F.vertex_mem_region _, F.vertex_mem_region _⟩

private theorem outer_isBoundary (i : Fin 6) : IsRegionBoundaryEdge F.region (F.outer i) := by
  rcases F.outer_endpoints i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1 ▸ F.vertex_mem_region i, h2 ▸ F.exterior_notMem_region i⟩
  · exact Or.inr ⟨h1 ▸ F.exterior_notMem_region i, h2 ▸ F.vertex_mem_region i⟩

private theorem inner_ne_outer (i j : Fin 6) : F.inner i ≠ F.outer j := by
  intro h
  have hi := F.inner_mem_region i
  have ho := F.outer_isBoundary j
  rw [← h] at ho
  rcases ho with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2 hi.2
  · exact h1 hi.1

/-- The six internal edges of `F` are pairwise distinct. -/
theorem inner_injective : Function.Injective F.inner := by
  intro i j h
  have hi := F.inner_endpoints i
  have hj := F.inner_endpoints j
  rw [h] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact F.vertex_injective (h1.symm.trans h3)
  · exfalso
    have heq1 : i = j + 1 := F.vertex_injective (h1.symm.trans h3)
    have heq2 : i + 1 = j := F.vertex_injective (h2.symm.trans h4)
    fin_cases j <;> simp_all
  · exfalso
    have heq1 : i + 1 = j := F.vertex_injective (h1.symm.trans h3)
    have heq2 : i = j + 1 := F.vertex_injective (h2.symm.trans h4)
    fin_cases j <;> simp_all
  · exact F.vertex_injective (h2.symm.trans h4)

private theorem outer_injective : Function.Injective F.outer := by
  intro i j h
  have hi := F.outer_endpoints i
  have hj := F.outer_endpoints j
  rw [h] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact F.vertex_injective (h1.symm.trans h3)
  · exact absurd (h3.symm.trans h1) (F.exterior_ne_vertex j i)
  · exact absurd (h1.symm.trans h3) (F.exterior_ne_vertex i j)
  · exact F.vertex_injective (h2.symm.trans h4)

/-- Every edge of `G` with both endpoints in `F.region` is one of `F.inner i`. -/
theorem eq_inner_of_internal (e : Edge G) (h1 : e.val.1 ∈ F.region) (h2 : e.val.2 ∈ F.region) :
    ∃ i : Fin 6, F.inner i = e := by
  obtain ⟨i, hi⟩ := (F.mem_region_iff _).1 h1
  obtain ⟨j, hj⟩ := (F.mem_region_iff _).1 h2
  have hadj : G.Adj (F.vertex i) (F.vertex j) := by rw [hi, hj]; exact e.property.2
  rcases (F.adj_iff i (F.vertex j)).1 hadj with hprev | hnext | hext
  · refine ⟨i - 1, ManyBody.Edge.ofAdj_eq_of_endpoints _ e (Or.inr ⟨?_, ?_⟩)⟩
    · rw [← hj, hprev]
    · rw [← hi]; simp
  · refine ⟨i, ManyBody.Edge.ofAdj_eq_of_endpoints _ e (Or.inl ⟨hi, ?_⟩)⟩
    rw [← hnext, hj]
  · exact absurd hext.symm (F.exterior_ne_vertex i j)

/-- Every boundary edge of `F.region` is one of `F.outer i`. -/
theorem eq_outer_of_boundary (e : Edge G) (hb : IsRegionBoundaryEdge F.region e) :
    ∃ i : Fin 6, F.outer i = e := by
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, hi⟩ := (F.mem_region_iff _).1 h1
    have hadj : G.Adj (F.vertex i) e.val.2 := by rw [hi]; exact e.property.2
    rcases (F.adj_iff i e.val.2).1 hadj with hprev | hnext | hext
    · exact absurd (hprev ▸ F.vertex_mem_region (i - 1)) h2
    · exact absurd (hnext ▸ F.vertex_mem_region (i + 1)) h2
    · exact ⟨i, ManyBody.Edge.ofAdj_eq_of_endpoints _ e (Or.inl ⟨hi, hext.symm⟩)⟩
  · obtain ⟨i, hi⟩ := (F.mem_region_iff _).1 h2
    have hadj : G.Adj (F.vertex i) e.val.1 := by rw [hi]; exact e.property.2.symm
    rcases (F.adj_iff i e.val.1).1 hadj with hprev | hnext | hext
    · exact absurd (hprev ▸ F.vertex_mem_region (i - 1)) h1
    · exact absurd (hnext ▸ F.vertex_mem_region (i + 1)) h1
    · exact ⟨i, ManyBody.Edge.ofAdj_eq_of_endpoints _ e (Or.inr ⟨hi, hext.symm⟩)⟩

/-- Bijection between `Fin 6` and the crossing boundary edges of `F.region`. -/
noncomputable def boundaryEquiv :
    Fin 6 ≃ {e : Edge G // IsRegionBoundaryEdge F.region e} :=
  Equiv.ofBijective (fun i => ⟨F.outer i, by exact F.outer_isBoundary i⟩)
    ⟨fun _ _ h => by exact F.outer_injective (congrArg Subtype.val h),
     fun ⟨e, hb⟩ => by
       obtain ⟨i, hi⟩ := F.eq_outer_of_boundary e hb
       exact ⟨i, Subtype.ext hi⟩⟩

/-- The six inner and the six outer bonds of a hexagonal face as bonds incident to it. -/
def incidentIndex : Fin 6 ⊕ Fin 6 → {e : Edge G // IsRegionIncidentEdge F.region e}
  | .inl i => ⟨F.inner i, Or.inl (F.inner_mem_region i).1⟩
  | .inr i => ⟨F.outer i, isRegionBoundaryEdge_touches _ (by exact F.outer_isBoundary i)⟩

/-- Bijection between `Fin 6 ⊕ Fin 6` and all edges incident to `F.region`. -/
noncomputable def incidentEquiv :
    Fin 6 ⊕ Fin 6 ≃ {e : Edge G // IsRegionIncidentEdge F.region e} :=
  Equiv.ofBijective F.incidentIndex ⟨by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (F.inner_injective (congrArg Subtype.val h))
    · exact absurd (congrArg Subtype.val h) (F.inner_ne_outer i j)
    · exact absurd (congrArg Subtype.val h).symm (F.inner_ne_outer j i)
    · exact congrArg Sum.inr (F.outer_injective (congrArg Subtype.val h)), by
    rintro ⟨e, he⟩
    by_cases h1 : e.val.1 ∈ F.region <;> by_cases h2 : e.val.2 ∈ F.region
    · obtain ⟨i, hi⟩ := F.eq_inner_of_internal e h1 h2
      exact ⟨.inl i, Subtype.ext hi⟩
    · obtain ⟨i, hi⟩ := F.eq_outer_of_boundary e (Or.inl ⟨h1, h2⟩)
      exact ⟨.inr i, Subtype.ext hi⟩
    · obtain ⟨i, hi⟩ := F.eq_outer_of_boundary e (Or.inr ⟨h1, h2⟩)
      exact ⟨.inr i, Subtype.ext hi⟩
    · rcases he with h | h
      · exact absurd h h1
      · exact absurd h h2⟩

/-- Bijection between `Fin 6` and the vertices of `F.region`. -/
noncomputable def rowEquiv : Fin 6 ≃ {w : V // w ∈ F.region} :=
  Equiv.ofBijective (fun i => ⟨F.vertex i, F.vertex_mem_region i⟩)
    ⟨fun _ _ h => F.vertex_injective (congrArg Subtype.val h),
     fun ⟨w, hw⟩ => by
       obtain ⟨i, hi⟩ := (F.mem_region_iff w).1 hw
       exact ⟨i, Subtype.ext hi⟩⟩

private theorem outer_incident (i : Fin 6) :
    (F.outer i).val.1 = F.vertex i ∨ (F.outer i).val.2 = F.vertex i := by
  rcases F.outer_endpoints i with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

private def rolePair :
    ((Fin 6 ⊕ Fin 6) ⊕ Fin 6) → ((w : {w : V // w ∈ F.region}) × IncidentEdge G w.val)
  | .inl (.inl i) =>
    ⟨⟨(F.inner i).val.1, (F.inner_mem_region i).1⟩, ⟨F.inner i, Or.inl rfl⟩⟩
  | .inl (.inr i) =>
    ⟨⟨(F.inner i).val.2, (F.inner_mem_region i).2⟩, ⟨F.inner i, Or.inr rfl⟩⟩
  | .inr i =>
    ⟨⟨F.vertex i, F.vertex_mem_region i⟩, ⟨F.outer i, F.outer_incident i⟩⟩

private theorem pair_ext {p q : (w : {w : V // w ∈ F.region}) × IncidentEdge G w.val}
    (hv : p.1.val = q.1.val) (he : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨⟨w₁, hw₁⟩, ⟨e₁, he₁⟩⟩
  rcases q with ⟨⟨w₂, hw₂⟩, ⟨e₂, he₂⟩⟩
  dsimp only at hv he
  subst hv; subst he; rfl

private noncomputable def roleEquiv :
    ((Fin 6 ⊕ Fin 6) ⊕ Fin 6) ≃ ((w : {w : V // w ∈ F.region}) × IncidentEdge G w.val) :=
  Equiv.ofBijective F.rolePair ⟨by
    intro r₁ r₂ h
    have hvtx : (F.rolePair r₁).1.val = (F.rolePair r₂).1.val := congrArg (fun p => p.1.val) h
    have hedge : (F.rolePair r₁).2.val = (F.rolePair r₂).2.val := congrArg (fun p => p.2.val) h
    rcases r₁ with (i | i) | i <;> rcases r₂ with (j | j) | j
    · exact congrArg (Sum.inl ∘ Sum.inl) (F.inner_injective hedge)
    · exfalso
      have hij : i = j := F.inner_injective hedge
      subst hij
      exact (F.inner i).property.1.ne hvtx
    · exact absurd hedge (F.inner_ne_outer i j)
    · exfalso
      have hij : i = j := F.inner_injective hedge
      subst hij
      exact (F.inner i).property.1.ne hvtx.symm
    · exact congrArg (Sum.inl ∘ Sum.inr) (F.inner_injective hedge)
    · exact absurd hedge (F.inner_ne_outer i j)
    · exact absurd hedge.symm (F.inner_ne_outer j i)
    · exact absurd hedge.symm (F.inner_ne_outer j i)
    · exact congrArg Sum.inr (F.outer_injective hedge), by
    rintro ⟨⟨w, hw⟩, ⟨e, he⟩⟩
    by_cases h1 : e.val.1 ∈ F.region <;> by_cases h2 : e.val.2 ∈ F.region
    · obtain ⟨i, hi⟩ := F.eq_inner_of_internal e h1 h2
      rcases he with he | he
      · exact ⟨.inl (.inl i), F.pair_ext (by simp [rolePair, hi, he]) (by simp [rolePair, hi])⟩
      · exact ⟨.inl (.inr i), F.pair_ext (by simp [rolePair, hi, he]) (by simp [rolePair, hi])⟩
    · obtain ⟨i, hi⟩ := F.eq_outer_of_boundary e (Or.inl ⟨h1, h2⟩)
      have hw_eq : F.vertex i = w := by
        rcases he with he | he
        · rcases F.outer_endpoints i with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [← ha, hi, he]
          · exfalso; rw [← hi, ha] at h1; exact F.exterior_notMem_region i h1
        · exact absurd (he ▸ hw) h2
      exact ⟨.inr i, F.pair_ext hw_eq hi⟩
    · obtain ⟨i, hi⟩ := F.eq_outer_of_boundary e (Or.inr ⟨h1, h2⟩)
      have hw_eq : F.vertex i = w := by
        rcases he with he | he
        · exact absurd (he ▸ hw) h1
        · rcases F.outer_endpoints i with ⟨_, hb⟩ | ⟨_, hb⟩
          · exfalso; rw [← hi, hb] at h2; exact F.exterior_notMem_region i h2
          · rw [← hb, hi, he]
      exact ⟨.inr i, F.pair_ext hw_eq hi⟩
    · rcases he with he | he
      · exact absurd (he ▸ hw) h1
      · exact absurd (he ▸ hw) h2⟩

private noncomputable def faceSpin (x : Fin 6 → Fin 2) (v : V) : Fin 2 :=
  if h : ∃ i, F.vertex i = v then x h.choose else 0

private theorem faceSpin_vertex (x : Fin 6 → Fin 2) (i : Fin 6) :
    F.faceSpin x (F.vertex i) = x i := by
  unfold faceSpin
  split
  next h => rw [F.vertex_injective h.choose_spec]
  next h => exact (h ⟨i, rfl⟩).elim

private theorem localGram (i : Fin 6) (b c : Fin 2) :
    ∑ s : Fin 2, star (graphStateLeg G (F.vertex i) (F.outer i) b s) *
      graphStateLeg G (F.vertex i) (F.outer i) c s = if b = c then 1 else 0 := by
  unfold graphStateLeg
  split
  · fin_cases b <;> fin_cases c <;>
      norm_num [Fin.sum_univ_two, hadamardEntry, Complex.invSqrtTwo_mul_self]
  · fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_two]

private theorem internalGram (a b : Fin 2) :
    star (hadamardEntry a b) * hadamardEntry a b = (2 : ℂ)⁻¹ := by
  fin_cases a <;> fin_cases b <;> norm_num [hadamardEntry, Complex.invSqrtTwo_mul_self]

private theorem contraction_columnGram (b c : Fin 6 → Fin 2) :
    ∑ x : Fin 6 → Fin 2,
      star (sixBondContraction G F.inner F.outer F.vertex (F.faceSpin x) b) *
        sixBondContraction G F.inner F.outer F.vertex (F.faceSpin x) c =
      (2 : ℂ)⁻¹ ^ 6 * (if b = c then 1 else 0) := by
  classical
  simp only [sixBondContraction_factor, F.faceSpin_vertex, map_mul,
    show ∀ z : ℂ, star z = (starRingEnd ℂ) z by intro z; rfl, map_prod]
  conv_lhs =>
    enter [2, x]
    rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring]
  simp only [← Finset.prod_mul_distrib,
    ← show ∀ z : ℂ, star z = (starRingEnd ℂ) z by intro z; rfl, internalGram,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i s =>
    star (graphStateLeg G (F.vertex i) (F.outer i) (b i) s) *
      graphStateLeg G (F.vertex i) (F.outer i) (c i) s)]
  simp_rw [F.localGram]
  by_cases h : b = c
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [ite_eq_right h, mul_zero]
    rw [Finset.prod_eq_zero (i := i) (f := fun j => if b j = c j then (1 : ℂ) else 0)
      (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

private noncomputable def rows : (Fin 6 → Fin 2) ≃ RegionPhysicalConfig (d := 2) F.region :=
  Equiv.arrowCongr F.rowEquiv (Equiv.refl _)

private theorem rows_apply (s : Fin 6 → Fin 2) (v : {w : V // w ∈ F.region}) :
    F.rows s v = F.faceSpin s v.val := by
  obtain ⟨i, rfl⟩ := F.rowEquiv.surjective v
  change s (F.rowEquiv.symm (F.rowEquiv i)) = F.faceSpin s (F.vertex i)
  rw [Equiv.symm_apply_apply, F.faceSpin_vertex]

end Combinatorics

section OpenRegion

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (F : HexFace G)

/-- Splitting incident bond configurations on `F.region` into internal and boundary bits. -/
noncomputable def configEquiv :
    RegionIncidentConfig (graphStatePEPS G) F.region ≃ (Fin 6 → Fin 2) × (Fin 6 → Fin 2) :=
  (Equiv.arrowCongr F.incidentEquiv.symm (Equiv.refl (Fin 2))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Reindexing `openRegionWeight` on a hexagonal face as a sum over its six internal bond bits. -/
theorem openRegionWeight_eq_sum_internal
    (b : RegionBoundaryConfig (graphStatePEPS G) F.region)
    (σ : RegionPhysicalConfig (d := 2) F.region) :
    openRegionWeight (graphStatePEPS G) F.region b σ =
      ∑ x : Fin 6 → Fin 2, regionIncidentWeight (graphStatePEPS G) F.region
        (F.configEquiv.symm (x, fun i => b (F.boundaryEquiv i))) σ := by
  classical
  unfold openRegionWeight
  rw [← F.configEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  let t : Fin 6 → Fin 2 := fun i => b (F.boundaryEquiv i)
  have readOuter (y : Fin 6 → Fin 2) (i : Fin 6) :
      regionIncidentBoundaryLabel _ _ (F.configEquiv.symm (x, y)) (F.boundaryEquiv i) = y i := by
    change Sum.elim x y (F.incidentEquiv.symm (F.incidentEquiv (.inr i))) = y i
    rw [Equiv.symm_apply_apply]
    rfl
  have h (y : Fin 6 → Fin 2) :
      regionIncidentBoundaryLabel _ _ (F.configEquiv.symm (x, y)) = b ↔ y = t := by
    constructor
    · intro he
      exact funext fun i => (readOuter y i).symm.trans (congrFun he (F.boundaryEquiv i))
    · rintro rfl
      funext e
      obtain ⟨i, rfl⟩ := F.boundaryEquiv.surjective e
      exact readOuter t i
  simp_rw [h]
  simp
  rfl

private theorem openRegionCoefficientMatrix_eq_sixBondContraction
    (s : Fin 6 → Fin 2) (b : RegionBoundaryConfig (graphStatePEPS G) F.region) :
    openRegionCoefficientMatrix (graphStatePEPS G) F.region (F.rows s) b =
      sixBondContraction G F.inner F.outer F.vertex (F.faceSpin s)
        (fun i => b (F.boundaryEquiv i)) := by
  classical
  rw [openRegionCoefficientMatrix, F.openRegionWeight_eq_sum_internal]
  unfold sixBondContraction
  refine Finset.sum_congr rfl fun x _ => ?_
  let t : Fin 6 → Fin 2 := fun i => b (F.boundaryEquiv i)
  have hreadIn (i : Fin 6) :
      F.configEquiv.symm (x, t) (F.incidentEquiv (.inl i)) = x i := by
    change Sum.elim x t (F.incidentEquiv.symm (F.incidentEquiv (.inl i))) = x i
    rw [Equiv.symm_apply_apply]
    rfl
  have hreadOut (i : Fin 6) :
      F.configEquiv.symm (x, t) (F.incidentEquiv (.inr i)) = t i := by
    change Sum.elim x t (F.incidentEquiv.symm (F.incidentEquiv (.inr i))) = t i
    rw [Equiv.symm_apply_apply]
    rfl
  let f (p : (w : {w : V // w ∈ F.region}) × IncidentEdge G w.val) : ℂ :=
    graphStateLeg G p.1.val p.2.val
      (F.configEquiv.symm (x, t) ⟨p.2.val, isRegionIncidentEdge_of_regionVertex _ p.1 p.2⟩)
      (F.faceSpin s p.1.val)
  have hw : regionIncidentWeight (graphStatePEPS G) F.region (F.configEquiv.symm (x, t))
      (F.rows s) = ∏ w, ∏ e, f ⟨w, e⟩ := by
    unfold regionIncidentWeight
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [graphStatePEPS_component, F.rows_apply]
    rfl
  rw [hw, ← Fintype.prod_sigma, ← F.roleEquiv.prod_comp f, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Finset.prod_mul_distrib]
  change ((∏ i, graphStateLeg G (F.inner i).val.1 (F.inner i)
        (F.configEquiv.symm (x, t) (F.incidentEquiv (.inl i))) (F.faceSpin s (F.inner i).val.1)) *
      (∏ i, graphStateLeg G (F.inner i).val.2 (F.inner i)
        (F.configEquiv.symm (x, t) (F.incidentEquiv (.inl i))) (F.faceSpin s (F.inner i).val.2))) *
      (∏ i, graphStateLeg G (F.vertex i) (F.outer i)
        (F.configEquiv.symm (x, t) (F.incidentEquiv (.inr i))) (F.faceSpin s (F.vertex i))) = _
  simp_rw [hreadIn, hreadOut]
  rfl

/-- **Column Gram matrix of any six-site hexagonal face of `graphStatePEPS G`.**
Its columns are pairwise orthogonal with squared norm `1 / 64`.
Source: arXiv:2011.12127, Section IV, line 1445;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem openRegionCoefficientMatrix_columnGram
    (b c : RegionBoundaryConfig (graphStatePEPS G) F.region) :
    ∑ s, star (openRegionCoefficientMatrix (graphStatePEPS G) F.region s b) *
      openRegionCoefficientMatrix (graphStatePEPS G) F.region s c =
      (2 : ℂ)⁻¹ ^ 6 * (if b = c then 1 else 0) := by
  classical
  rw [← F.rows.sum_comp]
  simp_rw [F.openRegionCoefficientMatrix_eq_sixBondContraction]
  refine (F.contraction_columnGram (fun i => b (F.boundaryEquiv i))
    (fun i => c (F.boundaryEquiv i))).trans ?_
  congr 2
  apply propext
  constructor
  · intro h
    funext e
    obtain ⟨i, rfl⟩ := F.boundaryEquiv.surjective e
    exact congrFun h i
  · rintro rfl
    rfl

/-- **Open-region injectivity of any six-site hexagonal face of `graphStatePEPS G`.**
Source: arXiv:2011.12127, Section IV, line 1445;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem openRegionMap_injective :
    Function.Injective (openRegionMap (graphStatePEPS G) F.region) := by
  classical
  intro x y h
  funext b
  have extract (z : RegionBoundaryConfig (graphStatePEPS G) F.region → ℂ) :
      ∑ s, star (openRegionCoefficientMatrix (graphStatePEPS G) F.region s b) *
        (openRegionMap (graphStatePEPS G) F.region z) s = z b * ((2 : ℂ)⁻¹ ^ 6) := by
    simp_rw [openRegionMap_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c, z c * (∑ s, star (openRegionCoefficientMatrix (graphStatePEPS G) F.region s b) *
          openRegionCoefficientMatrix (graphStatePEPS G) F.region s c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        change _ * (z c * openRegionCoefficientMatrix (graphStatePEPS G) F.region s c) = _
        ring
      _ = _ := by
        simp_rw [F.openRegionCoefficientMatrix_columnGram]
        simp
  have he := extract x
  rw [h, extract y] at he
  exact mul_right_cancel₀ (by norm_num : (2 : ℂ)⁻¹ ^ 6 ≠ 0) he.symm

/-- **Blocked-region tensor injectivity of any six-site hexagonal face of `graphStatePEPS G`.**
Since `graphStatePEPS G` has bond dimension `2 ≠ 0` on every edge, the spectator multiplicity
relating `regionBlockedWeight` to `openRegionWeight` is nonzero, so injectivity of
`openRegionMap` yields `RegionBlockedTensorInjective`. -/
theorem regionBlockedTensorInjective :
    RegionBlockedTensorInjective (graphStatePEPS G) F.region := by
  rw [RegionBlockedTensorInjective, Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (regionExteriorMultiplicity (graphStatePEPS G) F.region : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (regionExteriorMultiplicity_ne_zero _ _ fun _ => by simp [graphStatePEPS])
  have hmap : openRegionMap (graphStatePEPS G) F.region g =
      openRegionMap (graphStatePEPS G) F.region 0 := by
    funext σ
    rw [map_zero, Pi.zero_apply, openRegionMap_apply]
    have hgσ := congrFun hg σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      regionBlockedTensorFamily, regionBlockedWeight_eq_exterior_mul_openRegionWeight] at hgσ
    have hfact : (regionExteriorMultiplicity (graphStatePEPS G) F.region : ℂ) *
        ∑ μ, g μ * openRegionWeight (graphStatePEPS G) F.region μ σ = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun μ _ => by ring).trans hgσ
    exact (mul_eq_zero.mp hfact).resolve_left hmul
  exact fun i => congrFun (F.openRegionMap_injective hmap) i

end OpenRegion

end HexFace

end TNLean.PEPS
