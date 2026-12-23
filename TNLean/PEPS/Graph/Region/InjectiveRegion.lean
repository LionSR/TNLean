/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Sym2
import TNLean.PEPS.Graph.Region.EdgeMapSubgraph

/-!
# Region decompositions for PEPS injectivity arguments

The finite-region decomposition used in the proof that the union of two
injective PEPS regions is injective consists of four canonical parts.

For two regions \(A\) and \(B\), the source proof partitions the vertex set into
four parts:

* \(A \setminus B\),
* \(A \cap B\),
* \(B \setminus A\),
* \((A \cup B)^c\).

The elementary identities below are used in the tensor-level proof of the
injective-union lemma.

The file also records the incident and boundary edges of a region used by the
region contractions: an edge at a region vertex touches the region
(`isRegionIncidentEdge_of_regionVertex`), the boundary edges of a region and of its
complement coincide (`regionBoundaryEdgeComplEquiv`), a proper nonempty region of a
connected graph has a boundary edge (`nonempty_regionBoundaryEdge_of_connected`), and
the edges of an induced region graph are the internal edges of the region
(`inducedRegionEdgeEquiv`, with `orderedEdgeEquivEdgeSet` comparing ordered and
unordered edges).

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, Lemma lem:injective_union](https://arxiv.org/abs/1804.04964)
-/

namespace TNLean
namespace PEPS

variable {V : Type*} [DecidableEq V]

/-! ### Four-region decomposition for two finite regions -/

/-- An abstract predicate assigning injectivity to finite vertex regions.

This is the region-level injectivity hypothesis used in the normal PEPS
blocking argument of arXiv:1804.04964, Section 3.  It is distinct from
one-vertex injectivity, since the source proof applies injectivity to blocked
regions such as \(R\), \(S\), \(T\), and their complements.
Source: arXiv:1804.04964, Section 3, lines 1407--1545 of
`Papers/1804.04964/paper_normal.tex`. -/
structure RegionInjectivityData (V : Type*) where
  /-- The assertion that a finite vertex region is injective after blocking. -/
  IsInjective : Finset V → Prop

/-- The union-closure assertion for region injectivity.

This is the formal hypothesis supplied by the tensor-level
union-of-injective-regions lemma.  It is recorded separately so later
coordinate arguments may use the source lemma without repeating its proof.

Source: arXiv:1804.04964, Section 3, Lemma lem:injective_union, lines
1322--1404 of `Papers/1804.04964/paper_normal.tex`. -/
structure RegionInjectivityUnionClosure (κ : RegionInjectivityData V) : Prop where
  /-- The union of two injective finite vertex regions is injective. -/
  union_injective :
    ∀ {A B : Finset V}, κ.IsInjective A → κ.IsInjective B → κ.IsInjective (A ∪ B)

/-- A nonempty finite union of injective regions is injective under union closure.

This is the finite iteration of the source lemma used when the displayed
regions \(R\), \(S\), and \(T\) are described as unions of smaller injective
rectangles.

Source: arXiv:1804.04964, Section 3, Lemma lem:injective_union and the
examples following it, lines 1322--1430 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem RegionInjectivityUnionClosure.biUnion_injective
    {ι : Type*} {κ : RegionInjectivityData V} (hUnion : RegionInjectivityUnionClosure κ)
    {s : Finset ι} (hs : s.Nonempty) (R : ι → Finset V)
    (hR : ∀ i ∈ s, κ.IsInjective (R i)) :
    κ.IsInjective (s.biUnion R) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
      simpa using hR i (by simp)
  | cons i s hi _ ih =>
      rw [Finset.cons_eq_insert, Finset.biUnion_insert]
      exact hUnion.union_injective (hR i (by simp)) (ih fun j hj => hR j (by simp [hj]))

/-- A finite union of injective regions with at least one nonempty member is injective under
union closure, with the injectivity required only of the nonempty members.

This is the variant of the finite iteration of the source lemma used when a rectangular
cover lists pieces that may degenerate to the empty region (a band of zero width at the
torus seam): the empty pieces contribute nothing to the union and need no injectivity.

Source: arXiv:1804.04964, Section 3, Lemma lem:injective_union and the examples following
it, lines 1322--1430 of `Papers/1804.04964/paper_normal.tex`. -/
theorem RegionInjectivityUnionClosure.biUnion_injective_of_nonempty
    {ι : Type*} {κ : RegionInjectivityData V} (hUnion : RegionInjectivityUnionClosure κ)
    {s : Finset ι} (R : ι → Finset V)
    (hne : ∃ i ∈ s, (R i).Nonempty)
    (hR : ∀ i ∈ s, (R i).Nonempty → κ.IsInjective (R i)) :
    κ.IsInjective (s.biUnion R) := by
  classical
  have heq : s.biUnion R = (s.filter fun i => (R i).Nonempty).biUnion R := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨i, hi, hv⟩ => ⟨i, ⟨hi, ⟨v, hv⟩⟩, hv⟩, fun ⟨i, ⟨hi, _⟩, hv⟩ => ⟨i, hi, hv⟩⟩
  obtain ⟨i, hi, hne'⟩ := hne
  rw [heq]
  exact hUnion.biUnion_injective ⟨i, Finset.mem_filter.mpr ⟨hi, hne'⟩⟩ R fun j hj =>
    hR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2

/-- The part of the left region outside the right region. -/
def regionOnlyLeft (A B : Finset V) : Finset V :=
  A \ B

/-- The overlap of two regions. -/
def regionOverlap (A B : Finset V) : Finset V :=
  A ∩ B

/-- The part of the right region outside the left region. -/
def regionOnlyRight (A B : Finset V) : Finset V :=
  B \ A

/-- The complement of the union of two regions. -/
def regionOutsideUnion [Fintype V] (A B : Finset V) : Finset V :=
  Finset.univ \ (A ∪ B)

/-- The complement of a finite region in the ambient vertex set. -/
def regionComplement [Fintype V] (R : Finset V) : Finset V :=
  Finset.univ \ R

@[simp] theorem mem_regionOnlyLeft (A B : Finset V) (v : V) :
    v ∈ regionOnlyLeft A B ↔ v ∈ A ∧ v ∉ B := by
  simp [regionOnlyLeft]

@[simp] theorem mem_regionOverlap (A B : Finset V) (v : V) :
    v ∈ regionOverlap A B ↔ v ∈ A ∧ v ∈ B := by
  simp [regionOverlap]

@[simp] theorem mem_regionOnlyRight (A B : Finset V) (v : V) :
    v ∈ regionOnlyRight A B ↔ v ∈ B ∧ v ∉ A := by
  simp [regionOnlyRight]

@[simp] theorem mem_regionOutsideUnion [Fintype V] (A B : Finset V) (v : V) :
    v ∈ regionOutsideUnion A B ↔ v ∉ A ∧ v ∉ B := by
  simp [regionOutsideUnion, not_or]

@[simp] theorem mem_regionComplement [Fintype V] (R : Finset V) (v : V) :
    v ∈ regionComplement R ↔ v ∉ R := by
  simp [regionComplement]

/-- The four regions, indexed in the order
\(A\setminus B\), \(A\cap B\), \(B\setminus A\), \((A\cup B)^c\). -/
def regionUnionPart [Fintype V] (A B : Finset V) (i : Fin 4) : Finset V :=
  if i = 0 then
    regionOnlyLeft A B
  else if i = 1 then
    regionOverlap A B
  else if i = 2 then
    regionOnlyRight A B
  else
    regionOutsideUnion A B

@[simp] theorem regionUnionPart_zero [Fintype V] (A B : Finset V) :
    regionUnionPart A B 0 = regionOnlyLeft A B := by
  simp [regionUnionPart]

@[simp] theorem regionUnionPart_one [Fintype V] (A B : Finset V) :
    regionUnionPart A B 1 = regionOverlap A B := by
  simp [regionUnionPart]

@[simp] theorem regionUnionPart_two [Fintype V] (A B : Finset V) :
    regionUnionPart A B 2 = regionOnlyRight A B := by
  simp [regionUnionPart]

@[simp] theorem regionUnionPart_three [Fintype V] (A B : Finset V) :
    regionUnionPart A B 3 = regionOutsideUnion A B := by
  simp [regionUnionPart, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]

/-- Each vertex belongs to exactly one indexed part of the four-region
decomposition.

Source: arXiv:1804.04964, Section 3, Lemma lem:injective_union, lines
1322--1404: the proof blocks the tensor network into the four disjoint
regions `A \ B`, `A ∩ B`, `B \ A`, and `(A ∪ B)ᶜ`. -/
theorem regionUnionPart_exists_unique [Fintype V] (A B : Finset V) (v : V) :
    ∃! i : Fin 4, v ∈ regionUnionPart A B i := by
  by_cases hvA : v ∈ A
  · by_cases hvB : v ∈ B
    · refine ⟨1, by simp [hvA, hvB], ?_⟩
      intro j hj
      fin_cases j <;> simp [hvA, hvB] at hj ⊢
    · refine ⟨0, by simp [hvA, hvB], ?_⟩
      intro j hj
      fin_cases j <;> simp [hvA, hvB] at hj ⊢
  · by_cases hvB : v ∈ B
    · refine ⟨2, by simp [hvA, hvB], ?_⟩
      intro j hj
      fin_cases j <;> simp [hvA, hvB] at hj ⊢
    · refine ⟨3, by simp [hvA, hvB], ?_⟩
      intro j hj
      fin_cases j <;> simp [hvA, hvB] at hj ⊢

/-! ### Incident and boundary edges of a region -/

section RegionEdges

open ManyBody (Edge)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- An edge attached to a vertex of the region touches that region. -/
theorem isRegionIncidentEdge_of_regionVertex (R : Finset V) (w : {w : V // w ∈ R})
    (e : IncidentEdge Γ w.val) : ManyBody.IsRegionIncidentEdge R e.val := by
  rcases e.property with h | h
  · exact Or.inl (by rw [h]; exact w.property)
  · exact Or.inr (by rw [h]; exact w.property)

end RegionEdges

section RegionComplementEdges

open ManyBody (Edge)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Boundary edges of a region and its complement

An edge crosses the boundary of `R` precisely when it crosses the boundary of the
set complement `univ \ R`: in both cases exactly one endpoint lies in `R`. This
symmetry lets the complement block reuse the boundary bonds of `R`. -/

omit [DecidableRel G.Adj] in
/-- An edge crosses the boundary of `R` exactly when it crosses the boundary of
the set complement `univ \ R`. -/
theorem isRegionBoundaryEdge_compl_iff (R : Finset V) (f : Edge G) :
    ManyBody.IsRegionBoundaryEdge (G := G) (Finset.univ \ R) f ↔
      ManyBody.IsRegionBoundaryEdge (G := G) R f := by
  simp only [ManyBody.IsRegionBoundaryEdge, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- A boundary edge of `R`, reread as a boundary edge of the complement
`univ \ R`. -/
def regionBoundaryEdgeToCompl (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}) :
    {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) (Finset.univ \ R) f} :=
  ⟨f.val, (isRegionBoundaryEdge_compl_iff (G := G) R f.val).mpr f.property⟩

/-- The boundary edges of `R` and of its complement `univ \ R` are the same
edges. -/
def regionBoundaryEdgeComplEquiv (R : Finset V) :
    {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f} ≃
      {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) (Finset.univ \ R) f} :=
  Equiv.subtypeEquivRight (fun f => (isRegionBoundaryEdge_compl_iff (G := G) R f).symm)

omit [DecidableRel G.Adj] in
@[simp] theorem regionBoundaryEdgeComplEquiv_symm_apply_coe (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) (Finset.univ \ R) f}) :
    (((regionBoundaryEdgeComplEquiv (G := G) R).symm f) : Edge G) = f.val := rfl

end RegionComplementEdges

section ConnectedBoundary

open ManyBody (Edge)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Boundary edges of a proper region on a connected graph

A region that is neither empty nor the full vertex set has a boundary edge on a
connected graph: a walk from a vertex inside the region to a vertex outside it
crosses the boundary at some step. -/

omit [DecidableRel G.Adj] in
/-- On a connected graph, a nonempty region different from the full vertex set
has a boundary edge.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1571 of
`Papers/1804.04964/paper_normal.tex` (the comparison regions are compared
through their boundary bonds, which exist because the lattice is connected). -/
theorem nonempty_regionBoundaryEdge_of_connected (hconn : G.Connected)
    {R : Finset V} (hR : R.Nonempty) (hRtop : R ≠ Finset.univ) :
    Nonempty {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f} := by
  classical
  obtain ⟨u, hu⟩ := hR
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ R := by
    by_contra hall
    push Not at hall
    exact hRtop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨p⟩ := hconn.preconnected u w
  obtain ⟨dart, -, hd1, hd2⟩ :=
    p.exists_boundary_dart (↑R : Set V) (by simpa using hu) (by simpa using hw)
  have hd1' : dart.fst ∈ R := by simpa using hd1
  have hd2' : dart.snd ∉ R := by simpa using hd2
  rcases ManyBody.Edge.ofAdj_endpoints dart.adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨ManyBody.Edge.ofAdj dart.adj, Or.inl ⟨h1.symm ▸ hd1', h2.symm ▸ hd2'⟩⟩⟩
  · exact ⟨⟨ManyBody.Edge.ofAdj dart.adj, Or.inr ⟨h1.symm ▸ hd2', h2.symm ▸ hd1'⟩⟩⟩

end ConnectedBoundary

/-! ### Ordered edges, unordered edges and induced regions -/

section InducedEdges

open ManyBody (Edge)

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}

private theorem adj_inf_sup_of_mem_edgeSet (e : Sym2 V) (he : e ∈ Γ.edgeSet) :
    Γ.Adj e.inf e.sup := by
  cases e using Sym2.ind with
  | _ u v =>
    change Γ.Adj u v at he
    rcases le_total u v with h | h
    · simpa [h] using he
    · simpa [h] using he.symm

/-- Ordered endpoint pairs and Mathlib's unordered graph edges describe the
same edges. The inverse sorts the two endpoints. -/
def orderedEdgeEquivEdgeSet : Edge Γ ≃ Γ.edgeSet where
  toFun e := ⟨s(e.val.1, e.val.2), e.property.2⟩
  invFun e := ⟨(e.val.inf, e.val.sup),
    lt_of_le_of_ne (Sym2.inf_le_sup e.val)
      (Γ.ne_of_adj (adj_inf_sup_of_mem_edgeSet e.val e.property)),
    adj_inf_sup_of_mem_edgeSet e.val e.property⟩
  left_inv e := by
    apply Subtype.ext
    simp [e.property.1.le]
  right_inv e := Subtype.ext (Sym2.sortEquiv.left_inv e.val)

/-- An edge of the induced region graph is exactly an edge of the ambient
graph with both endpoints in the region. -/
def inducedRegionEdgeEquiv (R : Finset V) :
    Edge (Γ.induce (R : Set V)) ≃ {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R} where
  toFun e := ⟨⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩, e.val.1.property,
    e.val.2.property⟩
  invFun e := ⟨(⟨e.val.val.1, e.property.1⟩, ⟨e.val.val.2, e.property.2⟩), e.val.property.1,
    e.val.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end InducedEdges

/-! ### First crossing of a walk into a region -/

/-- A walk from outside a region into it reaches, inside the complement, a vertex adjacent to the
region. -/
theorem walk_reaches_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (R : Finset V) {u v : V} (p : Γ.Walk u v)
    (hu : u ∉ R) (hv : v ∈ R) :
    ∃ w : {v // v ∈ Finset.univ \ R},
      (Γ.induce ((Finset.univ \ R : Finset V) : Set V)).Reachable
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩ w ∧
      ∃ r : {v // v ∈ R}, Γ.Adj r.val w.val := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u z v h p ih =>
    by_cases hz : z ∈ R
    · exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩,
        .rfl, ⟨⟨z, hz⟩, h.symm⟩⟩
    · obtain ⟨w, hw, r, hr⟩ := ih hz hv
      exact ⟨w, (SimpleGraph.Adj.reachable (G := Γ.induce
        ((Finset.univ \ R : Finset V) : Set V))
          (u := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩)
          (v := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩) h).trans hw,
        r, hr⟩

end PEPS
end TNLean
