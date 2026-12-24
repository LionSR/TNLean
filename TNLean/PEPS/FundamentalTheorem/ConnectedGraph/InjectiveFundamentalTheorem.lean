/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.NormalBondDimension
public import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction
import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.NormalGeneralFundamentalTheorem
public import TNLean.PEPS.Injectivity.Region.RegionKernelDescent

/-!
# Fundamental Theorem for injective PEPS

This file proves the PEPS Fundamental Theorem (arXiv:1804.04964, Section 3, Theorem 2) as a
case of the theorem for normal PEPS.

If every vertex tensor is injective and every virtual bond space is nonzero, then every region
is injective (`regionBlockedTensorInjective_of_isVertexInjective`). So the blocking around an
edge `e = (u, v)` can be taken to be `{u}`, `{v}` and the remaining vertices, and `e` is the
only edge between the first two blocks because the graph is simple. The comparison regions at a
site `v` can be taken to be `{v}` and the empty region.

**Local fix (positive virtual spaces):** The paper's virtual bond spaces have positive
dimension, whereas `Tensor.bondDim` can take the value zero. `Tensor.IsInjective` carries the
convention, documented in `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Two injective PEPS satisfy the blocking hypotheses of the normal Fundamental Theorem: the
blocks around an edge are its two endpoints and the remaining vertices, and the comparison
regions at a site are the site and the empty region.

Source: arXiv:1804.04964, Section 3, lines 981--1009 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def Tensor.IsInjective.normalPairHypotheses {A B : Tensor G d}
    (hA : A.IsInjective) (hB : B.IsInjective) : NormalPEPSPairHypotheses A B :=
  have h (R : Finset V) : RegionBlockedTensorInjective A R ∧ RegionBlockedTensorInjective B R :=
    ⟨regionBlockedTensorInjective_of_isVertexInjective A R hA.isVertexInjective hA.bondDim_pos,
      regionBlockedTensorInjective_of_isVertexInjective B R hB.isVertexInjective hB.bondDim_pos⟩
  { edgeBlocking := .ofBlockingData fun e =>
      { red := {e.val.1}
        blue := {e.val.2}
        complement := Finset.univ \ ({e.val.1} ∪ {e.val.2})
        left_mem_red := Finset.mem_singleton_self _
        right_mem_blue := Finset.mem_singleton_self _
        red_injective := h _
        blue_injective := h _
        complement_injective := h _
        red_disjoint_blue := Finset.disjoint_singleton.mpr e.prop.1.ne
        red_disjoint_complement :=
          Finset.disjoint_sdiff.mono_left Finset.subset_union_left
        blue_disjoint_complement :=
          Finset.disjoint_sdiff.mono_left Finset.subset_union_right
        cover_univ := Finset.union_sdiff_of_subset (Finset.subset_univ _) }
    oneSiteSeparation :=
      { withSite := fun v => {v}
        withoutSite := fun _ => ∅
        withSite_injective := fun _ => h _
        withoutSite_injective := fun _ => h _
        withSite_complement_injective := fun _ => h _
        withoutSite_complement_injective := fun _ => h _
        site_mem_withSite := Finset.mem_singleton_self
        site_notMem_withoutSite := fun _ => Finset.notMem_empty _
        agree_away := fun v w hw => by simp [hw] }
    bondDim_pos_left := hA.bondDim_pos
    bondDim_pos_right := hB.bondDim_pos }

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a simple graph the edge `(u, v)` is the only edge between `{u}` and `{v}`. -/
theorem isRegionBoundaryEdge_endpoints_iff (e g : Edge G) :
    (ManyBody.IsRegionBoundaryEdge (G := G) {e.val.1} g ∧
      ManyBody.IsRegionBoundaryEdge (G := G) {e.val.2} g) ↔ g = e := by
  simp only [ManyBody.IsRegionBoundaryEdge, Finset.mem_singleton]
  have he := e.prop.1
  have hg := g.prop.1
  constructor
  · intro h
    have hcases : g.val.1 = e.val.1 ∧ g.val.2 = e.val.2 ∨
        g.val.1 = e.val.2 ∧ g.val.2 = e.val.1 := by
      have := he.ne
      grind
    rcases hcases with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · exact absurd hg (by rw [h.1, h.2]; exact he.not_gt)
  · rintro rfl
    exact ⟨Or.inl ⟨rfl, he.ne'⟩, Or.inr ⟨he.ne, rfl⟩⟩

/-- Injective PEPS tensors with the same state have the same bond dimension on
every edge.

The graph need not be connected.

Source: arXiv:1804.04964, the virtual-operation algebra isomorphism at lines
279--282 and 571--582, and Theorem 2 at lines 1207--1210 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem bondDim_eq_of_isInjective_sameState (A B : Tensor G d)
    (hA : A.IsInjective) (hB : B.IsInjective) (hAB : SameState A B) :
    A.bondDim = B.bondDim := by
  exact bondDim_eq_of_normalBlocking A B (hA.normalPairHypotheses hB)
    isRegionBoundaryEdge_endpoints_iff hAB

/-- **Fundamental Theorem for injective PEPS** (arXiv:1804.04964, Theorem 2).

For PEPS tensors on a finite simple graph, if `A` and `B` are injective and have
the same state coefficients, then there are invertible edge matrices `X_e` such
that, at every vertex, `B_v` is obtained from `A_v` by the oriented endpoint
action of the matrices `X_e` on the incident virtual legs. Injectivity
(`Tensor.IsInjective`) includes the source's convention that virtual bond spaces
are nonzero.

**Connectivity hypothesis (faithfulness fix).** Without `G.Connected` the
theorem is also false: on the empty graph on two vertices the products of the
vertex scalars agree, so `SameState` holds, yet no edge gauge can relate the two
tensors. The refutation is machine-checked as
`fundamentalTheoremPEPS_false_without_connectivity` in the module
`TNLean.PEPS.GaugeConsistencyConnectivityCounterexample`.
The source's injective PEPS are implicitly connected
(`Papers/1804.04964/paper_normal.tex:1207`), so the scalar-absorption step is
valid only on a single component. Documented in
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`.

It is the normal Fundamental Theorem at the blocking of `normalPairHypotheses`. -/
theorem fundamentalTheorem_PEPS (A B : Tensor G d)
    (hA : A.IsInjective) (hB : B.IsInjective)
    (hAB : SameState A B) (hconn : G.Connected) :
    GaugeEquiv A B := by
  exact fundamentalTheorem_normalPEPS A B (hA.normalPairHypotheses hB)
    isRegionBoundaryEdge_endpoints_iff hAB hconn

end PEPS
end TNLean
