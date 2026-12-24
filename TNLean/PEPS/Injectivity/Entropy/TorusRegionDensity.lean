/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Cell.TorusRegionRealization
public import TNLean.PEPS.Injectivity.Boundary.PureCutLocalEquivalence
public import TNLean.PEPS.Injectivity.Entropy.TorusStripDensity
import TNLean.PEPS.Graph.Torus.TorusRectangleConnectivity
import TNLean.PEPS.Injectivity.Entropy.TorusSimplyConnectedPhysicalDensity

/-!
# Entropy and local equivalence on simply connected regions of every torus

A simply connected set of cells contains no complete row and no complete column of the torus. A
torus with a period equal to one therefore has no nonempty simply connected region, and for a
period equal to two a contiguous simply connected region is a segment of one column or row. The
entropy statement for such segments and the one for periods at least three together cover all
tori. The boundary bonds are the labelled bonds of the lattice: for period two, parallel bonds are
counted separately.

Source: SCP10, arXiv:1001.3807, Theorems 6.7 and 6.9 and Corollary 6.8
(`Papers/1001.3807/paper_v3.tex`, lines 1931–2072).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped Matrix ComplexOrder BigOperators

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]

local notation "X" => TorusVertex width height

/-- A simply connected set of cells contains no complete row. -/
theorem exists_notMem_row_of_isSimplyConnected (R : Finset X)
    (hSC : IsSimplyConnected (torusRegionRealization R)) (r : ZMod height) :
    ∃ c : ZMod width, (c, r) ∉ R := by
  by_contra! hfull
  obtain ⟨L, -, hL, -⟩ := exists_isTorusRegionIntegerLift_of_isSimplyConnected R hSC
    ⟨(0, r), hfull 0⟩
  have hsum : ∑ i : ZMod width, (L ⟨(i + 1, r), hfull _⟩).1 =
      ∑ i : ZMod width, ((L ⟨(i, r), hfull i⟩).1 + 1) :=
    Finset.sum_congr rfl fun i _ => congrArg Prod.fst (hL ⟨(i, r), hfull i⟩ (hfull (i + 1)))
  replace hsum := (Equiv.sum_comp (Equiv.addRight (1 : ZMod width))
    (fun i => (L ⟨(i, r), hfull i⟩).1)).symm.trans hsum
  rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one, left_eq_add] at hsum
  exact NeZero.ne width (Nat.cast_eq_zero.mp hsum)

/-- A simply connected set of cells contains no complete column. -/
theorem exists_notMem_column_of_isSimplyConnected (R : Finset X)
    (hSC : IsSimplyConnected (torusRegionRealization R)) (c : ZMod width) :
    ∃ r : ZMod height, (c, r) ∉ R := by
  by_contra! hfull
  obtain ⟨L, -, -, hL⟩ := exists_isTorusRegionIntegerLift_of_isSimplyConnected R hSC
    ⟨(c, 0), hfull 0⟩
  have hsum : ∑ j : ZMod height, (L ⟨(c, j + 1), hfull _⟩).2 =
      ∑ j : ZMod height, ((L ⟨(c, j), hfull j⟩).2 + 1) :=
    Finset.sum_congr rfl fun j _ => congrArg Prod.snd (hL ⟨(c, j), hfull j⟩ (hfull (j + 1)))
  replace hsum := (Equiv.sum_comp (Equiv.addRight (1 : ZMod height))
    (fun j => (L ⟨(c, j), hfull j⟩).2)).symm.trans hsum
  rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one, left_eq_add] at hsum
  exact NeZero.ne height (Nat.cast_eq_zero.mp hsum)

/-- A torus with a nonempty simply connected region has both periods at least two. -/
theorem one_lt_periods_of_isSimplyConnected (R : Finset X) (hR : R.Nonempty)
    (hSC : IsSimplyConnected (torusRegionRealization R)) : 1 < width ∧ 1 < height := by
  obtain ⟨⟨c, r⟩, hv⟩ := hR
  constructor
  · by_contra hw
    obtain rfl : width = 1 := by have := NeZero.pos width; omega
    obtain ⟨c', hc'⟩ := exists_notMem_row_of_isSimplyConnected R hSC r
    exact hc' (Subsingleton.elim c c' ▸ hv)
  · by_contra hh
    obtain rfl : height = 1 := by have := NeZero.pos height; omega
    obtain ⟨r', hr'⟩ := exists_notMem_column_of_isSimplyConnected R hSC c
    exact hr' (Subsingleton.elim r r' ▸ hv)

section

variable [Fact (1 < width)] [Fact (1 < height)]

local notation "Γₜ" => torusGraph width height

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private theorem eq_or_eq_add_one_of_two (i j : ZMod 2) : j = i ∨ j = i + 1 := by
  revert i j
  decide

private theorem const_of_connected {α : Type*} (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected) (f : X → α)
    (hf : ∀ v ∈ R, ∀ w ∈ R, (Γₜ).Adj v w → f v = f w) {v w : X} (hv : v ∈ R) (hw : w ∈ R) :
    f v = f w := by
  obtain ⟨p⟩ := hR.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have key : ∀ {x y : (R : Set X)}, ((Γₜ).induce (R : Set X)).Walk x y → f x.val = f y.val := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih => exact (hf _ x.property _ y.property hxy).trans ih
  exact key p

/-- On a torus of width two, a contiguous simply connected region lies in one column and misses a
site of that column. -/
theorem exists_column_of_isSimplyConnected_of_width_eq_two (hw : width = 2) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) :
    ∃ c r, (∀ v ∈ R, v.1 = c) ∧ (c, r) ∉ R := by
  subst hw
  obtain ⟨⟨o, ho⟩⟩ := hR.nonempty
  have hstep (i : ZMod 2) (j : ZMod height) (h1 : (i, j) ∈ R) (h2 : (i + 1, j) ∈ R) : False := by
    obtain ⟨c, hc⟩ := exists_notMem_row_of_isSimplyConnected R hSC j
    obtain rfl | rfl := eq_or_eq_add_one_of_two i c
    · exact hc h1
    · exact hc h2
  obtain ⟨r, hr⟩ := exists_notMem_column_of_isSimplyConnected R hSC o.1
  refine ⟨o.1, r, fun v hv => const_of_connected R hR Prod.fst ?_ hv ho, hr⟩
  rintro ⟨v1, v2⟩ hv ⟨w1, w2⟩ hw hadj
  have hadj : torusHorizontalNeighbor (v1, v2) (w1, w2) ∨
    torusVerticalNeighbor (v1, v2) (w1, w2) := hadj
  obtain ⟨h2, h1 | h1⟩ | ⟨h1, -⟩ := hadj
  · simp only at h1 h2
    subst h1 h2
    exact (hstep _ _ hv hw).elim
  · simp only at h1 h2
    subst h1 h2
    exact (hstep _ _ hw hv).elim
  · exact h1

/-- On a torus of height two, a contiguous simply connected region lies in one row and misses a
site of that row. -/
theorem exists_row_of_isSimplyConnected_of_height_eq_two (hh : height = 2) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) :
    ∃ c r, (∀ v ∈ R, v.2 = r) ∧ (c, r) ∉ R := by
  subst hh
  obtain ⟨⟨o, ho⟩⟩ := hR.nonempty
  have hstep (i : ZMod width) (j : ZMod 2) (h1 : (i, j) ∈ R) (h2 : (i, j + 1) ∈ R) : False := by
    obtain ⟨r, hr⟩ := exists_notMem_column_of_isSimplyConnected R hSC i
    obtain rfl | rfl := eq_or_eq_add_one_of_two j r
    · exact hr h1
    · exact hr h2
  obtain ⟨c, hc⟩ := exists_notMem_row_of_isSimplyConnected R hSC o.2
  refine ⟨c, o.2, fun v hv => const_of_connected R hR Prod.snd ?_ hv ho, hc⟩
  rintro ⟨v1, v2⟩ hv ⟨w1, w2⟩ hw hadj
  have hadj : torusHorizontalNeighbor (v1, v2) (w1, w2) ∨
    torusVerticalNeighbor (v1, v2) (w1, w2) := hadj
  obtain ⟨h2, -⟩ | ⟨h1, h2 | h2⟩ := hadj
  · exact h2
  · simp only at h1 h2
    subst h1 h2
    exact (hstep _ _ hv hw).elim
  · simp only at h1 h2
    subst h1 h2
    exact (hstep _ _ hw hv).elim

/-- For periods at least three the crossing labelled bonds are the boundary edges of the simple
torus graph. -/
theorem card_torusCrossingBond [Fact (2 < width)] [Fact (2 < height)] (R : Finset X) :
    Fintype.card (TorusCrossingBond R) =
      Fintype.card {f : Edge Γₜ // ManyBody.IsRegionBoundaryEdge R f} := by
  let E : TorusLabelledBond width height ≃ Edge Γₜ :=
    ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum X)).trans torusEdgeEquiv
  refine Fintype.card_congr (E.subtypeEquiv fun e => ?_)
  have key {v w : X} (h : (Γₜ).Adj v w) :
      ManyBody.IsRegionBoundaryEdge R (Edge.ofAdj h) ↔ ¬(v ∈ R ↔ w ∈ R) := by
    unfold ManyBody.IsRegionBoundaryEdge
    rcases Edge.ofAdj_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
  obtain ⟨v, b⟩ := e
  cases b
  · exact (key (torusGraph_adj_right v.1 v.2)).symm
  · refine Iff.trans ?_ (key (torusGraph_adj_up v.1 v.2)).symm
    exact not_congr Iff.comm

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **Topological entropy on every torus.** On a torus with periods at least two let `R` be a
contiguous region whose closed cells have a simply connected union, and let `b` be the number of
bonds crossing its boundary, parallel bonds counted separately. All nonzero superpositions of
commuting closures of a `G`-isometric tensor have the same normalized reduced density on `R`. Its
rank is `|G| ^ (b - 1)`, its spectrum is flat, and its von Neumann entropy and all its Rényi
entropies of finite order `α ≥ 0` are `(b - 1) * log |G|`. A torus with a period equal to one has
no such region, by `one_lt_periods_of_isSimplyConnected`.
Source: SCP10, Theorem 6.9, lines 1931–1990 and 2027–2072. -/
theorem IsGIsometric.exists_torusRegion_common_density {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) :
    let b := Fintype.card (TorusCrossingBond R)
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ∀ {I : Type*} [Fintype I] (pairs : I → G × G)
        (_hcomm : ∀ i, Commute (pairs i).1 (pairs i).2) (μ : I → ℂ),
        let M := torusClosureSumCut a pairs μ R
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ ∧
          ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
          ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
          ∃ hρ : ρ.IsHermitian,
            vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
              ∀ α : ℝ, 0 ≤ α →
                renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) := by
  intro b
  by_cases hw : width = 2
  · obtain ⟨c, r, hcol, hr⟩ := exists_column_of_isSimplyConnected_of_width_eq_two hw R hR hSC
    obtain ⟨ρ, h1, h2, h3, h4, h5, h⟩ := ha.exists_common_density_of_column R hR c r hcol hr
    refine ⟨ρ, fun pairs _ μ hM => ?_⟩
    exact ⟨(h pairs μ hM).1, (h pairs μ hM).2, h1, h2, h3, h4, h5⟩
  by_cases hh : height = 2
  · obtain ⟨c, r, hrow, hc⟩ := exists_row_of_isSimplyConnected_of_height_eq_two hh R hR hSC
    obtain ⟨ρ, h1, h2, h3, h4, h5, h⟩ := ha.exists_common_density_of_row R hR c r hrow hc
    refine ⟨ρ, fun pairs _ μ hM => ?_⟩
    exact ⟨(h pairs μ hM).1, (h pairs μ hM).2, h1, h2, h3, h4, h5⟩
  have : Fact (2 < width) := ⟨by have := Fact.out (p := 1 < width); omega⟩
  have : Fact (2 < height) := ⟨by have := Fact.out (p := 1 < height); omega⟩
  obtain ⟨ρ, h⟩ := ha.exists_torusPhysicalCut_common_density_of_isSimplyConnected R hR hSC
  refine ⟨ρ, fun pairs hcomm μ hM => ?_⟩
  have hb : b = _ := card_torusCrossingBond R
  rw [hb]
  refine h pairs hcomm μ fun hz => hM ?_
  ext σ τ
  exact congrFun hz (σ, τ)

/-- **Local indistinguishability on every torus.** Two nonzero superpositions of commuting closures
have the same normalized expectation of every operator on a contiguous simply connected region `R`,
and a unitary on the sites outside `R` maps one normalized vector to the other.
Source: SCP10, Theorem 6.7 and Corollary 6.8, lines 1995–2025. -/
theorem IsGIsometric.torusRegion_local_equivalence {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R))
    {I J : Type*} [Fintype I] [Fintype J] (pairs : I → G × G) (pairs' : J → G × G)
    (hcomm : ∀ i, Commute (pairs i).1 (pairs i).2)
    (hcomm' : ∀ j, Commute (pairs' j).1 (pairs' j).2) (μ : I → ℂ) (μ' : J → ℂ)
    (hne : torusClosureSumCut a pairs μ R ≠ 0) (hne' : torusClosureSumCut a pairs' μ' R ≠ 0) :
    let A := normalizedPureCutMatrix (torusClosureSumCut a pairs μ R)
    let B := normalizedPureCutMatrix (torusClosureSumCut a pairs' μ' R)
    (∀ O : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      (O * (B * Bᴴ)).trace = (O * (A * Aᴴ)).trace) ∧
      ∃ U : Matrix.unitaryGroup (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ,
        B = A * (U : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
          (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ)ᵀ := by
  obtain ⟨ρ, hρ⟩ := ha.exists_torusRegion_common_density R hR hSC
  have hA : torusClosureSumCut a (Sum.elim pairs pairs') (Sum.elim μ 0) R =
      torusClosureSumCut a pairs μ R := by
    ext σ τ
    simp [torusClosureSumCut, Fintype.sum_sum_type]
  have hB : torusClosureSumCut a (Sum.elim pairs pairs') (Sum.elim 0 μ') R =
      torusClosureSumCut a pairs' μ' R := by
    ext σ τ
    simp [torusClosureSumCut, Fintype.sum_sum_type]
  have hc : ∀ i, Commute (Sum.elim pairs pairs' i).1 (Sum.elim pairs pairs' i).2 := by
    rintro (i | j)
    exacts [hcomm i, hcomm' j]
  have h1 := (hρ _ hc (Sum.elim μ 0) (by rwa [hA])).2.1
  have h2 := (hρ _ hc (Sum.elim 0 μ') (by rwa [hB])).2.1
  rw [hA] at h1
  rw [hB] at h2
  have heq := h2.trans h1.symm
  refine ⟨fun O => ?_, exists_unitary_normalizedPureCutMatrix_eq_of_reducedMatrix_eq _ _ heq⟩
  rw [normalizedPureCutMatrix_mul_conjTranspose, normalizedPureCutMatrix_mul_conjTranspose, heq]

/-- **Two stripes suffice.** On a torus with periods at least two, a unitary on the row and the
column through the origin maps any normalized superposition of commuting closures to any other.
Source: SCP10, Theorem 6.7, lines 1995–2015. -/
theorem IsGIsometric.torusStripes_local_equivalence {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {I J : Type*} [Fintype I] [Fintype J] (pairs : I → G × G) (pairs' : J → G × G)
    (hcomm : ∀ i, Commute (pairs i).1 (pairs i).2)
    (hcomm' : ∀ j, Commute (pairs' j).1 (pairs' j).2) (μ : I → ℂ) (μ' : J → ℂ)
    (hne : ∑ i, μ i • torusGClosure (width := width) (height := height) (leftRegularMatrix G) a
      (pairs i).1 (pairs i).2 ≠ 0)
    (hne' : ∑ j, μ' j • torusGClosure (width := width) (height := height) (leftRegularMatrix G) a
      (pairs' j).1 (pairs' j).2 ≠ 0)
    (R : Finset X) (hRdef : ∀ v, v ∈ R ↔ v.1 ≠ 0 ∧ v.2 ≠ 0) :
    ∃ U : Matrix.unitaryGroup (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ,
      normalizedPureCutMatrix (torusClosureSumCut a pairs' μ' R) =
        normalizedPureCutMatrix (torusClosureSumCut a pairs μ R) *
          (U : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
            (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ)ᵀ := by
  have hw := Fact.out (p := 1 < width)
  have hh := Fact.out (p := 1 < height)
  obtain rfl : R = torusContiguousRectangle 1 1 (width - 1) (height - 1) := by
    ext v
    have hw' : 1 + (width - 1) = width := by omega
    have hh' : 1 + (height - 1) = height := by omega
    rw [hRdef, mem_torusContiguousRectangle, hw', hh']
    simp only [ZMod.val_lt, and_true, true_and, Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
  exact (ha.torusRegion_local_equivalence _
    (torusGraph_rectangle_connected 1 1 (width - 1) (height - 1) (by omega) (by omega)
      (by omega) (by omega))
    (isSimplyConnected_torusRegionRealization_rectangle 1 1 (width - 1) (height - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    pairs pairs' hcomm hcomm' μ μ' (torusClosureSumCut_ne_zero hne)
    (torusClosureSumCut_ne_zero hne')).2

end

end TNLean.PEPS
