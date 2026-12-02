/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Region.InjectiveRegionContraction
import TNLean.PEPS.Injectivity.Region.OverlapUnion

/-!
# Contraction-chain realization of the union of two injective PEPS regions

This file instantiates the abstract four-region contraction chain
(`InjectiveUnionContractionMaps`, `InjectiveUnionContractionChain`) for any PEPS tensor
with positive bond dimensions and proves Lemma `injective_union` of arXiv:1804.04964,
Section 3 (`Papers/1804.04964/paper_normal.tex`, lines 1324--1403) directly through the
chain's kernel criterion (`InjectiveUnionContractionChain.union_contraction_ker_eq_bot`
and `InjectiveUnionContractionChain.union_contraction_injective`).

For two regions `R₁`, `R₂` with four-part decomposition `P₀ = R₁ \ R₂`, `P₁ = R₁ ∩ R₂`,
`P₂ = R₂ \ R₁`, and `P₃ = (R₁ ∪ R₂)ᶜ`:

* `contraction012` is `regionBlockedTensorMap A (R₁ ∪ R₂)`, contracting the boundary
  tensor `X` on `P₃` against the blocked tensor of `R₁ ∪ R₂`.
* `contraction2` is the residual `P₂`-contraction obtained after stripping `R₁ = P₀ ∪ P₁`,
  carrying the free `R₁`-boundary and `P₂`-physical indices.
* `contraction12` is the `R₂`-contraction obtained after reinserting `P₁ = R₁ ∩ R₂`
  while keeping the `P₀`-outer legs open.

The three implications of `InjectiveUnionContractionChain` correspond directly to the
three displayed arrows in `paper_normal.tex:1346--1401`: inverting `R₁`, reinserting
`R₁ ∩ R₂`, and inverting `R₂`.

**Local fix (nonzero virtual spaces):** the source treats every virtual bond space as
nonzero (`Papers/1804.04964/paper_normal.tex`, lines 582 and 1037). With a
zero-dimensional bond, blocked-region injectivity can hold vacuously on empty boundary
domains while failing on their union. Positive bond dimensions are therefore carried
explicitly as `hpos : ∀ e, 0 < A.bondDim e`; see
`docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair
  states generating the same state*, arXiv:1804.04964, Section 3, Lemma
  `injective_union`, lines 1324--1403 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable {A : Tensor G d}

/-! ### The three concrete contraction maps -/

open scoped Classical in
/-- The residual `P₂`-contraction map `C_{2}` obtained after stripping `R₁ = P₀ ∪ P₁`
from a boundary tensor on `(R₁ ∪ R₂)ᶜ`.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1358--1372 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def unionContraction2 (A : Tensor G d) (R₁ R₂ : Finset V) :
    (RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ) →ₗ[ℂ]
      (RegionBoundaryConfig (G := G) A R₁ →
        RegionPhysicalConfig (V := V) (d := d) (R₂ \ R₁) → ℂ) where
  toFun c β₁ σcompl :=
    ∑ bc' : RegionBoundaryConfig (G := G) A (R₂ \ R₁),
      (∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
        c bdry *
          (if ∃ q : VirtualConfig A,
              regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
                regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
                  regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
            then (1 : ℂ) else 0)) •
        regionBlockedWeight (G := G) A (R₂ \ R₁) bc' σcompl
  map_add' c₁ c₂ := by
    funext β₁ σcompl
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    funext β₁ σcompl
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

open scoped Classical in
/-- The `P₀`-fiber restriction of a union-boundary tensor is linear in the boundary
tensor. -/
private theorem cFiber_add {R₁ R₂ : Finset V}
    (c₁ c₂ : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (δ : P0OuterConfig A R₁ R₂) :
    cFiber (A := A) (c₁ + c₂) δ = cFiber (A := A) c₁ δ + cFiber (A := A) c₂ δ := by
  funext bdry
  simp only [cFiber, Pi.add_apply]
  split_ifs <;> simp

open scoped Classical in
private theorem cFiber_smul {R₁ R₂ : Finset V}
    (a : ℂ) (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (δ : P0OuterConfig A R₁ R₂) :
    cFiber (A := A) (a • c) δ = a • cFiber (A := A) c δ := by
  funext bdry
  simp only [cFiber, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

open scoped Classical in
private theorem overlapBridgeRow_add {R₁ R₂ : Finset V}
    (c₁ c₂ : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ) :
    overlapBridgeRow (G := G) (A := A) (c₁ + c₂) =
      overlapBridgeRow (G := G) (A := A) c₁ + overlapBridgeRow (G := G) (A := A) c₂ := by
  funext b₂
  simp only [overlapBridgeRow, Pi.add_apply, add_smul, Finset.sum_add_distrib]

open scoped Classical in
private theorem overlapBridgeRow_smul {R₁ R₂ : Finset V}
    (a : ℂ) (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ) :
    overlapBridgeRow (G := G) (A := A) (a • c) =
      a • overlapBridgeRow (G := G) (A := A) c := by
  funext b₂
  simp only [overlapBridgeRow, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

open scoped Classical in
/-- The reinserted `R₂`-contraction map `C_{1,2}` obtained after plugging `P₁ = R₁ ∩ R₂`
back in while keeping the `P₀`-outer virtual legs open.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1373--1389 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def unionContraction12 (A : Tensor G d) (R₁ R₂ : Finset V) :
    (RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ) →ₗ[ℂ]
      (P0OuterConfig A R₁ R₂ → RegionPhysicalConfig (V := V) (d := d) R₂ → ℂ) where
  toFun c δ :=
    regionBlockedTensorMap (G := G) A R₂
      (overlapBridgeRow (G := G) (A := A) (cFiber (A := A) c δ))
  map_add' c₁ c₂ := by
    funext δ
    simp only [Pi.add_apply, cFiber_add, overlapBridgeRow_add, map_add]
  map_smul' a c := by
    funext δ
    simp only [Pi.smul_apply, RingHom.id_apply, cFiber_smul, overlapBridgeRow_smul, map_smul]

open scoped Classical in
/-- The concrete triple of contraction maps `(C_{0,1,2}, C_{2}, C_{1,2})` for two regions
`R₁`, `R₂` of a PEPS tensor `A`.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1324--1403 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def injectiveUnionContractionMaps (A : Tensor G d) (R₁ R₂ : Finset V) :
    InjectiveUnionContractionMaps
      (RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
      (RegionPhysicalConfig (V := V) (d := d) (R₁ ∪ R₂) → ℂ)
      (RegionBoundaryConfig (G := G) A R₁ →
        RegionPhysicalConfig (V := V) (d := d) (R₂ \ R₁) → ℂ)
      (P0OuterConfig A R₁ R₂ → RegionPhysicalConfig (V := V) (d := d) R₂ → ℂ) where
  contraction012 := regionBlockedTensorMap (G := G) A (R₁ ∪ R₂)
  contraction2 := unionContraction2 A R₁ R₂
  contraction12 := unionContraction12 A R₁ R₂

/-! ### The three contraction-chain implications -/

open scoped Classical in
/-- First arrow (`A⁻¹`): vanishing of the union contraction implies vanishing of the
residual `P₂`-contraction when `R₁` is blocked-tensor injective. -/
private theorem unionContraction2_eq_zero_of_contraction012 {R₁ R₂ : Finset V}
    (hR₁ : RegionBlockedTensorInjective (G := G) A R₁)
    (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (h012 : regionBlockedTensorMap (G := G) A (R₁ ∪ R₂) c = 0) :
    unionContraction2 A R₁ R₂ c = 0 := by
  have hc0 : ∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
      c bdry • regionBlockedWeight (G := G) A (R₁ ∪ R₂) bdry = 0 := by
    funext τ
    have hτ := congrFun h012 τ
    rw [regionBlockedTensorMap_apply, Pi.zero_apply] at hτ
    simpa [Finset.sum_apply, Pi.smul_apply] using hτ
  have hcL := hc_transport (overlapLeftGeometry_univ_sdiff_red R₁ R₂) c hc0
  funext β₁ σcompl
  exact overlapLeft_firstStrip_weightCombination_eq_zero (G := G) (A := A) hR₁ c hcL β₁ σcompl

open scoped Classical in
/-- Restricting a vanishing residual `P₂`-contraction to any `P₀`-outer fiber `δ` still
vanishes: the `R₁`-boundary label determines the `P₀`-outer label. -/
private theorem unionContraction2_fiber_eq_zero {R₁ R₂ : Finset V}
    (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (h2 : unionContraction2 A R₁ R₂ c = 0)
    (δ : P0OuterConfig A R₁ R₂)
    (β₁ : RegionBoundaryConfig (G := G) A R₁)
    (σcompl : RegionPhysicalConfig (V := V) (d := d) (R₂ \ R₁)) :
    unionContraction2 A R₁ R₂ (cFiber (A := A) c δ) β₁ σcompl = 0 := by
  classical
  by_cases hβδ : ∀ q : VirtualConfig A, regionBoundaryLabel (G := G) A R₁ q = β₁ →
      p0OuterLabel A R₁ R₂ q = δ
  · have hrepl : ∀ bc' : RegionBoundaryConfig (G := G) A (R₂ \ R₁),
        (∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
            cFiber (A := A) c δ bdry *
              (if ∃ q : VirtualConfig A,
                  regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
                    regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
                      regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
                then (1 : ℂ) else 0)) =
          ∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
            c bdry *
              (if ∃ q : VirtualConfig A,
                  regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
                    regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
                      regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
                then (1 : ℂ) else 0) := by
      intro bc'
      refine Finset.sum_congr rfl (fun bdry _ => ?_)
      by_cases hind : ∃ q : VirtualConfig A,
          regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
            regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
              regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
      · obtain ⟨q, hu, hr, _⟩ := hind
        have hδbdry : unionToP0Outer (A := A) bdry = δ := by
          rw [← hu, unionToP0Outer_regionBoundaryLabel]; exact hβδ q hr
        rw [cFiber, ite_eq_left hδbdry]
      · rw [ite_eq_right hind, mul_zero, mul_zero]
    change (∑ bc' : RegionBoundaryConfig (G := G) A (R₂ \ R₁), _ • _) = 0
    rw [Finset.sum_congr rfl (fun bc' _ => by rw [hrepl bc'])]
    exact congrFun (congrFun h2 β₁) σcompl
  · push Not at hβδ
    obtain ⟨q₀, hq₀r, hq₀δ⟩ := hβδ
    change (∑ bc' : RegionBoundaryConfig (G := G) A (R₂ \ R₁), _ • _) = 0
    refine Finset.sum_eq_zero (fun bc' _ => ?_)
    rw [show (∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
          cFiber (A := A) c δ bdry *
            (if ∃ q : VirtualConfig A,
                regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
                  regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
                    regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
              then (1 : ℂ) else 0)) = 0 from ?_, zero_smul]
    refine Finset.sum_eq_zero (fun bdry _ => ?_)
    by_cases hind : ∃ q : VirtualConfig A,
        regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
          regionBoundaryLabel (G := G) A R₁ q = β₁ ∧
            regionBoundaryLabel (G := G) A (R₂ \ R₁) q = bc'
    · obtain ⟨q, hu, hr, _⟩ := hind
      have hpq : p0OuterLabel A R₁ R₂ q = p0OuterLabel A R₁ R₂ q₀ :=
        p0OuterLabel_eq_of_R₁ (G := G) (hr.trans hq₀r.symm)
      have hδbdry : unionToP0Outer (A := A) bdry ≠ δ := by
        rw [← hu, unionToP0Outer_regionBoundaryLabel, hpq]; exact hq₀δ
      rw [cFiber, ite_eq_right hδbdry, zero_mul]
    · rw [ite_eq_right hind, mul_zero]

open scoped Classical in
/-- Second arrow (`A ∩ B`): vanishing of the residual `P₂`-contraction implies vanishing
of the reinserted `R₂`-contraction, using only positivity of the bond dimensions. -/
private theorem unionContraction12_eq_zero_of_contraction2 {R₁ R₂ : Finset V}
    (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (h2 : unionContraction2 A R₁ R₂ c = 0) :
    unionContraction12 A R₁ R₂ c = 0 := by
  classical
  set g := overlapRightGeometry (V := V) R₁ R₂ with hg
  have hHR : Finset.univ \ g.red = R₂ := overlapRightGeometry_univ_sdiff_red R₁ R₂
  have hcrossne : (g.blueRedCrossingBondProd A : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (g.blueRedCrossingBondProd_pos A hpos).ne'
  have hintne : (regionInteriorBondProd (G := G) A g.blue : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (regionInteriorBondProd_pos (G := G) A g.blue hpos).ne'
  funext δ τ₂
  set row : RegionBoundaryConfig (G := G) A (Finset.univ \ g.red) → ℂ :=
    fun b => overlapBridgeRow (G := G) (A := A) (cFiber (A := A) c δ)
      (regionBoundaryConfigCongr (A := A) hHR b) with hrowdef
  -- First show the right-geometry coupling combination of `row` vanishes.
  have hrowhyp : ∀ (σcompl : RegionPhysicalConfig (V := V) (d := d) g.complement)
      (bβ : RegionBoundaryConfig (G := G) A g.blue),
      ∑ bdry₂ : RegionBoundaryConfig (G := G) A (Finset.univ \ g.red),
        row bdry₂ • g.threeBlockComplCoeff bdry₂ σcompl bβ = 0 := by
    intro σcompl bβ
    rw [← (smul_right_injective ℂ hcrossne).eq_iff (a := _) (b := (0 : _)), smul_zero]
    rw [g.crossingBond_smul_complCoeff_combination_eq (A := A) row bβ σcompl]
    have hcoeff : ∀ bc' : RegionBoundaryConfig (G := G) A g.complement,
        (∑ hostlab : RegionBoundaryConfig (G := G) A (Finset.univ \ g.red),
            row hostlab •
              (if ∃ q : VirtualConfig A,
                  regionBoundaryLabel (G := G) A (Finset.univ \ g.red) q = hostlab ∧
                    regionBoundaryLabel (G := G) A g.blue q = bβ ∧
                      regionBoundaryLabel (G := G) A g.complement q = bc'
                then (1 : ℂ) else 0)) =
          ∑ β₁ : RegionBoundaryConfig (G := G) A R₁,
            (if ∃ q₁ : VirtualConfig A,
                regionBoundaryLabel (G := G) A R₁ q₁ = β₁ ∧
                  regionBoundaryLabel (G := G) A g.blue q₁ = bβ
              then (1 : ℂ) else 0) *
              ∑ bdry : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂),
                cFiber (A := A) c δ bdry *
                  (if ∃ q₂ : VirtualConfig A,
                      regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q₂ = bdry ∧
                        regionBoundaryLabel (G := G) A R₁ q₂ = β₁ ∧
                          regionBoundaryLabel (G := G) A g.complement q₂ = bc'
                    then (1 : ℂ) else 0) := by
      intro bc'
      rw [hrowdef]
      simp only [smul_eq_mul]
      exact overlapBridge_geometry_host_coeff_eq (G := G) (A := A)
        (cFiber (A := A) c δ) bβ bc' hHR
    rw [Finset.sum_congr rfl (fun bc' _ => by rw [hcoeff bc', Finset.sum_smul])]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun β₁ _ => ?_)
    rw [Finset.sum_congr rfl (fun bc' _ => by rw [mul_smul]), ← Finset.smul_sum]
    exact smul_eq_zero_of_right _ (unionContraction2_fiber_eq_zero c h2 δ β₁ σcompl)
  -- Rebuild the `R₂` blocked-weight combination on the geometry host.
  have hhost : ∀ τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ g.red),
      ∑ bdry₂ : RegionBoundaryConfig (G := G) A (Finset.univ \ g.red),
        row bdry₂ • regionBlockedWeight (G := G) A (Finset.univ \ g.red) bdry₂ τ = 0 := by
    intro τ
    obtain ⟨⟨σblue, σcompl⟩, hτ⟩ := g.complPhysical_surjective (d := d) τ
    have hreb := overlapRight_bondProd_smul_hostWeight_combination_eq_zero (G := G) (A := A)
      (R₁ := R₁) (R₂ := R₂) row hrowhyp σblue σcompl
    rw [smul_eq_zero, or_iff_right hintne] at hreb
    rwa [← hτ]
  -- Transport from `Finset.univ \ g.red` to `R₂` along `hHR`.
  change regionBlockedTensorMap (G := G) A R₂
      (overlapBridgeRow (G := G) (A := A) (cFiber (A := A) c δ)) τ₂ = 0
  rw [regionBlockedTensorMap_apply]
  have htr := hhost ((regionPhysicalConfigCongr (V := V) (d := d) hHR).symm τ₂)
  rw [← htr]
  symm
  refine Fintype.sum_equiv (regionBoundaryConfigCongr (A := A) hHR) _ _ (fun b => ?_)
  rw [hrowdef, regionBlockedWeight_congr hHR b
    ((regionPhysicalConfigCongr (V := V) (d := d) hHR).symm τ₂),
    Equiv.apply_symm_apply]

open scoped Classical in
/-- Third arrow (`B⁻¹`): vanishing of the reinserted `R₂`-contraction forces the boundary
tensor to vanish when `R₂` is blocked-tensor injective and all bond dimensions are
positive. -/
private theorem eq_zero_of_unionContraction12 {R₁ R₂ : Finset V}
    (hR₂ : RegionBlockedTensorInjective (G := G) A R₂)
    (hpos : ∀ e : Edge G, 0 < A.bondDim e)
    (c : RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
    (h12 : unionContraction12 A R₁ R₂ c = 0) :
    c = 0 := by
  classical
  have hrow0 : ∀ δ : P0OuterConfig A R₁ R₂,
      overlapBridgeRow (G := G) (A := A) (cFiber (A := A) c δ) = 0 := by
    intro δ
    have hmap : regionBlockedTensorMap (G := G) A R₂
        (overlapBridgeRow (G := G) (A := A) (cFiber (A := A) c δ)) = 0 :=
      congrFun h12 δ
    exact regionBlockedTensorMap_injective_of_injective (G := G) A R₂ hR₂
      (by rw [hmap, map_zero])
  funext bdry₀
  obtain ⟨q₀, hq₀⟩ := exists_regionBoundaryLabel_union_eq (A := A) bdry₀ hpos
  have hrow0b := congrFun (hrow0 (p0OuterLabel A R₁ R₂ q₀))
    (regionBoundaryLabel (G := G) A R₂ q₀)
  simp only [Pi.zero_apply, overlapBridgeRow] at hrow0b
  rw [Finset.sum_eq_single (regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q₀)] at hrow0b
  · have hfiber : cFiber (A := A) c (p0OuterLabel A R₁ R₂ q₀)
        (regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q₀) =
        c (regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q₀) := by
      rw [cFiber, ite_eq_left]
      rw [unionToP0Outer_regionBoundaryLabel]
    rw [hfiber, ite_eq_left ⟨q₀, rfl, rfl⟩, smul_eq_mul, mul_one] at hrow0b
    rw [Pi.zero_apply, ← hq₀]
    exact hrow0b
  · intro bdry _ hne
    by_cases hreal : ∃ q : VirtualConfig A,
        regionBoundaryLabel (G := G) A (R₁ ∪ R₂) q = bdry ∧
          regionBoundaryLabel (G := G) A R₂ q = regionBoundaryLabel (G := G) A R₂ q₀
    · obtain ⟨q, hqu, hqr⟩ := hreal
      by_cases hfib : unionToP0Outer (A := A) bdry = p0OuterLabel A R₁ R₂ q₀
      · exfalso
        apply hne
        rw [← hqu]
        have hδq : p0OuterLabel A R₁ R₂ q = p0OuterLabel A R₁ R₂ q₀ := by
          rw [← unionToP0Outer_regionBoundaryLabel, hqu]; exact hfib
        exact regionBoundaryLabel_union_eq_of_R₂_p0Outer (G := G) hqr hδq
      · rw [cFiber, ite_eq_right hfib, zero_smul]
    · rw [ite_eq_right hreal, smul_zero]
  · intro hcontra; exact absurd (Finset.mem_univ _) hcontra

/-! ### The contraction chain and the union-of-injective-regions lemma -/

open scoped Classical in
/-- **Concrete contraction chain for the union of two injective PEPS regions.**

Given two blocked-tensor injective regions `R₁`, `R₂` of a PEPS tensor `A` with positive
bond dimensions, the concrete triple `(C_{0,1,2}, C_{2}, C_{1,2})` satisfies the three
implications of `InjectiveUnionContractionChain`:
`C_{0,1,2}(X) = 0 → C_{2}(X) = 0 → C_{1,2}(X) = 0 → X = 0`.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1324--1403 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def injectiveUnionContractionChain {R₁ R₂ : Finset V}
    (hR₁ : RegionBlockedTensorInjective (G := G) A R₁)
    (hR₂ : RegionBlockedTensorInjective (G := G) A R₂)
    (hpos : ∀ e : Edge G, 0 < A.bondDim e) :
    InjectiveUnionContractionChain
      (RegionBoundaryConfig (G := G) A (R₁ ∪ R₂) → ℂ)
      (RegionPhysicalConfig (V := V) (d := d) (R₁ ∪ R₂) → ℂ)
      (RegionBoundaryConfig (G := G) A R₁ →
        RegionPhysicalConfig (V := V) (d := d) (R₂ \ R₁) → ℂ)
      (P0OuterConfig A R₁ R₂ → RegionPhysicalConfig (V := V) (d := d) R₂ → ℂ) where
  toInjectiveUnionContractionMaps := injectiveUnionContractionMaps A R₁ R₂
  left_inverse_A_zero := unionContraction2_eq_zero_of_contraction012 hR₁
  insert_overlap_zero := unionContraction12_eq_zero_of_contraction2 hpos
  left_inverse_B_zero := eq_zero_of_unionContraction12 hR₂ hpos

/-- The union blocked-region tensor map has trivial kernel, proved directly from the
four-region contraction chain.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1324--1403 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionBlockedTensorMap_union_ker_eq_bot {R₁ R₂ : Finset V}
    (hR₁ : RegionBlockedTensorInjective (G := G) A R₁)
    (hR₂ : RegionBlockedTensorInjective (G := G) A R₂)
    (hpos : ∀ e : Edge G, 0 < A.bondDim e) :
    LinearMap.ker (regionBlockedTensorMap (G := G) A (R₁ ∪ R₂)) = ⊥ :=
  (injectiveUnionContractionChain hR₁ hR₂ hpos).union_contraction_ker_eq_bot

/-- **Union of two injective regions (contraction-chain form).**

For two possibly overlapping regions `R₁`, `R₂` of a PEPS tensor `A` with positive bond
dimensions, if both `R₁` and `R₂` are blocked-tensor injective, then their union
`R₁ ∪ R₂` is blocked-tensor injective. The proof instantiates
`InjectiveUnionContractionChain` on the four-region decomposition and applies
`InjectiveUnionContractionChain.union_contraction_injective`.

Source: arXiv:1804.04964, Section 3, Lemma `injective_union`, lines 1324--1403 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem injectiveRegion_union {R₁ R₂ : Finset V}
    (hR₁ : RegionBlockedTensorInjective (G := G) A R₁)
    (hR₂ : RegionBlockedTensorInjective (G := G) A R₂)
    (hpos : ∀ e : Edge G, 0 < A.bondDim e) :
    RegionBlockedTensorInjective (G := G) A (R₁ ∪ R₂) := by
  have hinj := (injectiveUnionContractionChain hR₁ hR₂ hpos).union_contraction_injective
  rw [RegionBlockedTensorInjective, Fintype.linearIndependent_iff]
  intro c hc
  have hmap : regionBlockedTensorMap (G := G) A (R₁ ∪ R₂) c = 0 := by
    funext τ
    rw [regionBlockedTensorMap_apply, Pi.zero_apply]
    have hτ := congrFun hc τ
    simpa [Finset.sum_apply, Pi.smul_apply, regionBlockedTensorFamily] using hτ
  have hc0 : c = 0 := hinj (by
    change regionBlockedTensorMap (G := G) A (R₁ ∪ R₂) c =
      regionBlockedTensorMap (G := G) A (R₁ ∪ R₂) 0
    rw [hmap, map_zero])
  intro bdry
  exact congrFun hc0 bdry

end PEPS
end TNLean
