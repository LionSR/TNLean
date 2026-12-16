/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.CZX.CZXOpenRegion
import TNLean.PEPS.Graph.Region.EdgeScalarSolve
import TNLean.PEPS.Tensor.Region.RegionTransport

/-!
# Simple dual boundaries on the discrete torus for the CZX PEPS

Any finite region `R` on a `width × height` torus (`width, height ≥ 3`) has an even number of
crossing edges (`even_card_regionBoundaryEdges`) by four-regular handshaking. Orienting each
crossing edge clockwise around `R` assigns a tail plaquette, a head plaquette, and a native
pair-swap flag matching the review's bottom/left bond orientation.

A `SimpleDualBoundary R P` specifies a simple closed dual-lattice boundary of length `P`: a
bijection from `Fin P` onto the crossing edges of `R` and an injection from `Fin P` into the
torus plaquettes such that edge `i` runs from `plaquette i` to `plaquette (i + 1)`. Injectivity
of `plaquette` automatically rules out four-valent checkerboard pinches at every boundary
plaquette, leaving only convex corners (1 site in `R`), straight edges (2 adjacent sites in `R`),
and concave corners (3 sites in `R`).

**Scope restriction (simple torus graph):** both periods are at least three; see
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

**Local fix (CZX bond orientation):** bottom and left crossing edges reverse their native bond
pairs; see `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`.

## Main definitions

* `TNLean.PEPS.czxBoundaryNeedsSwap`, `TNLean.PEPS.czxBoundaryTailPlaquette`,
  `TNLean.PEPS.czxBoundaryHeadPlaquette`: clockwise dual-edge orientation of a crossing edge.
* `TNLean.PEPS.SimpleDualBoundary`: a simple closed dual-lattice boundary of a torus region `R`.
* `TNLean.PEPS.SimpleDualBoundary.congr`, `TNLean.PEPS.SimpleDualBoundary.translate`: transport
  of simple dual boundaries along region equalities and torus translations.

## Main results

* `TNLean.PEPS.even_card_regionBoundaryEdges`: every torus region has an even number of crossing
  edges.
* `TNLean.PEPS.czxBoundaryOrientedPlaquetteBond`: clockwise-oriented plaquette-copying labels
  equal `czxBond (q tail, q head)`.
* `TNLean.PEPS.SimpleDualBoundary.even_perimeter`: every simple dual boundary has even perimeter.
* `TNLean.PEPS.SimpleDualBoundary.not_checkerboard`: every plaquette on a simple dual boundary is
  free of four-valent checkerboard pinches.

## References

* [arXiv:1106.4752](https://arxiv.org/abs/1106.4752), Section IV, CZX model boundary,
  lines 330–345.
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127), Appendix A, CZX PEPS and CZX MPU,
  lines 2502–2605.
-/

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩

/-! ### Evenness of the boundary perimeter on the four-regular torus -/

private theorem card_incVertex_mem_eq (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) :
    (∑ v : incVertex e, if v.val ∈ R then (1 : ℕ) else 0) =
      if ManyBody.IsRegionBoundaryEdge R e then 1
      else if e.val.1 ∈ R ∧ e.val.2 ∈ R then 2
      else 0 := by
  classical
  let v₁ : incVertex e := ⟨e.val.1, Or.inl rfl⟩
  let v₂ : incVertex e := ⟨e.val.2, Or.inr rfl⟩
  have hv : v₁ ≠ v₂ := fun h ↦ (ne_of_lt e.property.1) (congrArg Subtype.val h)
  have hu : (Finset.univ : Finset (incVertex e)) = {v₁, v₂} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases v.property with h | h
    · exact Or.inl (Subtype.ext h.symm)
    · exact Or.inr (Subtype.ext h.symm)
  rw [hu, Finset.sum_pair hv]
  by_cases h₁ : e.val.1 ∈ R <;> by_cases h₂ : e.val.2 ∈ R <;>
    simp [v₁, v₂, ManyBody.IsRegionBoundaryEdge, h₁, h₂]

/-- **Handshaking on the four-regular torus:** every finite region `R` has an even number of
crossing edges (`4 |R| = 2 |E_int| + |∂R|`). -/
theorem even_card_regionBoundaryEdges (R : Finset (TorusVertex width height)) :
    Even (Fintype.card {e : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge R e}) := by
  classical
  have hdeg : ∀ v : TorusVertex width height,
      Fintype.card (IncidentEdge (torusGraph width height) v) = 4 := fun v ↦ by
    rw [← Fintype.card_fin 4]
    exact (Fintype.card_congr (torusIncidentLegEquiv v)).symm
  have hdouble :
      (∑ v : TorusVertex width height, ∑ _e : IncidentEdge (torusGraph width height) v,
        if v ∈ R then (1 : ℕ) else 0) =
      ∑ e : Edge (torusGraph width height),
        ∑ v : incVertex e, if v.val ∈ R then (1 : ℕ) else 0 := by
    rw [← Fintype.sum_sigma (fun p : (Σ v, IncidentEdge (torusGraph width height) v) ↦
        if p.1 ∈ R then (1 : ℕ) else 0),
      ← Equiv.sum_comp (sigmaSwap (G := torusGraph width height)).symm, Fintype.sum_sigma]
    rfl
  have hlhs :
      (∑ v : TorusVertex width height, ∑ _e : IncidentEdge (torusGraph width height) v,
        if v ∈ R then (1 : ℕ) else 0) = 4 * R.card := by
    simp only [Finset.sum_const, Finset.card_univ, hdeg, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs :
      (∑ e : Edge (torusGraph width height),
        ∑ v : incVertex e, if v.val ∈ R then (1 : ℕ) else 0) =
      Fintype.card {e : Edge (torusGraph width height) // ManyBody.IsRegionBoundaryEdge R e} +
        2 * (Finset.univ.filter fun e : Edge (torusGraph width height) ↦
          e.val.1 ∈ R ∧ e.val.2 ∈ R).card := by
    simp_rw [card_incVertex_mem_eq]
    have hsplit : ∀ e : Edge (torusGraph width height),
        (if ManyBody.IsRegionBoundaryEdge R e then (1 : ℕ)
          else if e.val.1 ∈ R ∧ e.val.2 ∈ R then 2 else 0) =
        (if ManyBody.IsRegionBoundaryEdge R e then 1 else 0) +
          (if e.val.1 ∈ R ∧ e.val.2 ∈ R then 2 else 0) := fun e ↦ by
      by_cases h₁ : e.val.1 ∈ R <;> by_cases h₂ : e.val.2 ∈ R <;>
        simp [ManyBody.IsRegionBoundaryEdge, h₁, h₂]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs] at hdouble
  refine ⟨2 * R.card - (Finset.univ.filter fun e : Edge (torusGraph width height) ↦
      e.val.1 ∈ R ∧ e.val.2 ∈ R).card, ?_⟩
  omega

/-! ### Clockwise dual-edge orientation of torus crossing edges -/

/-- Whether a crossing edge of `R` sits on the bottom or left side of its `R`-endpoint, so that
its native CZX bond pair must be reversed to read `(tailPlaquette, headPlaquette)` clockwise. -/
noncomputable def czxBoundaryNeedsSwap (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) : Bool :=
  match torusEdgeEquiv.symm e with
  | Sum.inl v => decide (v ∉ R)
  | Sum.inr v => decide (v ∉ R)

/-- Clockwise tail plaquette of a crossing edge of `R` (with `R` to the right of the directed
dual edge `tail → head`). -/
noncomputable def czxBoundaryTailPlaquette (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) : TorusVertex width height :=
  match torusEdgeEquiv.symm e with
  | Sum.inl v => if v ∈ R then (v.1 + 1, v.2 + 1) else (v.1 + 1, v.2)
  | Sum.inr v => if v ∈ R then (v.1, v.2 + 1) else (v.1 + 1, v.2 + 1)

/-- Clockwise head plaquette of a crossing edge of `R` (with `R` to the right of the directed
dual edge `tail → head`). -/
noncomputable def czxBoundaryHeadPlaquette (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) : TorusVertex width height :=
  match torusEdgeEquiv.symm e with
  | Sum.inl v => if v ∈ R then (v.1 + 1, v.2) else (v.1 + 1, v.2 + 1)
  | Sum.inr v => if v ∈ R then (v.1 + 1, v.2 + 1) else (v.1, v.2 + 1)

/-- Apply the native-to-clockwise bond-pair reversal on a crossing edge of `R`. -/
noncomputable def czxOrientBoundaryBond (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) : Equiv.Perm (Fin 4) :=
  if czxBoundaryNeedsSwap R e then czxBondSwap else Equiv.refl (Fin 4)

@[simp] theorem czxBoundaryNeedsSwap_right (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryNeedsSwap R (torusRightEdge v) = decide (v ∉ R) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inl v)) with
    | Sum.inl w => decide (w ∉ R)
    | Sum.inr w => decide (w ∉ R)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem czxBoundaryNeedsSwap_up (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryNeedsSwap R (torusUpEdge v) = decide (v ∉ R) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inr v)) with
    | Sum.inl w => decide (w ∉ R)
    | Sum.inr w => decide (w ∉ R)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem czxBoundaryTailPlaquette_right (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryTailPlaquette R (torusRightEdge v) =
      if v ∈ R then (v.1 + 1, v.2 + 1) else (v.1 + 1, v.2) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inl v)) with
    | Sum.inl w => if w ∈ R then (w.1 + 1, w.2 + 1) else (w.1 + 1, w.2)
    | Sum.inr w => if w ∈ R then (w.1, w.2 + 1) else (w.1 + 1, w.2 + 1)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem czxBoundaryTailPlaquette_up (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryTailPlaquette R (torusUpEdge v) =
      if v ∈ R then (v.1, v.2 + 1) else (v.1 + 1, v.2 + 1) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inr v)) with
    | Sum.inl w => if w ∈ R then (w.1 + 1, w.2 + 1) else (w.1 + 1, w.2)
    | Sum.inr w => if w ∈ R then (w.1, w.2 + 1) else (w.1 + 1, w.2 + 1)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem czxBoundaryHeadPlaquette_right (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryHeadPlaquette R (torusRightEdge v) =
      if v ∈ R then (v.1 + 1, v.2) else (v.1 + 1, v.2 + 1) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inl v)) with
    | Sum.inl w => if w ∈ R then (w.1 + 1, w.2) else (w.1 + 1, w.2 + 1)
    | Sum.inr w => if w ∈ R then (w.1 + 1, w.2 + 1) else (w.1, w.2 + 1)) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem czxBoundaryHeadPlaquette_up (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    czxBoundaryHeadPlaquette R (torusUpEdge v) =
      if v ∈ R then (v.1 + 1, v.2 + 1) else (v.1, v.2 + 1) := by
  change (match torusEdgeEquiv.symm (torusEdgeEquiv (Sum.inr v)) with
    | Sum.inl w => if w ∈ R then (w.1 + 1, w.2) else (w.1 + 1, w.2 + 1)
    | Sum.inr w => if w ∈ R then (w.1 + 1, w.2 + 1) else (w.1, w.2 + 1)) = _
  simp only [Equiv.symm_apply_apply]

/-- Clockwise-oriented plaquette-copying bond labels read `(q tail, q head)` on every torus edge. -/
theorem czxBoundaryOrientedPlaquetteBond (R : Finset (TorusVertex width height))
    (q : TorusVertex width height → Fin 2) (e : Edge (torusGraph width height)) :
    czxOrientBoundaryBond R e (czxPlaquetteBondConfig q e) =
      czxBond (q (czxBoundaryTailPlaquette R e), q (czxBoundaryHeadPlaquette R e)) := by
  obtain ⟨c, rfl⟩ := torusEdgeEquiv.surjective e
  rcases c with v | v
  · change czxOrientBoundaryBond R (torusRightEdge v)
        (czxPlaquetteBondConfig q (torusRightEdge v)) =
      czxBond (q (czxBoundaryTailPlaquette R (torusRightEdge v)),
        q (czxBoundaryHeadPlaquette R (torusRightEdge v)))
    by_cases hv : v ∈ R <;>
      simp [czxOrientBoundaryBond, hv, Equiv.refl_apply, czxBondSwap_czxBond]
  · change czxOrientBoundaryBond R (torusUpEdge v)
        (czxPlaquetteBondConfig q (torusUpEdge v)) =
      czxBond (q (czxBoundaryTailPlaquette R (torusUpEdge v)),
        q (czxBoundaryHeadPlaquette R (torusUpEdge v)))
    by_cases hv : v ∈ R <;>
      simp [czxOrientBoundaryBond, hv, Equiv.refl_apply, czxBondSwap_czxBond]

/-- Boundary-edge membership on a horizontal torus edge `torusRightEdge v`. -/
theorem isRegionBoundaryEdge_torusRightEdge_iff (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    ManyBody.IsRegionBoundaryEdge R (torusRightEdge v) ↔
      (v ∈ R ∧ (v.1 + 1, v.2) ∉ R) ∨ (v ∉ R ∧ (v.1 + 1, v.2) ∈ R) := by
  have hv_in : (torusRightEdge v).val.1 = v ∨ (torusRightEdge v).val.2 = v :=
    torusRightEdge_incident v
  have hw_in : (torusRightEdge v).val.1 = (v.1 + 1, v.2) ∨
      (torusRightEdge v).val.2 = (v.1 + 1, v.2) := by
    have h := torusLeftEdge_incident (v.1 + 1, v.2)
    rwa [torusLeftEdge_add_one] at h
  have hne : v ≠ (v.1 + 1, v.2) := fun h ↦ by
    have h1 : v.1 = v.1 + 1 := congrArg Prod.fst h
    have h0 : (0 : ZMod width) = 1 := by
      have := congrArg (fun x ↦ x - v.1) h1
      simp at this
    exact zero_ne_one h0
  have hpair :
      ((torusRightEdge v).val.1 = v ∧ (torusRightEdge v).val.2 = (v.1 + 1, v.2)) ∨
      ((torusRightEdge v).val.1 = (v.1 + 1, v.2) ∧ (torusRightEdge v).val.2 = v) := by
    rcases hv_in with h1 | h1 <;> rcases hw_in with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [ManyBody.IsRegionBoundaryEdge, ha, hb]
  · simp only [ManyBody.IsRegionBoundaryEdge, ha, hb]; tauto

/-- Boundary-edge membership on a vertical torus edge `torusUpEdge v`. -/
theorem isRegionBoundaryEdge_torusUpEdge_iff (R : Finset (TorusVertex width height))
    (v : TorusVertex width height) :
    ManyBody.IsRegionBoundaryEdge R (torusUpEdge v) ↔
      (v ∈ R ∧ (v.1, v.2 + 1) ∉ R) ∨ (v ∉ R ∧ (v.1, v.2 + 1) ∈ R) := by
  have hv_in : (torusUpEdge v).val.1 = v ∨ (torusUpEdge v).val.2 = v :=
    torusUpEdge_incident v
  have hw_in : (torusUpEdge v).val.1 = (v.1, v.2 + 1) ∨
      (torusUpEdge v).val.2 = (v.1, v.2 + 1) := by
    have h := torusDownEdge_incident (v.1, v.2 + 1)
    rwa [torusDownEdge_add_one] at h
  have hne : v ≠ (v.1, v.2 + 1) := fun h ↦ by
    have h2 : v.2 = v.2 + 1 := congrArg Prod.snd h
    have h0 : (0 : ZMod height) = 1 := by
      have := congrArg (fun x ↦ x - v.2) h2
      simp at this
    exact zero_ne_one h0
  have hpair :
      ((torusUpEdge v).val.1 = v ∧ (torusUpEdge v).val.2 = (v.1, v.2 + 1)) ∨
      ((torusUpEdge v).val.1 = (v.1, v.2 + 1) ∧ (torusUpEdge v).val.2 = v) := by
    rcases hv_in with h1 | h1 <;> rcases hw_in with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [ManyBody.IsRegionBoundaryEdge, ha, hb]
  · simp only [ManyBody.IsRegionBoundaryEdge, ha, hb]; tauto

/-! ### Simple closed dual-lattice boundary structure -/

/-- A simple closed clockwise dual-lattice boundary of perimeter `P` for a torus region `R`:
`edgeEquiv` enumerates all crossing edges of `R`, `plaquette` lists the `P` distinct boundary
plaquettes, and each oriented crossing edge `edgeEquiv i` runs from `plaquette i` to
`plaquette (i + 1)`. -/
structure SimpleDualBoundary (R : Finset (TorusVertex width height)) (P : ℕ) [NeZero P] where
  /-- Clockwise enumeration of all crossing edges of `R`. -/
  edgeEquiv : Fin P ≃ {e : Edge (torusGraph width height) // ManyBody.IsRegionBoundaryEdge R e}
  /-- The `P` distinct boundary plaquettes in clockwise order. -/
  plaquette : Fin P ↪ TorusVertex width height
  /-- Edge `i` leaves `plaquette i`. -/
  tail_eq : ∀ i, czxBoundaryTailPlaquette R (edgeEquiv i).val = plaquette i
  /-- Edge `i` enters `plaquette (i + 1)`. -/
  head_eq : ∀ i, czxBoundaryHeadPlaquette R (edgeEquiv i).val = plaquette (i + 1)

namespace SimpleDualBoundary

variable {R : Finset (TorusVertex width height)} {P : ℕ} [NeZero P]

/-- Every simple dual boundary on the torus has even perimeter. -/
theorem even_perimeter (B : SimpleDualBoundary R P) : Even P := by
  have hcard : P = Fintype.card {e : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge R e} := by
    rw [← Fintype.card_fin P]
    exact Fintype.card_congr B.edgeEquiv
  rw [hcard]
  exact even_card_regionBoundaryEdges R

/-- Injectivity of `plaquette` forbids a four-valent checkerboard pinch at any boundary plaquette
`p = B.plaquette i`: the four sites surrounding `p` cannot alternate in and out of `R`. -/
theorem not_checkerboard (B : SimpleDualBoundary R P) (i : Fin P) :
    let p := B.plaquette i
    ¬ ((p.1 - 1, p.2) ∈ R ∧ p ∉ R ∧ (p.1, p.2 - 1) ∈ R ∧ (p.1 - 1, p.2 - 1) ∉ R) ∧
    ¬ ((p.1 - 1, p.2) ∉ R ∧ p ∈ R ∧ (p.1, p.2 - 1) ∉ R ∧ (p.1 - 1, p.2 - 1) ∈ R) := by
  intro p
  constructor
  · rintro ⟨hTL, hTR, hBR, hBL⟩
    let e₁ := torusUpEdge (p.1 - 1, p.2 - 1)
    let e₂ := torusUpEdge (p.1, p.2 - 1)
    have he₁ : ManyBody.IsRegionBoundaryEdge R e₁ := by
      rw [isRegionBoundaryEdge_torusUpEdge_iff]
      exact Or.inr ⟨hBL, by simpa using hTL⟩
    have he₂ : ManyBody.IsRegionBoundaryEdge R e₂ := by
      rw [isRegionBoundaryEdge_torusUpEdge_iff]
      exact Or.inl ⟨hBR, by simpa using hTR⟩
    have ht₁ : czxBoundaryTailPlaquette R e₁ = p := by
      simp [e₁, hBL]
    have ht₂ : czxBoundaryTailPlaquette R e₂ = p := by
      simp [e₂, hBR]
    have hidx : B.edgeEquiv.symm ⟨e₁, he₁⟩ = B.edgeEquiv.symm ⟨e₂, he₂⟩ := by
      apply B.plaquette.injective
      rw [← B.tail_eq, ← B.tail_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht₁, ht₂]
    have heq : e₁ = e₂ := congrArg Subtype.val (B.edgeEquiv.symm.injective hidx)
    have hv := torusUpEdge_injective heq
    have hx : p.1 - 1 = p.1 := congrArg Prod.fst hv
    have h0 : (-1 : ZMod width) = 0 := by
      have := congrArg (fun x ↦ x - p.1) hx
      simp at this
    exact neg_ne_zero.mpr one_ne_zero h0
  · rintro ⟨hTL, hTR, hBR, hBL⟩
    let e₁ := torusRightEdge (p.1 - 1, p.2)
    let e₂ := torusRightEdge (p.1 - 1, p.2 - 1)
    have he₁ : ManyBody.IsRegionBoundaryEdge R e₁ := by
      rw [isRegionBoundaryEdge_torusRightEdge_iff]
      exact Or.inr ⟨hTL, by simpa using hTR⟩
    have he₂ : ManyBody.IsRegionBoundaryEdge R e₂ := by
      rw [isRegionBoundaryEdge_torusRightEdge_iff]
      exact Or.inl ⟨hBL, by simpa using hBR⟩
    have ht₁ : czxBoundaryTailPlaquette R e₁ = p := by
      simp [e₁, hTL]
    have ht₂ : czxBoundaryTailPlaquette R e₂ = p := by
      simp [e₂, hBL]
    have hidx : B.edgeEquiv.symm ⟨e₁, he₁⟩ = B.edgeEquiv.symm ⟨e₂, he₂⟩ := by
      apply B.plaquette.injective
      rw [← B.tail_eq, ← B.tail_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht₁, ht₂]
    have heq : e₁ = e₂ := congrArg Subtype.val (B.edgeEquiv.symm.injective hidx)
    have hv := torusRightEdge_injective heq
    have hy : p.2 = p.2 - 1 := congrArg Prod.snd hv
    have h0 : (0 : ZMod height) = -1 := by
      have := congrArg (fun x ↦ x - p.2) hy
      simp at this
    exact (neg_ne_zero.mpr one_ne_zero) h0.symm

/-- Transport a `SimpleDualBoundary` along an equality of regions. -/
def congr {S : Finset (TorusVertex width height)} (h : R = S)
    (B : SimpleDualBoundary R P) : SimpleDualBoundary S P where
  edgeEquiv := B.edgeEquiv.trans
    (Equiv.subtypeEquivRight fun e ↦ ManyBody.isRegionBoundaryEdge_congr h e)
  plaquette := B.plaquette
  tail_eq i := by subst h; exact B.tail_eq i
  head_eq i := by subst h; exact B.head_eq i

private theorem czxBoundaryTailPlaquette_translate (a : ZMod width) (b : ZMod height)
    (R : Finset (TorusVertex width height)) (e : Edge (torusGraph width height)) :
    czxBoundaryTailPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) e) =
      PEPS.translate a b (czxBoundaryTailPlaquette R e) := by
  obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
  · have hmap : ManyBody.Edge.map (PEPS.translate a b) (torusRightEdge v) =
        torusRightEdge (PEPS.translate a b v) := translateEdge_torusRightEdge a b v
    change czxBoundaryTailPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (torusRightEdge v)) =
      PEPS.translate a b (czxBoundaryTailPlaquette R (torusRightEdge v))
    rw [hmap, czxBoundaryTailPlaquette_right, czxBoundaryTailPlaquette_right]
    by_cases hv : v ∈ R <;> simp [hv, PEPS.translate, translateEquiv, add_right_comm]
  · have hmap : ManyBody.Edge.map (PEPS.translate a b) (torusUpEdge v) =
        torusUpEdge (PEPS.translate a b v) := translateEdge_torusUpEdge a b v
    change czxBoundaryTailPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (torusUpEdge v)) =
      PEPS.translate a b (czxBoundaryTailPlaquette R (torusUpEdge v))
    rw [hmap, czxBoundaryTailPlaquette_up, czxBoundaryTailPlaquette_up]
    by_cases hv : v ∈ R <;> simp [hv, PEPS.translate, translateEquiv, add_right_comm]

private theorem czxBoundaryHeadPlaquette_translate (a : ZMod width) (b : ZMod height)
    (R : Finset (TorusVertex width height)) (e : Edge (torusGraph width height)) :
    czxBoundaryHeadPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) e) =
      PEPS.translate a b (czxBoundaryHeadPlaquette R e) := by
  obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
  · have hmap : ManyBody.Edge.map (PEPS.translate a b) (torusRightEdge v) =
        torusRightEdge (PEPS.translate a b v) := translateEdge_torusRightEdge a b v
    change czxBoundaryHeadPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (torusRightEdge v)) =
      PEPS.translate a b (czxBoundaryHeadPlaquette R (torusRightEdge v))
    rw [hmap, czxBoundaryHeadPlaquette_right, czxBoundaryHeadPlaquette_right]
    by_cases hv : v ∈ R <;> simp [hv, PEPS.translate, translateEquiv, add_right_comm]
  · have hmap : ManyBody.Edge.map (PEPS.translate a b) (torusUpEdge v) =
        torusUpEdge (PEPS.translate a b v) := translateEdge_torusUpEdge a b v
    change czxBoundaryHeadPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (torusUpEdge v)) =
      PEPS.translate a b (czxBoundaryHeadPlaquette R (torusUpEdge v))
    rw [hmap, czxBoundaryHeadPlaquette_up, czxBoundaryHeadPlaquette_up]
    by_cases hv : v ∈ R <;> simp [hv, PEPS.translate, translateEquiv, add_right_comm]

/-- Torus translation transports any `SimpleDualBoundary` without changing its perimeter. -/
noncomputable def translate (a : ZMod width) (b : ZMod height)
    (B : SimpleDualBoundary R P) :
    SimpleDualBoundary (Region.map (PEPS.translate a b) R) P where
  edgeEquiv := B.edgeEquiv.trans (regionBoundaryEdgeMapEquiv (PEPS.translate a b) R).symm
  plaquette := B.plaquette.trans (PEPS.translate a b).toEquiv.toEmbedding
  tail_eq i := by
    change czxBoundaryTailPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (B.edgeEquiv i).val) =
      PEPS.translate a b (B.plaquette i)
    rw [czxBoundaryTailPlaquette_translate, B.tail_eq]
  head_eq i := by
    change czxBoundaryHeadPlaquette (Region.map (PEPS.translate a b) R)
        (ManyBody.Edge.map (PEPS.translate a b) (B.edgeEquiv i).val) =
      PEPS.translate a b (B.plaquette (i + 1))
    rw [czxBoundaryHeadPlaquette_translate, B.head_eq]

end SimpleDualBoundary

end TNLean.PEPS
