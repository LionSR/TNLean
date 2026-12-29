/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.AnticommutatorBound
public import TNLean.PEPS.ParentHamiltonian.Region.RegionPhysicalGroundSpaceTransport
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import QICLean.Analysis.Order.PosSemidefCommute

/-!
# The gap of plaquette Hamiltonians close to commuting ones

On a torus of width and height at least three, a `2 × 2` plaquette shares two sites with each of
its four direct neighbours and one site with each of its four diagonal neighbours. Lower bounds
on the anticommutators of neighbouring terms with constants `(1 - Δₐ) / 8` and `(1 - Δ_d) / 8`
therefore give the gap `(Δₐ + Δ_d) / 2`, uniformly in the size of the torus. For projections the
bounds survive the deformation by `Q⁻¹ ⊗ ⋯ ⊗ Q⁻¹` with `r ≤ Q ≤ 1`, and a commuting parent
Hamiltonian keeps a gap under the deformation as long as `r ≥ 0.967`.

Source: arXiv:1010.3732, Section III, lines 1412–1449, and Appendix "Robustness of the 2D gap",
lines 2920–3033.

**Local fix (`Δ_{ij} ≤ 1`):** the deformation estimate needs `Δₐ, Δ_d ≤ 1`, which the source uses
without stating it; see `docs/paper-gaps/spc11_gap_deformation_bound.tex`.

## Main statements

* `TNLean.PEPS.torusPlaquette_gap_of_anticommutator`: the gap criterion.
* `TNLean.PEPS.torusPlaquette_gap_deform`: the gap of the deformed Hamiltonian.
* `TNLean.PEPS.torusPlaquette_gap_deform_of_commute`: the commuting case.
* `TNLean.PEPS.commutingPlaquetteGap_pos`: positivity of that bound for `r ≥ 0.967`.
* `TNLean.PEPS.torusParent_deform_gap`: the statement for PEPS and their parent Hamiltonians.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
local notation "TV" => TorusVertex width height

/-- Diagonal neighbours on the torus: both coordinates differ by one. -/
def torusDiagonalNeighbor (p q : TV) : Prop :=
  (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1) ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)

instance (p q : TV) : Decidable (torusDiagonalNeighbor p q) := by
  unfold torusDiagonalNeighbor; infer_instance

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
theorem torusDiagonalNeighbor_comm (p q : TV) :
    torusDiagonalNeighbor p q ↔ torusDiagonalNeighbor q p := by
  simp only [torusDiagonalNeighbor, or_comm]

section Geometry

variable {m : ℕ}

private theorem one_ne_zero_zmod (hm : 2 < m) : (1 : ZMod m) ≠ 0 := by
  have : Fact (1 < m) := ⟨by omega⟩
  exact one_ne_zero

private theorem two_ne_zero_zmod (hm : 2 < m) : (1 : ZMod m) + 1 ≠ 0 := fun h ↦ by
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; rw [← one_add_one_eq_two]; exact h
  exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).mp h2)) (by omega)

/-- Two consecutive points of a cycle. -/
private def segment (x : ZMod m) : Finset (ZMod m) := {x, x + 1}

private theorem card_segment (hm : 2 < m) (x : ZMod m) : (segment x).card = 2 :=
  Finset.card_pair fun h ↦ one_ne_zero_zmod hm (left_eq_add.mp h)

private theorem card_segment_inter (hm : 2 < m) {x y : ZMod m} (h : y = x + 1 ∨ x = y + 1) :
    (segment x ∩ segment y).card = 1 := by
  have key (z : ZMod m) : segment z ∩ segment (z + 1) = {z + 1} := by
    ext u
    simp only [segment, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h | h⟩
      · exact h
      · exact absurd (by rw [add_assoc] at h; exact left_eq_add.mp h) (two_ne_zero_zmod hm)
      · rfl
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  rcases h with rfl | rfl
  · rw [key, Finset.card_singleton]
  · rw [Finset.inter_comm, key, Finset.card_singleton]

private theorem segment_disjoint {x y : ZMod m} (h : x ≠ y) (h1 : y ≠ x + 1) (h2 : x ≠ y + 1) :
    Disjoint (segment x) (segment y) := by
  rw [Finset.disjoint_left]
  intro u hx hy
  simp only [segment, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · exact h hy
  · exact h2 hy
  · exact h1 hy.symm
  · exact h (add_right_cancel hy)

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private theorem plaquette_eq_product (p : TV) :
    torusLabelledPlaquetteRegion p = segment p.1 ×ˢ segment p.2 := by
  ext v
  simp only [mem_torusLabelledPlaquetteRegion_iff, Finset.mem_product, segment,
    Finset.mem_insert, Finset.mem_singleton]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private theorem plaquette_inter (p q : TV) :
    torusLabelledPlaquetteRegion p ∩ torusLabelledPlaquetteRegion q =
      (segment p.1 ∩ segment q.1) ×ˢ (segment p.2 ∩ segment q.2) := by
  rw [plaquette_eq_product, plaquette_eq_product, Finset.product_inter_product]

omit [NeZero width] [NeZero height] in
/-- Directly adjacent plaquettes share two sites.
Source: arXiv:1010.3732, lines 2929–2931. -/
theorem card_plaquette_inter_of_adj (hw : 2 < width) (hh : 2 < height) {p q : TV}
    (h : (torusGraph width height).Adj p q) :
    (torusLabelledPlaquetteRegion p ∩ torusLabelledPlaquetteRegion q).card = 2 := by
  rw [plaquette_inter, Finset.card_product]
  rcases h with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · rw [h2, Finset.inter_self, card_segment hh, card_segment_inter hw (by tauto)]
  · rw [h1, Finset.inter_self, card_segment hw, card_segment_inter hh (by tauto)]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- Diagonally adjacent plaquettes share one site.
Source: arXiv:1010.3732, lines 2931–2933. -/
theorem card_plaquette_inter_of_diagonal (hw : 2 < width) (hh : 2 < height) {p q : TV}
    (h : torusDiagonalNeighbor p q) :
    (torusLabelledPlaquetteRegion p ∩ torusLabelledPlaquetteRegion q).card = 1 := by
  rw [plaquette_inter, Finset.card_product, card_segment_inter hw h.1, card_segment_inter hh h.2]

omit [NeZero width] [NeZero height] in
/-- Plaquettes that are not neighbours are disjoint. -/
theorem disjoint_plaquette_of_not_neighbor {p q : TV} (hpq : p ≠ q)
    (ha : ¬ (torusGraph width height).Adj p q) (hd : ¬ torusDiagonalNeighbor p q) :
    Disjoint (torusLabelledPlaquetteRegion p) (torusLabelledPlaquetteRegion q) := by
  rw [plaquette_eq_product, plaquette_eq_product, Finset.disjoint_product]
  by_contra hcon
  rw [not_or] at hcon
  have near {k : ℕ} {x y : ZMod k} (h : ¬ Disjoint (segment x) (segment y)) :
      x = y ∨ (y = x + 1 ∨ x = y + 1) := by
    by_contra hn
    push Not at hn
    exact h (segment_disjoint hn.1 hn.2.1 hn.2.2)
  rcases near hcon.1 with h1 | h1 <;> rcases near hcon.2 with h2 | h2
  · exact hpq (Prod.ext h1 h2)
  · exact ha (Or.inr ⟨h1, by tauto⟩)
  · exact ha (Or.inl ⟨h2, by tauto⟩)
  · exact hd ⟨h1, h2⟩

private theorem card_cyclic_neighbors [NeZero m] (hm : 2 < m) (x : ZMod m) :
    (Finset.univ.filter fun y : ZMod m ↦ y = x + 1 ∨ x = y + 1).card = 2 := by
  have : (Finset.univ.filter fun y : ZMod m ↦ y = x + 1 ∨ x = y + 1) = {x + 1, x - 1} := by
    ext y
    simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton,
      eq_sub_iff_add_eq, eq_comm (a := x)]
  rw [this, Finset.card_pair]
  intro h
  refine two_ne_zero_zmod hm ?_
  rw [eq_sub_iff_add_eq, add_assoc] at h
  exact add_eq_left.mp h

/-- Every plaquette has four direct neighbours. -/
theorem card_adj_plaquette (hw : 2 < width) (hh : 2 < height) (p : TV) :
    (Finset.univ.filter fun q ↦ (torusGraph width height).Adj p q).card = 4 := by
  have hs : (Finset.univ.filter fun q ↦ (torusGraph width height).Adj p q) =
      ((Finset.univ.filter fun y : ZMod width ↦ y = p.1 + 1 ∨ p.1 = y + 1) ×ˢ {p.2}) ∪
        ({p.1} ×ˢ Finset.univ.filter fun y : ZMod height ↦ y = p.2 + 1 ∨ p.2 = y + 1) := by
    ext q
    rw [Finset.mem_filter]
    simp only [torusGraph, torusHorizontalNeighbor, torusVerticalNeighbor, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    rw [eq_comm (a := q.2) (b := p.2), eq_comm (a := q.1) (b := p.1),
      eq_comm (a := q.1) (b := p.1 + 1), eq_comm (a := q.2) (b := p.2 + 1),
      eq_comm (a := p.1) (b := q.1 + 1), eq_comm (a := p.2) (b := q.2 + 1)]
    tauto
  rw [hs, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    card_cyclic_neighbors hw, card_cyclic_neighbors hh, Finset.card_singleton,
    Finset.card_singleton]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_filter_univ, Finset.mem_singleton] at h1 h2
  obtain ⟨rfl, -⟩ := h2
  exact one_ne_zero_zmod hw (by rcases h1.1 with h | h <;> exact left_eq_add.mp h)

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- Every plaquette has four diagonal neighbours. -/
theorem card_diagonal_plaquette (hw : 2 < width) (hh : 2 < height) (p : TV) :
    (Finset.univ.filter fun q : TV ↦ torusDiagonalNeighbor p q).card = 4 := by
  have hs : (Finset.univ.filter fun q : TV ↦ torusDiagonalNeighbor p q) =
      (Finset.univ.filter fun y : ZMod width ↦ y = p.1 + 1 ∨ p.1 = y + 1) ×ˢ
        Finset.univ.filter fun y : ZMod height ↦ y = p.2 + 1 ∨ p.2 = y + 1 := by
    ext q
    rw [Finset.mem_filter]
    simp only [torusDiagonalNeighbor, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
  rw [hs, Finset.card_product, card_cyclic_neighbors hw, card_cyclic_neighbors hh]

omit [NeZero width] [NeZero height] in
theorem not_diagonal_of_adj (hw : 2 < width) (hh : 2 < height) {p q : TV}
    (h : (torusGraph width height).Adj p q) : ¬ torusDiagonalNeighbor p q := fun hd ↦ by
  have := card_plaquette_inter_of_adj hw hh h
  rw [card_plaquette_inter_of_diagonal hw hh hd] at this
  omega

end Geometry

section Gap

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of matrices, one on the four sites of each plaquette. -/
abbrev PlaquetteTerms (width height : ℕ) (α : Type*) :=
  (p : TorusVertex width height) →
    Matrix (ManyBody.RegionConfig (fun _ : TorusVertex width height ↦ α)
        (torusLabelledPlaquetteRegion p))
      (ManyBody.RegionConfig (fun _ : TorusVertex width height ↦ α)
        (torusLabelledPlaquetteRegion p)) ℂ

/-- The term of the plaquette `p` as an operator on the whole torus. -/
def plaquetteTerm (K : PlaquetteTerms width height α) (p : TV) : Matrix (TV → α) (TV → α) ℂ :=
  ManyBody.place (X := fun _ ↦ α) (torusLabelledPlaquetteRegion p) (K p)

/-- **Gap criterion on the square lattice.** Let `0 ≤ K_p ≤ K_p²`, and suppose that
`h_p h_q + h_q h_p ≥ -(1 - Δ)/8 (h_p + h_q)` with `Δ = Δₐ` for directly and `Δ = Δ_d` for
diagonally adjacent plaquettes. Then every eigenvalue of `∑ₚ h_p` is `0` or at least
`(Δₐ + Δ_d) / 2`, for all tori of width and height at least three.
Source: arXiv:1010.3732, lines 1412–1437 and 2923–2950. -/
theorem torusPlaquette_gap_of_anticommutator (hw : 2 < width) (hh : 2 < height)
    {K : PlaquetteTerms width height α} (h0 : ∀ p, 0 ≤ K p) (hsq : ∀ p, K p ≤ K p * K p)
    {Δa Δd : ℝ}
    (ha : ∀ p q, (torusGraph width height).Adj p q →
      0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        ((1 - Δa) / 8) • (plaquetteTerm K p + plaquetteTerm K q))
    (hd : ∀ p q, torusDiagonalNeighbor p q →
      0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        ((1 - Δd) / 8) • (plaquetteTerm K p + plaquetteTerm K q))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (toEuclideanLin (∑ p, plaquetteTerm K p)) μ) :
    μ = 0 ∨ (((Δa + Δd) / 2 : ℝ) : ℂ) ≤ μ := by
  have hpos (p : TV) : 0 ≤ plaquetteTerm K p :=
    Matrix.nonneg_iff_posSemidef.mpr
      (ManyBody.posSemidef_place (Matrix.nonneg_iff_posSemidef.mp (h0 p)))
  refine eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self
    (Finset.sum_nonneg fun p _ ↦ hpos p) ?_ hμ
  let c (p q : TV) : ℝ := if (torusGraph width height).Adj p q then (1 - Δa) / 8 else
    if torusDiagonalNeighbor p q then (1 - Δd) / 8 else 0
  refine smul_sum_le_sum_mul_sum hpos (fun p ↦ ?_) (c := c) (fun p q ↦ ?_) (fun p q hpq ↦ ?_)
    (fun p ↦ ?_)
  · rw [plaquetteTerm, ← ManyBody.place_mul]
    exact ManyBody.place_le_place (hsq p)
  · simp only [c, SimpleGraph.adj_comm, torusDiagonalNeighbor_comm p q]
  · by_cases h1 : (torusGraph width height).Adj p q
    · simpa only [c, h1, ite_true] using ha p q h1
    · by_cases h2 : torusDiagonalNeighbor p q
      · simpa only [c, h1, h2, ite_true, ite_false] using hd p q h2
      · have hcomm : Commute (plaquetteTerm K p) (plaquetteTerm K q) :=
          ManyBody.commute_of_mem_supportedOperators_of_disjoint
            (ManyBody.place_mem_supportedOperators _) (ManyBody.place_mem_supportedOperators _)
            (disjoint_plaquette_of_not_neighbor hpq h1 h2)
        have hprod : 0 ≤ plaquetteTerm K p * plaquetteTerm K q :=
          Matrix.nonneg_iff_posSemidef.mpr
            ((Matrix.nonneg_iff_posSemidef.mp (hpos p)).mul_of_commute
              (Matrix.nonneg_iff_posSemidef.mp (hpos q)) hcomm.eq)
        simp only [c, h1, h2, ite_false, zero_smul, add_zero, ← hcomm.eq]
        exact add_nonneg hprod hprod
  · refine le_of_eq ?_
    have hc (q : TV) : c p q =
        (if (torusGraph width height).Adj p q then (1 - Δa) / 8 else 0) +
          if torusDiagonalNeighbor p q then (1 - Δd) / 8 else 0 := by
      by_cases h1 : (torusGraph width height).Adj p q
      · simp only [c, h1, not_diagonal_of_adj hw hh h1, ite_true, ite_false, add_zero]
      · simp only [c, h1, ite_false, zero_add]
    have hself : c p p = 0 := by
      have hdp : ¬ torusDiagonalNeighbor p p := fun h ↦
        one_ne_zero_zmod hw (by rcases h.1 with h | h <;> exact left_eq_add.mp h)
      simp only [c, SimpleGraph.irrefl, hdp, ite_false]
    rw [Finset.filter_ne', Finset.sum_erase _ hself]
    simp only [hc, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      card_adj_plaquette hw hh p, card_diagonal_plaquette hw hh p, nsmul_eq_mul]
    push_cast
    ring

/-- The lower bound `(Δₐ(μ) + Δ_d(μ)) / 2` on the gap of the deformed Hamiltonian, where
`Δₐ(μ) = μ² Δₐ + 1 + 7 μ² - 8 μ⁴` and `Δ_d(μ) = μ³ Δ_d + 1 + 7 μ³ - 8 μ⁴`.
Source: arXiv:1010.3732, lines 3018–3022, with `a = b = 2` and `a = 3`, `b = 1`. -/
def deformedPlaquetteGap (Δa Δd μ : ℝ) : ℝ :=
  ((μ ^ 2 * Δa + (1 + 7 * μ ^ 2 - 8 * μ ^ 4)) + (μ ^ 3 * Δd + (1 + 7 * μ ^ 3 - 8 * μ ^ 4))) / 2

omit [DecidableEq α] in
private theorem mul_self_le_of_le_one [DecidableEq α] {R : Matrix α α ℂ} (h0 : 0 ≤ R)
    (h1 : R ≤ 1) : R * R ≤ 1 := by
  have hR : star R = R := (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian.eq
  have e1 := star_left_conjugate_nonneg (sub_nonneg.mpr h1) R
  have e2 := star_left_conjugate_nonneg h0 (1 - R)
  rw [hR] at e1
  rw [star_sub, star_one, hR] at e2
  refine le_trans (sub_nonneg.mp ((add_nonneg e1 e2).trans_eq ?_)) h1
  noncomm_ring

/-- If `r ≤ R ≤ 1` with `r > 0`, then `1 ≤ (R⁻¹)² ≤ r⁻²`.
Source: arXiv:1010.3732, lines 2976–2985. -/
theorem one_le_inv_mul_inv_le {R : Matrix α α ℂ} {r : ℝ} (hr : 0 < r) (h1 : r • 1 ≤ R)
    (h2 : R ≤ 1) :
    R⁻¹.IsHermitian ∧ 1 ≤ R⁻¹ * R⁻¹ ∧ R⁻¹ * R⁻¹ ≤ (r ^ 2)⁻¹ • 1 := by
  have h0 : 0 ≤ R := (smul_nonneg hr.le zero_le_one).trans h1
  have hH : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian
  have hdef : R.PosDef := by
    have := (Matrix.PosDef.one (n := α) (R := ℂ)).smul (a := r) hr
    simpa using this.add_posSemidef (Matrix.le_iff.mp h1)
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hdef.isUnit
  have hTR : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hRT : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hT : R⁻¹.IsHermitian := hH.inv
  have hconj (M : Matrix α α ℂ) (hM : 0 ≤ M) : 0 ≤ R⁻¹ * M * R⁻¹ := by
    have := star_left_conjugate_nonneg hM R⁻¹
    rwa [star_eq_conjTranspose, hT.eq] at this
  have hRR : R⁻¹ * (R * R) * R⁻¹ = 1 := by
    rw [← mul_assoc, hTR, one_mul, hRT]
  refine ⟨hT, sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · refine (hconj _ (sub_nonneg.mpr (mul_self_le_of_le_one h0 h2))).trans_eq ?_
    rw [mul_sub, sub_mul, hRR, mul_one]
  · have hsq : 0 ≤ (r ^ 2)⁻¹ • (R * R) - 1 := by
      have e1 := star_mul_self_nonneg (R - r • 1)
      have hs : star (R - r • 1) = R - r • 1 := by
        rw [star_sub, star_smul, star_one, star_trivial r, star_eq_conjTranspose, hH.eq]
      rw [hs] at e1
      have e2 := smul_nonneg (inv_nonneg.mpr (sq_nonneg r))
        (add_nonneg e1 (smul_nonneg (by linarith : 0 ≤ 2 * r) (sub_nonneg.mpr h1)))
      refine e2.trans_eq ?_
      have e3 : (R - r • 1) * (R - r • 1) + (2 * r) • (R - r • 1) =
          R * R - (r ^ 2) • (1 : Matrix α α ℂ) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub,
          smul_smul, two_mul, add_smul]
        rw [pow_two]
        module
      rw [e3, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    refine (hconj _ hsq).trans_eq ?_
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hRR, mul_one]

/-- **Robustness of the gap.** Let the plaquette terms be projections satisfying the
anticommutator bounds with `Δₐ, Δ_d ≤ 1`, and let `r ≤ R ≤ 1` with `r > 0`. Then every eigenvalue
of the Hamiltonian deformed by `R⁻¹ ⊗ ⋯ ⊗ R⁻¹` is `0` or at least
`deformedPlaquetteGap Δₐ Δ_d r⁻²`. Source: arXiv:1010.3732, lines 2951–3022. -/
theorem torusPlaquette_gap_deform (hw : 2 < width) (hh : 2 < height)
    {K : PlaquetteTerms width height α} (hK : ∀ p, (K p).IsHermitian)
    (hP : ∀ p, K p * K p = K p) {Δa Δd : ℝ} (hΔa : Δa ≤ 1) (hΔd : Δd ≤ 1)
    (ha : ∀ p q, (torusGraph width height).Adj p q →
      0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        ((1 - Δa) / 8) • (plaquetteTerm K p + plaquetteTerm K q))
    (hd : ∀ p q, torusDiagonalNeighbor p q →
      0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        ((1 - Δd) / 8) • (plaquetteTerm K p + plaquetteTerm K q))
    {R : Matrix α α ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hR1 : r • 1 ≤ R) (hR2 : R ≤ 1) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin
      (∑ p, plaquetteTerm
        (fun p ↦ conjProduct (fun _ ↦ R⁻¹) (torusLabelledPlaquetteRegion p) (K p)) p)) μ) :
    μ = 0 ∨ ((deformedPlaquetteGap Δa Δd (r ^ 2)⁻¹ : ℝ) : ℂ) ≤ μ := by
  obtain ⟨hT, hT1, hT2⟩ := one_le_inv_mul_inv_le hr hR1 hR2
  set ν := (r ^ 2)⁻¹ with hν
  have hν1 : 1 ≤ ν := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hr.le hr1)
  have hν0 : 0 ≤ ν := zero_le_one.trans hν1
  have hKpos (p : TV) : 0 ≤ K p := by
    have := star_mul_self_nonneg (K p)
    rwa [star_eq_conjTranspose, (hK p).eq, hP p] at this
  let K' : PlaquetteTerms width height α :=
    fun p ↦ conjProduct (fun _ ↦ R⁻¹) (torusLabelledPlaquetteRegion p) (K p)
  have hK'0 (p : TV) : 0 ≤ K' p := conjProduct_nonneg (fun _ ↦ hT) (hKpos p)
  have hK'pos (p : TV) : 0 ≤ plaquetteTerm K' p :=
    Matrix.nonneg_iff_posSemidef.mpr
      (ManyBody.posSemidef_place (Matrix.nonneg_iff_posSemidef.mp (hK'0 p)))
  have hcard (p : TV) : (torusLabelledPlaquetteRegion p).card = 4 :=
    torusLabelledPlaquetteRegion_card p
  have hsdiff (p q : TV) {b : ℕ}
      (h : (torusLabelledPlaquetteRegion p ∩ torusLabelledPlaquetteRegion q).card = b) :
      (torusLabelledPlaquetteRegion p \ torusLabelledPlaquetteRegion q).card ≤ 4 - b := by
    have := Finset.card_sdiff_add_card_inter (torusLabelledPlaquetteRegion p)
      (torusLabelledPlaquetteRegion q)
    rw [hcard] at this
    omega
  have key (p q : TV) {c : ℝ} (hc : 0 ≤ c) {b : ℕ}
      (hb : (torusLabelledPlaquetteRegion p ∩ torusLabelledPlaquetteRegion q).card = b)
      (h : 0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        c • (plaquetteTerm K p + plaquetteTerm K q)) :
      0 ≤ plaquetteTerm K' p * plaquetteTerm K' q + plaquetteTerm K' q * plaquetteTerm K' p +
        (ν ^ (4 - b) * (c + ν ^ b - 1)) • (plaquetteTerm K' p + plaquetteTerm K' q) := by
    -- For projections the bound with `c = 1` always holds, so `c ≤ 1` may be assumed.
    have h1 : 0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        min c 1 • (plaquetteTerm K p + plaquetteTerm K q) := by
      rcases le_total c 1 with hc1 | hc1
      · rwa [min_eq_left hc1]
      · have hH (s : TV) : (plaquetteTerm K s).IsHermitian := ManyBody.isHermitian_place (hK s)
        have hPP (s : TV) : plaquetteTerm K s * plaquetteTerm K s = plaquetteTerm K s := by
          rw [plaquetteTerm, ← ManyBody.place_mul, hP]
        refine (star_mul_self_nonneg (plaquetteTerm K p + plaquetteTerm K q)).trans_eq ?_
        rw [star_eq_conjTranspose, conjTranspose_add, (hH p).eq, (hH q).eq, min_eq_right hc1,
          mul_add, add_mul, add_mul, hPP, hPP, one_smul]
        abel
    refine (anticommutator_place_deform_nonneg (hK p) (hP p) (hK q) (hP q) (fun _ ↦ hT) hν1
      (le_min hc zero_le_one) (fun _ ↦ hT1) (fun _ ↦ hT2) (hsdiff p q hb)
      (hsdiff q p (by rwa [Finset.inter_comm])) hb.le h1).trans (add_le_add_right
        (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hν0 _))
          (add_nonneg (hK'pos p) (hK'pos q))) _)
    nlinarith [min_le_left c 1, mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hν1 (n := b)))
      (sub_nonneg.mpr (min_le_right c 1))]
  refine torusPlaquette_gap_of_anticommutator hw hh
    (Δa := ν ^ 2 * Δa + (1 + 7 * ν ^ 2 - 8 * ν ^ 4))
    (Δd := ν ^ 3 * Δd + (1 + 7 * ν ^ 3 - 8 * ν ^ 4))
    hK'0 (fun p ↦ conjProduct_le_mul_self (fun _ ↦ hT) hν0 (fun _ ↦ hT1) (fun _ ↦ hT2)
      (hK p) (hP p)) (fun p q h ↦ ?_)
    (fun p q h ↦ ?_) hμ
  · have := key p q (by linarith) (card_plaquette_inter_of_adj hw hh h) (ha p q h)
    have e : (1 - (ν ^ 2 * Δa + (1 + 7 * ν ^ 2 - 8 * ν ^ 4))) / 8 =
        ν ^ 2 * ((1 - Δa) / 8 + ν ^ 2 - 1) := by ring
    rw [e]
    exact this
  · have := key p q (by linarith) (card_plaquette_inter_of_diagonal hw hh h) (hd p q h)
    have e : (1 - (ν ^ 3 * Δd + (1 + 7 * ν ^ 3 - 8 * ν ^ 4))) / 8 =
        ν ^ 3 * ((1 - Δd) / 8 + ν ^ 1 - 1) := by ring
    rw [e]
    exact this

/-- The gap bound `1 + 4 μ² (1 + μ - 2 μ²)` for commuting terms.
Source: arXiv:1010.3732, lines 3026–3030. -/
theorem deformedPlaquetteGap_one_one (μ : ℝ) :
    deformedPlaquetteGap 1 1 μ = 1 + 4 * μ ^ 2 * (1 + μ - 2 * μ ^ 2) := by
  rw [deformedPlaquetteGap]
  ring

/-- The gap bound for commuting terms is positive as long as `r ≥ 0.967`.
Source: arXiv:1010.3732, lines 1445–1447 and 3031–3033. -/
theorem commutingPlaquetteGap_pos {r : ℝ} (hr : 0.967 ≤ r) :
    0 < deformedPlaquetteGap 1 1 (r ^ 2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hx : 0.935 < r ^ 2 := by nlinarith
  have hy : 0.8743 < (r ^ 2) ^ 2 := by nlinarith
  have hpoly : 0 < (r ^ 2) ^ 4 + 4 * (r ^ 2) ^ 2 + 4 * r ^ 2 - 8 := by nlinarith
  have heq : deformedPlaquetteGap 1 1 (r ^ 2)⁻¹ =
      ((r ^ 2) ^ 4 + 4 * (r ^ 2) ^ 2 + 4 * r ^ 2 - 8) / (r ^ 2) ^ 4 := by
    rw [deformedPlaquetteGap_one_one]
    field_simp
    ring
  rw [heq]
  positivity

/-- **Deformations of commuting plaquette Hamiltonians.** If the plaquette terms are commuting
projections and `r ≤ R ≤ 1` with `r > 0`, every eigenvalue of the Hamiltonian deformed by
`R⁻¹ ⊗ ⋯ ⊗ R⁻¹` is `0` or at least `1 + 4 μ² (1 + μ - 2 μ²)` with `μ = r⁻²`.
Source: arXiv:1010.3732, lines 3024–3030. -/
theorem torusPlaquette_gap_deform_of_commute (hw : 2 < width) (hh : 2 < height)
    {K : PlaquetteTerms width height α} (hK : ∀ p, (K p).IsHermitian)
    (hP : ∀ p, K p * K p = K p) (hcomm : ∀ p q, Commute (plaquetteTerm K p) (plaquetteTerm K q))
    {R : Matrix α α ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR1 : r • 1 ≤ R) (hR2 : R ≤ 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (toEuclideanLin
      (∑ p, plaquetteTerm
        (fun p ↦ conjProduct (fun _ ↦ R⁻¹) (torusLabelledPlaquetteRegion p) (K p)) p)) μ) :
    μ = 0 ∨ ((deformedPlaquetteGap 1 1 (r ^ 2)⁻¹ : ℝ) : ℂ) ≤ μ := by
  have hpos (p : TV) : (plaquetteTerm K p).PosSemidef := by
    refine ManyBody.posSemidef_place ?_
    have := posSemidef_conjTranspose_mul_self (K p)
    rwa [(hK p).eq, hP p] at this
  have hpair (p q : TV) :
      0 ≤ plaquetteTerm K p * plaquetteTerm K q + plaquetteTerm K q * plaquetteTerm K p +
        ((1 - 1) / 8 : ℝ) • (plaquetteTerm K p + plaquetteTerm K q) := by
    rw [sub_self, zero_div, zero_smul, add_zero]
    exact add_nonneg
      (Matrix.nonneg_iff_posSemidef.mpr ((hpos p).mul_of_commute (hpos q) (hcomm p q).eq))
      (Matrix.nonneg_iff_posSemidef.mpr ((hpos q).mul_of_commute (hpos p) (hcomm q p).eq))
  exact torusPlaquette_gap_deform hw hh hK hP le_rfl le_rfl (fun p q _ ↦ hpair p q)
    (fun p q _ ↦ hpair p q) hr hr1 hR1 hR2 hμ

end Gap

section PEPS

variable {d : ℕ}

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- For Hermitian physical maps with matrices `R v`, the parent interaction deformed by the inverse
adjoints is the conjugate by the product of the `(R v)⁻¹`. -/
theorem deformedRegionInteraction_eq_conjProduct {W : Type*} [LinearOrder W]
    (D : Finset W) (E : W → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hE : ∀ v, (LinearMap.toMatrix' (E v).toLinearMap).IsHermitian)
    (K : Matrix (RegionPhysicalConfig (d := d) D) (RegionPhysicalConfig (d := d) D) ℂ) :
    deformedRegionInteraction D E K =
      conjProduct (fun v ↦ (LinearMap.toMatrix' (E v).toLinearMap)⁻¹) D K := by
  have hinv (v : W) : (LinearMap.toMatrix' (E v).toLinearMap)⁻¹ =
      LinearMap.toMatrix' (E v).symm.toLinearMap := by
    refine inv_eq_right_inv ?_
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hQ : LinearMap.toMatrix' (regionPhysicalEquiv D E).symm.toLinearMap =
      piKronecker fun v : {v // v ∈ D} ↦ (LinearMap.toMatrix' (E v).toLinearMap)⁻¹ := by
    simp only [hinv]
    exact Matrix.toMatrix'_mulVecLin
      (regionPhysicalProductMatrix D fun v ↦ LinearMap.toMatrix' (E v).symm.toLinearMap)
  have hH := IsHermitian.piKronecker fun v : {v // v ∈ D} ↦ (hE v).inv
  simp only [deformedRegionInteraction, conjProduct, hQ, hH.eq]

/-- The path `Q_γ = (1 - γ) + γ Q` of physical maps lies between `q` and `1` when `Q` does.
Source: arXiv:1010.3732, lines 2960–2962 and 2976–2981. -/
theorem physicalPath_bounds {Q : Matrix (Fin d) (Fin d) ℂ} {q : ℝ} (hq1 : q ≤ 1)
    (h1 : q • 1 ≤ Q) (h2 : Q ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    q • 1 ≤ (1 - γ) • 1 + γ • Q ∧ (1 - γ) • 1 + γ • Q ≤ 1 := by
  constructor
  · calc q • (1 : Matrix (Fin d) (Fin d) ℂ) = (1 - γ) • q • 1 + γ • q • 1 := by module
      _ ≤ _ := add_le_add (smul_le_smul_of_nonneg_left
          ((smul_le_smul_of_nonneg_right hq1 zero_le_one).trans_eq (one_smul ℝ _))
          (sub_nonneg.mpr hγ1)) (smul_le_smul_of_nonneg_left h1 hγ0)
  · calc (1 - γ) • 1 + γ • Q ≤ (1 - γ) • 1 + γ • 1 :=
          add_le_add_right (smul_le_smul_of_nonneg_left h2 hγ0) _
      _ = 1 := by module

/-- **PEPS close to a commuting point are gapped.** Let `A` be a PEPS on a torus of width and
height at least three whose `2 × 2` parent interactions are commuting projections, let `Q` be a
physical matrix with `0.967 ≤ Q ≤ 1`, and let `γ ∈ [0, 1]`. The interactions deformed by the
inverse of `Q_γ = (1 - γ) + γ Q` are parent interactions of the PEPS with `Q_γ` applied to every
site, and every nonzero eigenvalue of their sum is at least
`1 + 4 μ² (1 + μ - 2 μ²) > 0` with `μ = 0.967⁻²`, independently of the size of the torus. For
pairs of neighbours on a degree-four graph, the bound for injective tensors in
`TNLean.PEPS.isGapped_edgeParent_of_gram_near_one` requires a ratio above `√(3/7)`.
Source: arXiv:1010.3732, lines 1439–1449 and 3024–3033. -/
theorem torusParent_deform_gap (hw : 2 < width) (hh : 2 < height)
    (A : Tensor (torusGraph width height) d) {K : PlaquetteTerms width height (Fin d)}
    (hK : ∀ p, IsRegionParentInteraction A (torusLabelledPlaquetteRegion p) (K p))
    (hP : ∀ p, K p * K p = K p) (hcomm : ∀ p q, Commute (plaquetteTerm K p) (plaquetteTerm K q))
    {Q : Matrix (Fin d) (Fin d) ℂ} (h1 : (0.967 : ℝ) • 1 ≤ Q) (h2 : Q ≤ 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (E : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hE : LinearMap.toMatrix' E.toLinearMap = (1 - γ) • 1 + γ • Q) :
    (∀ p, IsRegionParentInteraction (physicalDeform A fun _ ↦ (1 - γ) • 1 + γ • Q)
        (torusLabelledPlaquetteRegion p)
        (deformedRegionInteraction (torusLabelledPlaquetteRegion p) (fun _ ↦ E) (K p))) ∧
      0 < deformedPlaquetteGap 1 1 ((0.967 : ℝ) ^ 2)⁻¹ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (∑ p, plaquetteTerm (fun p ↦
          deformedRegionInteraction (torusLabelledPlaquetteRegion p) (fun _ ↦ E) (K p)) p)) μ →
        μ = 0 ∨ ((deformedPlaquetteGap 1 1 ((0.967 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) ≤ μ := by
  obtain ⟨hb1, hb2⟩ := physicalPath_bounds (by norm_num) h1 h2 hγ0 hγ1
  have hH : (LinearMap.toMatrix' E.toLinearMap).IsHermitian := by
    rw [hE]
    exact (Matrix.nonneg_iff_posSemidef.mp
      ((smul_nonneg (by norm_num) zero_le_one).trans hb1)).isHermitian
  refine ⟨fun p ↦ ?_, commutingPlaquetteGap_pos le_rfl, fun μ hμ ↦ ?_⟩
  · have := (hK p).physicalDeform A (torusLabelledPlaquetteRegion p) fun _ ↦ E
    rwa [hE] at this
  · simp only [deformedRegionInteraction_eq_conjProduct _ (fun _ ↦ E) fun _ ↦ hH, hE] at hμ
    exact torusPlaquette_gap_deform_of_commute hw hh (fun p ↦ (hK p).1.isHermitian) hP hcomm
      (by norm_num) (by norm_num) hb1 hb2 hμ

end PEPS

end TNLean.PEPS
