/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Information.AngularInformationBound
public import TNLean.PEPS.Approximation.Information.AngularSingleScaleReset
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Angular information from the cell bound and the reset

Proposition 3.4 of the polynomial-PEPS manuscript uses the Hamiltonian only through two
estimates: the cell bound of Lemma 3.2 (`SquareCellInformationBound`) and the information reset of
Lemma 3.3 (`SquareResetBound`). This module proves it for every family of unit states with these
two estimates, `angularInformation_of_bounds` and `isAngularScale_of_bounds`. They give one
logarithmic lower scale that works at every annulus, and the finite annular induction then bounds
the mutual information of the original physical regions.

All constants are named and chosen before the system size, state, marked points, regions and
scale. With `a' = min(a, 1) / 200` and `d = a' / 8`, the slope is `max(1, 12 C_p / a', 1 / d)` for
the reset width `C_p`; at the range-one reset width it is `angularScale J Δ a p`, which equals
`2400 C_p / min(a, 1)`. The proposition for gapped ground states is in
`TNLean.PEPS.Approximation.Information.AngularInformationFromGap`.

Source: polynomial-PEPS manuscript, Proposition 3.4 (`prop:angular`),
`02-information.tex`, lines 635–785, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (Config Qudits)
open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace SquareLatticeVertex SquareInteraction)

namespace TNLean.PEPS.Approximation

/-- The padding coefficient `a' = min(a, 1) / 200` of the proof of Proposition 3.4, which
satisfies `a' < min(a / 100, 1 / 100)`.

Source: polynomial-PEPS manuscript, `02-information.tex`, lines 662–664. -/
noncomputable def angularMargin (a : ℝ) : ℝ := min a 1 / 200

/-- The cell-side coefficient `d = a' / 8` of the proof of Proposition 3.4, with
`a' = angularMargin a`; it satisfies `0 < d < a' / 4`.

Source: polynomial-PEPS manuscript, `02-information.tex`, lines 663–664. -/
noncomputable def angularCellSide (a : ℝ) : ℝ := angularMargin a / 8

/-- For `a > 0`, the margin `a' = angularMargin a` and the cell side `d = angularCellSide a`
satisfy `0 < a' < a / 100` and `0 < d < a' / 4`, with `d ≤ 1`.

Source: polynomial-PEPS manuscript, `02-information.tex`, lines 662–664. -/
theorem angularMargin_cellSide_bounds {a : ℝ} (ha : 0 < a) :
    0 < angularMargin a ∧ angularMargin a < a / 100 ∧ 0 < angularCellSide a ∧
      angularCellSide a < angularMargin a / 4 ∧ angularCellSide a ≤ 1 := by
  have ha' : 0 < angularMargin a := div_pos (lt_min ha zero_lt_one) (by norm_num)
  have ha'1 : angularMargin a ≤ 1 / 200 :=
    div_le_div_of_nonneg_right (min_le_right a 1) (by norm_num)
  exact ⟨ha', show min a 1 / 200 < a / 100 by linarith [min_le_left a 1],
    div_pos ha' (by norm_num), div_lt_div_of_pos_left ha' (by norm_num) (by norm_num),
    show angularMargin a / 8 ≤ 1 by linarith⟩

/-- The bound `(m₀ + 1)(2 ⌈(max(A₀, 2) + 3a'/2) / d⌉ + 3)²` on the number of new cells at one
annular scale, with `a' = angularMargin a` and `d = angularCellSide a`.

Source: polynomial-PEPS manuscript, `02-information.tex`, lines 685–689 and 713–716. -/
noncomputable def angularCellCount (a A₀ : ℝ) (m₀ : ℕ) : ℕ :=
  (m₀ + 1) * (2 * ⌈(max A₀ 2 + (3 / 2) * angularMargin a) / angularCellSide a⌉₊ + 3) ^ 2

/-- **The slope `D` of Proposition 3.4:**
`D = max(1, 12 C_p / a', 1 / d)` with the reset width `C_p = resetWidth J Δ p` of Lemma 3.3,
`a' = angularMargin a` and `d = angularCellSide a`. For `J ≥ 0`, `Δ > 0`, `a > 0` and `p > 0`
it equals `2400 C_p / min(a, 1)`. It does not depend on the collar or
amplification constants, nor on `A₀` and `m₀`.

Source: polynomial-PEPS manuscript, Proposition 3.4, `02-information.tex`, lines 638 and
751–755. -/
noncomputable def angularScale (J Δ a p : ℝ) : ℝ :=
  angularCellResetSlope (resetWidth J Δ p) (angularMargin a) (angularCellSide a)

/-- The slope of Proposition 3.4 is at least one. -/
theorem one_le_angularScale (J Δ a p : ℝ) : 1 ≤ angularScale J Δ a p :=
  one_le_angularCellResetSlope _ _ _

/-- The slope of Proposition 3.4 is positive. -/
theorem angularScale_pos (J Δ a p : ℝ) : 0 < angularScale J Δ a p :=
  zero_lt_one.trans_le (one_le_angularScale J Δ a p)

/-- **Proposition 3.4 for a family of unit states with the two estimates.** If the states of
`G` are unit vectors and satisfy the cell bound with constants `C₁ > 0`, `K ≥ 0` at the
clearance coefficient of `a' = angularMargin a`, `d = angularCellSide a`, and the reset bound
with width `C_p > 0` and threshold `L₀`, then every slope
`D ≥ angularCellResetSlope C_p a' d` and every threshold
`L₁ ≥ max (angularCellResetThreshold a' d C_p C₁ (angularCellCount a A₀ m₀) K) L₀` satisfy the
conclusion of Proposition 3.4 for `G`.
Source: `02-information.tex`, Proposition 3.4 (`prop:angular`), lines 635–785. -/
theorem angularInformation_of_bounds {q : ℕ}
    {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    (hnorm : ∀ L (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
      G L Ω → ‖Ω‖ = 1) {a A₀ Cp L₀ C₁ K : ℝ} (ha : 0 < a)
    (m₀ : ℕ) {p : ℝ} (hp : 0 < p)
    (hcell : SquareCellInformationBound q G
      (angularClearance a (angularMargin a) (angularCellSide a)) C₁ K)
    (hreset : SquareResetBound q G p Cp L₀) (hC₁ : 0 < C₁) (hK : 0 ≤ K) (hCp : 0 < Cp)
    {D L₁ : ℝ} (hD : angularCellResetSlope Cp (angularMargin a) (angularCellSide a) ≤ D)
    (hL₁ : max (angularCellResetThreshold (angularMargin a) (angularCellSide a) Cp C₁
      (angularCellCount a A₀ m₀) K) L₀ ≤ L₁) :
    ∀ L : ℕ, L₁ ≤ L → ∀ Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)), G L Ω →
      ∀ V : Finset (ℝ × ℝ), V.card ≤ m₀ →
      ∀ X E : Finset (SquareLatticeVertex L L), Disjoint X E →
      ∀ n : ℝ, D * Real.log L ≤ n → n ≤ A₀ * L →
        (∀ x ∈ X, ∀ y ∈ X, dist (sitePosition L x) (sitePosition L y) ≤ A₀ * n) →
        AngularSeparation (sitePosition L '' X) (sitePosition L '' E) n (D * Real.log L) a V →
        ManyBody.regionMutualInformation Ω X E ≤
          (L : ℝ) ^ (-p) := by
  classical
  obtain ⟨ha', ha'a, hd, hda', hd1⟩ := angularMargin_cellSide_bounds ha
  have hreset' := angular_single_scale_reset_of_bounds hcell hreset hC₁ hK hCp ha' ha'a hd hda'
    hd1 hp (angularCellCount a A₀ m₀) hD
  have hD1 : 1 ≤ D := (one_le_angularCellResetSlope _ _ _).trans hD
  have hLe : Real.exp 1 ≤ L₁ :=
    ((exp_one_le_angularCellResetThreshold _ _ _ _ _ _).trans (le_max_left _ _)).trans hL₁
  intro L hL Ω hΩ V hV X E _hXE n hn _hnL hdiam hsep
  have hlog : 1 ≤ Real.log (L : ℝ) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le (hLe.trans hL))).2 (hLe.trans hL)
  have ht : 0 < D * Real.log (L : ℝ) :=
    mul_pos (zero_lt_one.trans_le hD1) (zero_lt_one.trans_le hlog)
  let c := chooseDyadicCutoff ht hn
  apply mutualInformation_le_of_annular_reset Ω (hnorm L Ω hΩ) (ht.trans_le hn) ha.le ha' ha'a
    hd hda' (Real.rpow_nonneg (Nat.cast_nonneg L) (-p)) hdiam hV hsep c
  intro j hj Aold hAold S hS hcard hold
  refine hreset' L (hL₁.trans hL) Ω hΩ (dyadicScale n j)
    (c.lower_at (ht.trans_le hn).le hj) (0, 0) Aold
    (cumulativeLayer (sitePosition L '' X) n V c.last j) (sitePosition L '' E)
    hAold ?_ S hS hcard hold
  intro x hx y hy
  simpa only [div_mul_eq_mul_div] using
    cumulativeLayer_separation c (ht.trans_le hn).le ha.le hsep hj hx hy

/-- **Proposition 3.4 at an integer accuracy for a family of unit states with the two
estimates:** the slopes and thresholds of `angularInformation_of_bounds` form an angular scale
for `G`.
Source: `02-information.tex`, Proposition 3.4 (`prop:angular`), lines 635–785;
`06-geometry.tex`, lines 62–63 and 440–445. -/
theorem isAngularScale_of_bounds {q : ℕ}
    {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    (hnorm : ∀ L (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
      G L Ω → ‖Ω‖ = 1) {a A₀ Cp L₀ C₁ K : ℝ} (ha : 0 < a)
    (m₀ : ℕ) {p : ℕ} (hp : 0 < p)
    (hcell : SquareCellInformationBound q G
      (angularClearance a (angularMargin a) (angularCellSide a)) C₁ K)
    (hreset : SquareResetBound q G p Cp L₀) (hC₁ : 0 < C₁) (hK : 0 ≤ K) (hCp : 0 < Cp)
    {D L₁ : ℝ} (hD : angularCellResetSlope Cp (angularMargin a) (angularCellSide a) ≤ D)
    (hL₁ : max (angularCellResetThreshold (angularMargin a) (angularCellSide a) Cp C₁
      (angularCellCount a A₀ m₀) K) L₀ ≤ L₁) :
    IsAngularScale q G a A₀ m₀ p D L₁ :=
  IsAngularScale.of_sitePosition
    (angularInformation_of_bounds hnorm ha m₀ (by exact_mod_cast hp) hcell hreset hC₁ hK hCp hD
      hL₁)

end TNLean.PEPS.Approximation
