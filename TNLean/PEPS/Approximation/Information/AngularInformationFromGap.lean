/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Information.AngularInformationOfBounds
public import TNLean.PEPS.Approximation.Information.AngularInformationBound
public import TNLean.PEPS.Approximation.Information.CellConditionalInformationFromGap
public import TNLean.PEPS.Approximation.Information.SquareCellConditionalInformation
public import TNLean.PEPS.Approximation.Information.AngularSingleScaleReset
public import TNLean.PEPS.Approximation.Information.InformationReset
public import TNLean.PEPS.Approximation.Information.AngularResetWidthFromCellInformation
public import TNLean.PEPS.Approximation.Information.CoarseInformationFromGap

/-!
# Angular information from the original spectral gap

The original full-system gap gives angular information decay uniformly in the Hamiltonian,
ground vector, marked points and physical regions. The two estimates used by
`angularInformation_of_bounds` hold for gapped ground states: the cell bound is Lemma 3.2 at the
closed-form constants, and the reset is Lemma 3.3. No area-law or collar estimate is assumed. The
slope `angularScale J Δ a p` and the size threshold `angularThresholdClosed q J Δ a A₀ m₀ p` are
closed-form functions of the parameters.

Source: polynomial-PEPS manuscript, Proposition 3.4, `02-information.tex`, lines 635–785,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation

/-- The size threshold of Proposition 3.4 at closed-form constants: the larger of the cell-reset
threshold at the reset width `resetWidth J Δ p`, the cell constants
`cellInformationConstantClosed q 1 J Δ c` and `cellInformationExponentClosed q 1 J Δ c` at the
clearance coefficient `c = angularClearance a a' d`, and the cell count `angularCellCount a A₀ m₀`,
and the reset threshold `resetThreshold q J Δ p`.
Source: polynomial-PEPS manuscript, Proposition 3.4 (`prop:angular`), `02-information.tex`,
lines 635–785. -/
noncomputable def angularThresholdClosed (q : ℕ) (J Δ a A₀ : ℝ) (m₀ : ℕ) (p : ℝ) : ℝ :=
  max (angularCellResetThreshold (angularMargin a) (angularCellSide a) (resetWidth J Δ p)
      (cellInformationConstantClosed q 1 J Δ
        (angularClearance a (angularMargin a) (angularCellSide a)))
      (angularCellCount a A₀ m₀)
      (cellInformationExponentClosed q 1 J Δ
        (angularClearance a (angularMargin a) (angularCellSide a))))
    (resetThreshold q J Δ p)

/-- The clearance coefficient of Proposition 3.4 at `a' = angularMargin a` and
`d = angularCellSide a` is positive. Source: `02-information.tex`, lines 662–664 and 716–723. -/
theorem angularClearance_pos {a : ℝ} (ha : 0 < a) :
    0 < angularClearance a (angularMargin a) (angularCellSide a) := by
  obtain ⟨ha', ha'a, hd, hda', -⟩ := angularMargin_cellSide_bounds ha
  exact div_pos (AngularGrid.angular_clearance_pos ha' ha'a hda') hd

/-- The cell bound of Lemma 3.2 for the gapped ground vectors of the open square, at the
closed-form constants of range one. Source: `02-information.tex`, Lemma 3.2, lines 161–311. -/
theorem IsSquareGroundState.squareCellInformationBound {q : ℕ} (hq : 1 ≤ q) {J Δ : ℝ}
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) {c : ℝ} (hc : 0 < c) :
    SquareCellInformationBound q (IsSquareGroundState q J Δ) c
      (cellInformationConstantClosed q 1 J Δ c) (cellInformationExponentClosed q 1 J Δ c) :=
  fun s hs o m₀ A hm₀ L Ω hΩ ↦ IsRangeSquareGroundState.squareCellInformationBound hq hJ hΔ hc
    s hs o m₀ A hm₀ L Ω hΩ.isRangeSquareGroundState

/-- Angular information decay in an original gapped square-grid ground state,
with all scale constants chosen before the physical system and regions.
Source: polynomial-PEPS manuscript, Proposition 3.4, `02-information.tex`,
lines 635–785, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The statement includes local dimension one and interaction bound zero, and
assumes no collar, area-law or two-family decomposition estimate. -/
theorem angularInformationBound {q : ℕ} (hq : 1 ≤ q)
    {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    AngularInformationBound q J Δ := by
  intro a A₀ ha _ m₀ p hp
  exact ⟨angularScale J Δ a p, angularThresholdClosed q J Δ a A₀ m₀ p,
    fun L hL h hh hhJ E₀ Ω hΩ hgap hspan ↦
      angularInformation_of_bounds (fun _ _ hΩ ↦ hΩ.norm_eq_one) ha m₀ hp
        (IsSquareGroundState.squareCellInformationBound hq hJ hΔ (angularClearance_pos ha))
        (IsSquareGroundState.squareResetBound q hq J hJ hΔ hp)
        (cellInformationConstantClosed_pos q 1 J Δ _)
        (cellInformationExponentClosed_pos q 1 J Δ _).le (resetWidth_pos hJ hΔ hp) le_rfl le_rfl
        L hL Ω ⟨h, hh, hhJ, E₀, hΩ, hgap, hspan⟩⟩

/-- **Proposition 3.4 at an integer accuracy, at closed-form constants.** For `q ≥ 1`,
`J ≥ 0`, `Δ > 0`, `a > 0`, `m₀ ∈ ℕ` and an integer `p > 0`, every slope
`D ≥ angularScale J Δ a p` and every threshold `L₀ ≥ angularThresholdClosed q J Δ a A₀ m₀ p`
form an angular scale. There is no collar or amplification premise.
Source: polynomial-PEPS manuscript, Proposition 3.4 (`prop:angular`), `02-information.tex`,
lines 635–785; `06-geometry.tex`, lines 62–63 and 440–445. -/
theorem isAngularScale_closed_le {q : ℕ} (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    {a A₀ : ℝ} (ha : 0 < a) (m₀ : ℕ) {p : ℕ} (hp : 0 < p) {D L₀ : ℝ}
    (hD : angularScale J Δ a p ≤ D) (hL₀ : angularThresholdClosed q J Δ a A₀ m₀ p ≤ L₀) :
    IsAngularScale q (IsSquareGroundState q J Δ) a A₀ m₀ p D L₀ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  exact isAngularScale_of_bounds (fun _ _ hΩ ↦ hΩ.norm_eq_one) ha m₀ hp
    (IsSquareGroundState.squareCellInformationBound hq hJ hΔ (angularClearance_pos ha))
    (IsSquareGroundState.squareResetBound q hq J hJ hΔ hp')
    (cellInformationConstantClosed_pos q 1 J Δ _)
    (cellInformationExponentClosed_pos q 1 J Δ _).le (resetWidth_pos hJ hΔ hp') hD hL₀

end TNLean.PEPS.Approximation
