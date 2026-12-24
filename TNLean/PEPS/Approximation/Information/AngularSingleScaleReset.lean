/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Information.AngularWholeCellInformation
public import TNLean.PEPS.Approximation.Information.AngularResetWidthFromCellInformation
public import TNLean.PEPS.Approximation.Information.AngularInformationReset
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Uniform information reset at a single annular scale

A fixed bound on the number of new cells gives one logarithmic lower scale
for the information reset. The old region and every new cell are compared
against the same physical sample of the enlarged ambient exterior.

The cell estimate and the information reset are taken as hypotheses on an arbitrary family of
states (`SquareCellInformationBound`, `SquareResetBound`).

Source: polynomial-PEPS manuscript, Proposition 3.4, `02-information.tex`,
lines 692–778, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)
open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace SquareInteraction)

namespace TNLean.PEPS.Approximation

open AngularGrid

/-- The clearance coefficient `c = (a/2 - 3a' - d) / d` of Proposition 3.4: the distance
`(a/2 - 3a' - d) s` between a selected cell and the enlarged exterior, in units of the cell
side `d s`.

Source: polynomial-PEPS manuscript, equation `eq:info-cell-clearance`, `02-information.tex`,
lines 716–723. -/
noncomputable def angularClearance (a a' d : ℝ) : ℝ := (a / 2 - 3 * a' - d) / d

/-- The size threshold of the reset at one annular scale: the larger of the cell-reset
threshold `angularCellResetThreshold a' d C_p C₁ M K` and the threshold
`resetThreshold q J Δ p` of Lemma 3.3. Here `C_p = resetWidth J Δ p` is the reset width of
Lemma 3.3, `M` bounds the number of new cells, and `C₁ = cellInformationConstant q c C_tpl N
C_a N_a`, `K = cellInformationExponent c C_tpl N C_a N_a` are the constants of Lemma 3.2 at the
clearance coefficient `c = angularClearance a a' d`, the collar threshold `N` and the
amplification constant and threshold `C_a`, `N_a`.

Source: polynomial-PEPS manuscript, Proposition 3.4, `02-information.tex`, lines 727–774. -/
noncomputable def angularSingleScaleThreshold (q : ℕ) (J Δ a a' d p Ctpl : ℝ) (N : ℕ)
    (Ca : ℝ) (Na M : ℕ) : ℝ :=
  max (angularCellResetThreshold a' d (resetWidth J Δ p)
      (cellInformationConstant q (angularClearance a a' d) Ctpl N Ca Na) M
      (cellInformationExponent (angularClearance a a' d) Ctpl N Ca Na))
    (resetThreshold q J Δ p)

/-- The single-scale reset threshold is at least `e`. -/
theorem exp_one_le_angularSingleScaleThreshold (q : ℕ) (J Δ a a' d p Ctpl : ℝ) (N : ℕ)
    (Ca : ℝ) (Na M : ℕ) :
    Real.exp 1 ≤ angularSingleScaleThreshold q J Δ a a' d p Ctpl N Ca Na M :=
  (exp_one_le_angularCellResetThreshold _ _ _ _ _ _).trans (le_max_left _ _)

open Classical in
/-- **Uniform information reset at one annular scale, for a family of states.** Given a cell bound
and a reset bound of the family, every slope `D ≥ angularCellResetSlope C_p a' d` and every size at
least `max (angularCellResetThreshold a' d C_p C₁ M K) L₀` give the information reset at every scale
`s ≥ D log L`. Source: `02-information.tex`, Proposition 3.4, lines 692–780. -/
theorem angular_single_scale_reset_of_bounds {q : ℕ}
    {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    {a a' d p Cp L₀ C₁ K : ℝ}
    (hcell : SquareCellInformationBound q G (angularClearance a a' d) C₁ K)
    (hreset : SquareResetBound q G p Cp L₀) (hC₁ : 0 < C₁) (hK : 0 ≤ K) (hCp : 0 < Cp)
    (ha' : 0 < a') (ha'a : a' < a / 100) (hd : 0 < d) (hda : d < a' / 4) (hd1 : d ≤ 1)
    (hp : 0 < p) (M : ℕ) {D : ℝ} (hD : angularCellResetSlope Cp a' d ≤ D) :
    ∀ L : ℕ, max (angularCellResetThreshold a' d Cp C₁ M K) L₀ ≤ (L : ℝ) →
      ∀ Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)), G L Ω →
        ∀ s : ℝ, D * Real.log (L : ℝ) ≤ s →
          ∀ (o : ℝ × ℝ) (Aold A E : Set (ℝ × ℝ)), Aold ⊆ A →
            (∀ x ∈ A, ∀ y ∈ E, (a / 2) * s ≤ dist x y) →
            ∀ S : Finset (ℤ × ℤ),
              (∀ i, i ∈ S ↔
                touches o (d * s) ((3 / 2) * a' * s) A i ∧
                ¬ touches o (d * s) ((3 / 2) * a' * s) Aold i) →
              S.card ≤ M →
              let Rold : Finset (SquareLatticeVertex L L) := Finset.univ.filter
                (fun v ↦ sitePosition L v ∈ selectedRegion o (d * s) ((3 / 2) * a' * s) Aold)
              let Cs : Finset (SquareLatticeVertex L L) := Finset.univ.filter
                (fun v ↦ sitePosition L v ∈ near ((3 / 2) * a' * s) E)
              let R₀ : Finset (SquareLatticeVertex L L) := Finset.univ.filter
                (fun v ↦ sitePosition L v ∈ near (a' * s) A)
              let C₀ : Finset (SquareLatticeVertex L L) := Finset.univ.filter
                (fun v ↦ sitePosition L v ∈ near (a' * s) E)
              ManyBody.regionMutualInformation
                Ω Rold Cs ≤ (L : ℝ) ^ (-p) →
              ManyBody.regionMutualInformation
                Ω R₀ C₀ ≤ (L : ℝ) ^ (-p) := by
  let c := angularClearance a a' d
  have hc : 0 < c := div_pos (angular_clearance_pos ha' ha'a hda) hd
  have hreset' := angular_information_reset_of_squareResetBound hreset
  have hwidth := angular_reset_width_lt_of_cell_information (N := (M : ℝ)) ha' hd hd1
    hCp hC₁ (Nat.cast_nonneg M) hK hp hD
  intro L hL Ω hΩ s hs o Aold A E hA hsep S hS hSN Rold Cs R₀ C₀ hold
  obtain ⟨hds, hw⟩ := hwidth L ((le_max_left _ _).trans hL) s hs
  have hs0 : 0 < s := (mul_pos_iff_of_pos_left hd).mp (zero_lt_one.trans_le hds)
  have hclear : ∀ x ∈ selectedRegion o (d * s) ((3 / 2) * a' * s) A,
      ∀ v ∈ Cs, c * (d * s) ≤ dist x (sitePosition L v) := by
    intro x hx v hv
    have hdist := angular_selectedRegion_clearance hd hs0 hsep hx (Finset.mem_filter.mp hv).2
    have hcoef : c * (d * s) = (a / 2 - 3 * a' - d) * s := by
      simp only [c, angularClearance]
      field_simp
    simpa only [hcoef] using hdist
  have hMI := mutualInformation_selectedRegion_le_of_cell_bound Ω Cs
    (zero_lt_one.trans_le hds) hc hA S hS hclear
    (fun i _ I hi ↦ hcell (d * s) hds o i I hi L Ω hΩ Cs) hold
  let R : Finset (SquareLatticeVertex L L) := Finset.univ.filter
    (fun v ↦ sitePosition L v ∈ selectedRegion o (d * s) ((3 / 2) * a' * s) A)
  have hRC : Disjoint R Cs := by
    apply Finset.disjoint_left.mpr
    intro v hv hvC
    have hdist := hclear (sitePosition L v) (Finset.mem_filter.mp hv).2 v hvC
    rw [dist_self] at hdist
    exact (not_le_of_gt (mul_pos hc (zero_lt_one.trans_le hds))) hdist
  have hcost : 0 ≤ C₁ * (1 + Real.log (d * s)) ^ K :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (by linarith [Real.log_nonneg hds]) _)
  have hcard : (S.card : ℝ) ≤ M := by exact_mod_cast hSN
  let b := (L : ℝ) ^ (-p) + (M : ℝ) * (C₁ * (1 + Real.log (d * s)) ^ K)
  have hb : 0 ≤ b := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
    (mul_nonneg (Nat.cast_nonneg M) hcost)
  have hbound : ManyBody.regionMutualInformation Ω R Cs ≤ b :=
    hMI.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcard hcost))
  have hw' : Cp * (1 + b + Real.log (L : ℝ)) ≤ a' * s / 2 := by
    dsimp [b]
    nlinarith only [hw, mul_pos ha' hs0]
  exact hreset' L ((le_max_right _ _).trans hL) Ω hΩ o A E a' d s
    ha'.le hd hs0 hRC b hb hbound hw'

end TNLean.PEPS.Approximation
