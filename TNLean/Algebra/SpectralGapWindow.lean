/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds

/-!
# Low spectral spans inside a spectral gap

If every eigenvalue of a Hermitian matrix is either `μ` or at least `μ + γ`, then a window of
width `c < γ` above `μ` contains no other eigenvalue: the low-energy span up to `μ + c` is the
eigenspace of `μ`. When `μ` is in the spectrum it is the least eigenvalue, so the low-energy
spans of ALVV, arXiv:1602.08828v2, Assumption (LD), lines 1088–1094, measured from the least
eigenvalue, equal the ground space of Assumption (DG), lines 275–279, for every window inside the
gap.

These statements concern one Hermitian matrix and belong in QICLean; they move there with the
next QICLean update.
-/

@[expose] public section

namespace Submodule

/-- A window of width `c < γ` above `μ` adds nothing to the low spectral span of a Hermitian
matrix whose eigenvalues are `μ` or at least `μ + γ`. -/
theorem spectralSpanLE_add_eq_of_gap {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {mu γ c : ℝ} (hc0 : 0 ≤ c) (hc : c < γ)
    (hgap : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + γ ≤ z) :
    spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (mu + c) =
      spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rcases hgap _ (hH.eigenvalues_mem_spectrum_real j) with heq | hge
    · exact subset_span ⟨j, heq.le, rfl⟩
    · exact absurd (show hH.eigenvalues j ≤ mu + c from hj)
        (not_le.mpr (by linarith only [hge, hc]))
  · exact spectralSpanLE_mono_cutoff _ _ (by linarith only [hc0])

/-- **Low-energy spans inside the gap are the ground space.** If `μ` is an eigenvalue and every
eigenvalue is `μ` or at least `μ + γ`, the span of the eigenvalues at most
`λ_min + c` is the eigenspace of `μ` for every `0 ≤ c < γ`. -/
theorem spectralSpanLE_minEigenvalue_add_eq_of_gap {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {mu γ c : ℝ} (hmu : mu ∈ spectrum ℝ H)
    (hγ : 0 < γ) (hc0 : 0 ≤ c) (hc : c < γ)
    (hgap : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + γ ≤ z) :
    spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c) =
      spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu := by
  have hmin : minEigenvalue hH = mu := hH.minEigenvalue_eq_of_mem_spectrum_of_le mu hmu
    fun z hz ↦ (hgap z hz).elim ge_of_eq fun h ↦ by linarith only [h, hγ]
  rw [hmin]
  exact spectralSpanLE_add_eq_of_gap hH hc0 hc hgap

end Submodule
