/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Spectral.Adiabatic.SpectralBand

/-!
# Finite spectral blocks

A resolution of the identity reduces an operator identity to the
blocks between pairs of eigenvalues. The projections include the
whole eigenspaces, allowing degeneracies of any multiplicity.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℂ}

noncomputable def values (A : Matrix ι ι ℂ) : Finset ℝ :=
  A.finite_real_spectrum.toFinset

theorem mem_values {x : ℝ} : x ∈ values A ↔ x ∈ spectrum ℝ A :=
  Set.Finite.mem_toFinset _

theorem full_band (hA : A.IsHermitian) :
    IsBand A (-‖A‖) ‖A‖ (values A) 1 where
  selfAdjoint := hA.isSelfAdjoint
  mem_iff x := by
    rw [mem_values]
    exact ⟨fun hx ↦ ⟨hx, abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem hx)⟩, And.left⟩
  gap_pos := one_pos
  gap _ _ _ hy hn := (hn (abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem hy))).elim

theorem resolution (hA : A.IsHermitian) :
    ∑ x ∈ values A, pointProj A x = 1 := by
  rw [(full_band hA).sum_pointProj, bandProj, ← cfc_const_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  exact Set.indicator_of_mem (abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem hx)) _

/-- A matrix is zero when every spectral block is zero. -/
theorem zero_of_blocks (hA : A.IsHermitian)
    (h : ∀ x ∈ values A, ∀ y ∈ values A, pointProj A x * X * pointProj A y = 0) : X = 0 := by
  calc
    X = (∑ x ∈ values A, pointProj A x) * X * (∑ y ∈ values A, pointProj A y) := by
      rw [resolution hA, one_mul, mul_one]
    _ = 0 := by
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero (h x hx)

theorem point_mul_cfc (x : ℝ) (f : ℝ → ℝ) :
    pointProj A x * cfc f A = f x • pointProj A x := by
  rw [pointProj, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _),
    ← cfc_smul (f x) _ A (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro y _
  by_cases h : y = x <;> simp [h]

theorem cfc_mul_point (f : ℝ → ℝ) (x : ℝ) :
    cfc f A * pointProj A x = f x • pointProj A x := by
  rw [← point_mul_cfc]
  unfold pointProj
  exact (cfc_commute_cfc _ _ A).eq

end TNLean.PEPS.Approximation.Empirical
