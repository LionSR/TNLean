/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Resolution
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.RectangularTraceNormContinuity

/-!
# A fixed finite set of projector tests for the full trace norm

Take spectral projectors of both Hermitian parts of the matrix units.
They work for arbitrary complex matrices. The norm conversion constant
depends only on the observed alphabet, never on the requested accuracy.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

namespace Tomography

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {r : ℝ}

/-- Sum of absolute values over distinct spectral levels. -/
noncomputable def weight (A : Matrix ι ι ℂ) := ∑ x ∈ values A, |x|

private theorem pairing {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (h : ∀ x ∈ values A, ‖(pointProj A x * M).trace‖ ≤ r) :
    ‖(A * M).trace‖ ≤ weight A * r := by
  have he : A = ∑ x ∈ values A, (x : ℂ) • pointProj A x := by
    conv_lhs => rw [← mul_one A, ← resolution ha, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ (full_band ha).mul_pointProj hx
  conv_lhs => rw [he, Matrix.sum_mul, trace_sum]
  rw [weight, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  rw [smul_mul_assoc, trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

/-- The Hermitian and skew-Hermitian parts of the transposed matrix unit. -/
noncomputable def part (i j : ι) (b : Bool) :=
  matrixHermitianPart (if b then -Complex.I • single j i (1 : ℂ) else single j i 1)

/-- One index per distinct eigenvalue in each such part. -/
abbrev Probe (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Σ a : ι × ι × Bool, ↥(values (part a.1 a.2.1 a.2.2))

/-- The local orthogonal projector for one test. -/
noncomputable def probe (u : Probe ι) :=
  pointProj (part u.1.1 u.1.2.1 u.1.2.2) u.2.val

theorem orthogonal (u : Probe ι) : IsStarProjection (probe u) :=
  ⟨(full_band (matrixHermitianPart_isHermitian _)).pointProj_mul_self u.2.property,
    IsBand.pointProj_selfAdjoint _⟩

private theorem entry (h : ∀ u : Probe ι, ‖(probe u * M).trace‖ ≤ r) (i j : ι) :
    ‖M i j‖ ≤ (weight (part i j false) + weight (part i j true)) * r := by
  have hp (b : Bool) : ‖(part i j b * M).trace‖ ≤ weight (part i j b) * r :=
    pairing (matrixHermitianPart_isHermitian _)
      fun x hx ↦ h ⟨⟨i, j, b⟩, ⟨x, hx⟩⟩
  have he : M i j = (part i j false * M).trace + Complex.I • (part i j true * M).trace := by
    conv_lhs =>
      rw [← one_smul ℂ (M i j), ← trace_single_mul,
        eq_matrixHermitianPart_add_I_smul (single j i (1 : ℂ)), add_mul,
        smul_mul_assoc, trace_add, trace_smul]
    rfl
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hp false) ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  exact hp true

/-- A fixed conversion from the largest probe error to the full trace norm. -/
noncomputable def cost (ι : Type) [Fintype ι] [DecidableEq ι] : ℝ :=
  ∑ i : ι, ∑ j : ι, (weight (part i j false) + weight (part i j true)) *
    traceNorm (single i j (1 : ℂ))

theorem cost_nonneg : 0 ≤ cost ι := by
  unfold cost weight
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (traceNorm_nonneg _)

theorem trace_bound (h : ∀ u : Probe ι, ‖(probe u * M).trace‖ ≤ r) :
    traceNorm M ≤ cost ι * r := by
  refine (traceNorm_le_weighted_sum_entries M).trans ?_
  simp only [cost, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_right_comm _ (traceNorm _) r]
  exact mul_le_mul_of_nonneg_right (entry h i j) (traceNorm_nonneg _)

end Tomography

end TNLean.PEPS.Approximation.Empirical
