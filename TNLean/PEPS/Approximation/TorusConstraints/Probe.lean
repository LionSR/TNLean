/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Filter.PositiveReplacement
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# One positive local test

The scalar center is supplied separately from the generator.
We will take it from one volume and use the same matrix in another.
Passing to the absolute value preserves the exact action norm.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

/-- Filter with the scalar energy per translated term subtracted. -/
noncomputable def residual (δ e : ℝ) (K A : Matrix ι ι ℂ) :=
  filterIntegral 1 δ K A - (e : ℂ) • 1

/-- A positive contraction for a generator `K` and a matrix of norm at most `J`. -/
noncomputable def probe (δ J e : ℝ) (K A : Matrix ι ι ℂ) :=
  positiveConstraint (positiveNormalization 1 δ J) (residual δ e K A)

theorem residual_hermitian (hK : K.IsHermitian) (hA : A.IsHermitian) :
    (residual δ e K A).IsHermitian := by
  refine (isHermitian_filterIntegral _ _ hK hA).sub ?_
  simp [Matrix.IsHermitian]

theorem probe_nonneg : 0 ≤ probe δ J e K A :=
  positiveConstraint_nonneg (positiveNormalization_pos ..).le _

theorem probe_le_one (hδ : 0 < δ) (hK : K.IsHermitian) (hA : ‖A‖ ≤ J) (he : |e| ≤ J) :
    probe δ J e K A ≤ 1 := by
  apply positiveConstraint_le_one (positiveNormalization_pos ..)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_filterIntegral_le le_rfl hδ hK A)
    (norm_smul_one_le (e : ℂ))).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hA (filterL1_nonneg _ _)) he).trans ?_
  refine le_trans ?_ (le_max_right 1 (J * (filterL1 1 δ + 1)))
  exact le_of_eq (by ring)

theorem residual_le_probe (hK : K.IsHermitian) (hA : A.IsHermitian) :
    (positiveNormalization 1 δ J)⁻¹ • residual δ e K A ≤ probe δ J e K A :=
  smul_le_positiveConstraint (positiveNormalization_pos ..).le (residual_hermitian hK hA)

/-- No continuity estimate for the absolute value is needed. -/
theorem norm_probe (x : EuclideanSpace ℂ ι) :
    ‖toEuclideanLin (probe δ J e K A) x‖ =
      (positiveNormalization 1 δ J)⁻¹ * ‖toEuclideanLin (residual δ e K A) x‖ := by
  have habs (M : Matrix ι ι ℂ) : ‖toEuclideanLin (CFC.abs M) x‖ = ‖toEuclideanLin M x‖ := by
    apply norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq
    rw [((nonneg_iff_posSemidef.mp (CFC.abs_nonneg M)).isHermitian).eq, CFC.abs_mul_abs]
    rfl
  rw [probe, positiveConstraint, ← Complex.coe_smul, map_smul, LinearMap.smul_apply,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (positiveNormalization_pos ..).le), habs]

end TNLean.PEPS.TorusConstraints
