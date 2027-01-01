/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Exponential.MatrixFilter
public import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Evolution between complementary approximate eigenvectors

Write the centered generator G as a sum of terms. Each term nearly
annihilates the bra, or nearly annihilates the time-evolved ket. The
choice can differ from one term to another. Integrating the derivative
then controls a scalar matrix element, even when neither vector alone
has a small energy residual.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    {Q R : EuclideanSpace ℂ n} {T δ : ℝ}

/-- A matrix element as a continuous functional, for sums and integrals. -/
noncomputable def amplitude (Q R : EuclideanSpace ℂ n) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟪Q, toEuclideanLin M R⟫_ℂ
      map_add' := fun A B ↦ by rw [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun a A ↦ by rw [map_smul, LinearMap.smul_apply, inner_smul_right]; rfl }

theorem amplitude_apply (Q R : EuclideanSpace ℂ n) (M : Matrix n n ℂ) :
    amplitude Q R M = ⟪Q, toEuclideanLin M R⟫_ℂ := rfl

theorem amplitude_one (Q R : EuclideanSpace ℂ n) : amplitude Q R 1 = ⟪Q, R⟫_ℂ := by
  rw [amplitude_apply, toEuclideanLin_one_apply]

theorem norm_amplitude_le (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (M : Matrix n n ℂ) :
    ‖amplitude Q R M‖ ≤ ‖M‖ := by
  rw [amplitude_apply]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans
    ((norm_toEuclideanLin_apply_le M R).trans (mul_le_of_le_one_right (norm_nonneg _) hR)))

theorem path_norm_le {A : Matrix n n ℂ} (h : A.IsHermitian) (t : ℝ) :
    ‖hermitianUnitaryPath A t‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary (hermitianUnitaryPath_mem_unitary h t)

theorem evolved_norm_le (hG : G.IsHermitian) (hR : ‖R‖ ≤ 1) (t : ℝ) :
    ‖toEuclideanLin (hermitianUnitaryPath G t) R‖ ≤ 1 := by
  refine (norm_toEuclideanLin_apply_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary
    (hermitianUnitaryPath_mem_unitary hG t))).trans hR

theorem amplitude_derivative (G : Matrix n n ℂ) (Q R : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s ↦ amplitude Q R (hermitianUnitaryPath G s))
      (I * amplitude Q R (G * hermitianUnitaryPath G t)) t := by
  have hd := hasDerivAt_exp_smul_const' (I • G) t
  have hh := ((amplitude Q R).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  refine hh.congr_deriv ?_
  change amplitude Q R ((I • G) * hermitianUnitaryPath G t) = _
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- The two alternatives are local in the application. The second one
can equivalently be checked for the Heisenberg evolution of M on R. -/
def SmallOnOneSide (G M : Matrix n n ℂ) (Q R : EuclideanSpace ℂ n) (T δ : ℝ) : Prop :=
  ‖toEuclideanLin Mᴴ Q‖ ≤ δ ∨
    ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (M * hermitianUnitaryPath G t) R‖ ≤ δ

theorem SmallOnOneSide.bound {M : Matrix n n ℂ} (hM : SmallOnOneSide G M Q R T δ)
    (hG : G.IsHermitian) (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    ‖amplitude Q R (M * hermitianUnitaryPath G t)‖ ≤ δ := by
  rw [amplitude_apply]
  rcases hM with h | h
  · rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (evolved_norm_le hG hR t)).trans h)
  · exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans
      (h _ ht))

/-- Bound uniform on the whole time interval, with no dimension loss. -/
theorem amplitude_evolution_le {ι : Type*} [Fintype ι] (hG : G.IsHermitian)
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) {M : ι → Matrix n n ℂ} (hs : ∑ i, M i = G)
    (hδ : 0 ≤ δ) (h : ∀ i, SmallOnOneSide G (M i) Q R T δ) {t : ℝ} (ht : |t| ≤ T) :
    ‖amplitude Q R (hermitianUnitaryPath G t) - ⟪Q, R⟫_ℂ‖ ≤ Fintype.card ι * δ * T := by
  have hT := (abs_nonneg _).trans ht
  have hb (s : ℝ) (hs' : s ∈ Set.Icc (-T) T) :
      ‖I * amplitude Q R (G * hermitianUnitaryPath G s)‖ ≤ Fintype.card ι * δ := by
    rw [norm_mul, norm_I, one_mul]
    nth_rw 1 [← hs]
    rw [Finset.sum_mul, map_sum]
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ (h i).bound hG hQ hR (abs_le.mpr hs'))
  have hx := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (amplitude_derivative G Q R s).hasDerivWithinAt) hb
    (show (0 : ℝ) ∈ Set.Icc (-T) T from ⟨neg_nonpos.mpr hT, hT⟩) (abs_le.mp ht)
  rw [hermitianUnitaryPath_zero, amplitude_one, sub_zero, Real.norm_eq_abs] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end TNLean.PEPS.TorusCover
