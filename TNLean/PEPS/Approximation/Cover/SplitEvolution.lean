/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.SpectralComparison

/-!
# A dynamical test for a second sector

An approximate factorization of the evolution into a left and right
factor suffices to preserve one matrix element. The factors can be
different for every time. Averaging then detects a nonzero matrix
element of the isolated ground projection on the large square.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

variable {G U V : Matrix n n ℂ} {Q R : EuclideanSpace ℂ n} {η : ℝ}

omit [DecidableEq n] in
theorem inner_transfer (hQ : ‖Q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (u w : EuclideanSpace ℂ n) :
    ‖⟪u, v⟫_ℂ - ⟪Q, w⟫_ℂ‖ ≤ ‖u - Q‖ + ‖v - w‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪Q, v⟫_ℂ _).trans
  rw [← inner_sub_left, ← inner_sub_right]
  exact add_le_add ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ))

theorem split_amplitude (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hUQ : ‖toEuclideanLin Uᴴ Q - Q‖ ≤ δ) (hVR : ‖toEuclideanLin V R - R‖ ≤ η) :
    ‖amplitude Q R (U * V) - ⟪Q, R⟫_ℂ‖ ≤ δ + η := by
  rw [amplitude_apply, toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint]
  exact (inner_transfer hQ ((norm_toEuclideanLin_apply_le_of_norm_le_one hV R).trans hR)
    _ _).trans (add_le_add hUQ hVR)

/-- The two evolutions may see incompatible joins. Each factor is
controlled on the side where the corresponding join is absent. -/
def SplitEvolution (G : Matrix n n ℂ) (Q R : EuclideanSpace ℂ n) (T δ : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T → ∃ U V : Matrix n n ℂ, ‖V‖ ≤ 1 ∧
    ‖hermitianUnitaryPath G t - U * V‖ +
      ‖toEuclideanLin Uᴴ Q - Q‖ + ‖toEuclideanLin V R - R‖ ≤ δ

theorem SplitEvolution.preserved (h : SplitEvolution G Q R T δ)
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    ‖amplitude Q R (hermitianUnitaryPath G t) - ⟪Q, R⟫_ℂ‖ ≤ δ := by
  obtain ⟨U, V, hV, he⟩ := h t ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (amplitude Q R (U * V)) _).trans
  rw [← map_sub]
  exact (add_le_add (norm_amplitude_le hQ hR _) (split_amplitude hQ hR hV le_rfl le_rfl)).trans
    (by rwa [← add_assoc])

/-- This projection can have arbitrary multiplicity on spectators. -/
theorem SplitEvolution.ground_detected (h : SplitEvolution G Q R T δ) (hG : G.IsHermitian)
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (s : ℝ≥0)
    {d : ℝ} (hd : 0 ≤ d) (hgap : ∀ x ∈ spectrum ℝ G, x = 0 ∨ d ≤ x) :
    ‖⟪Q, R⟫_ℂ‖ ≤ ‖amplitude Q R (1 - spectralProjectionGE G d)‖ +
      response s d + δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 := by
  have hw := response_isolated hG s hd hgap
  rw [← window_eq_cfc hG, show response s 0 = 1 by simp [response], one_smul] at hw
  have ha := (norm_amplitude_le hQ hR _).trans hw
  rw [map_sub] at ha
  have hb := window_preserved hG hQ hR hT hδ s (fun _ ht ↦ h.preserved hQ hR ht)
  rw [norm_sub_rev] at ha
  linarith [norm_le_norm_add_norm_sub (amplitude Q R (window G s)) ⟪Q, R⟫_ℂ,
    norm_le_norm_add_norm_sub (amplitude Q R (1 - spectralProjectionGE G d))
      (amplitude Q R (window G s))]

end TNLean.PEPS.TorusCover
