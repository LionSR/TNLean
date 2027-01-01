/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.WindowTest
public import TNLean.PEPS.Approximation.Cover.IsolatedEnergy
import QICLean.Spectral.Filter.Gaussian.ApproximateEnergy

/-!
# Spectral comparison from complementary local estimates

A cover supplies two contractions applied to a common state. Each
centered local term is controlled on at least one resulting vector.
This interface does not postulate a good eigenvector on the cover.
It locates spectrum first, and singles out the ground contribution
only with a one-sided spectral separation.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    {Q R : EuclideanSpace ℂ n} {T δ : ℝ}

open scoped NNReal

variable {ι : Type*} [Fintype ι] {M : ι → Matrix n n ℂ} {d e : ℝ}

/-- The same pair of vectors witnesses all terms of the centered Hamiltonian. -/
structure Witness (G : Matrix n n ℂ) (M : ι → Matrix n n ℂ)
    (Q R : EuclideanSpace ℂ n) (T δ : ℝ) : Prop where
  hermitian : G.IsHermitian
  sum : ∑ i, M i = G
  left : ‖Q‖ ≤ 1
  right : ‖R‖ ≤ 1
  time : 0 ≤ T
  precision : 0 ≤ δ
  term : ∀ i, SmallOnOneSide G (M i) Q R T δ

/-- Integration error before isolating an eigenvalue. -/
noncomputable def windowError (m : ℕ) (T δ : ℝ) (s : ℝ≥0) : ℝ :=
  m * δ * T + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2

/-- One error budget for variances s and 2s. -/
noncomputable def isolationError (m : ℕ) (T δ d : ℝ) (s : ℝ≥0) : ℝ :=
  max (windowError m T δ s) (windowError m T δ (s + s)) + response s d

theorem window_eq_cfc (hG : G.IsHermitian) (s : ℝ≥0) : window G s = cfc (response s) G := by
  simpa only [window, ofReal_zero, zero_smul, sub_zero] using!
    GaussianFilter.gaussianIntertwiner_shift_eq_cfc s hG 0

theorem Witness.window_bound (h : Witness G M Q R T δ) (s : ℝ≥0) :
    ‖amplitude Q R (window G s) - ⟪Q, R⟫_ℂ‖ ≤ windowError (Fintype.card ι) T δ s :=
  window_amplitude_le h.hermitian h.left h.right h.sum h.time h.precision h.term s

/-- The test against the Gaussian filter needs no gap on the second system. -/
theorem Witness.spectrum_near (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hz : windowError (Fintype.card ι) T δ s + response s d < ‖⟪Q, R⟫_ℂ‖) :
    ∃ x ∈ spectrum ℝ G, |x| < d := by
  have h₁ := h.window_bound s
  have h₂ := norm_amplitude_le h.left h.right (window G s)
  have h₃ := norm_le_norm_add_norm_sub (amplitude Q R (window G s)) ⟪Q, R⟫_ℂ
  apply exists_spectrum_near G s hd
  rw [← window_eq_cfc h.hermitian]
  linarith

private theorem Witness.isolate (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x) :
    ‖amplitude Q R (response s e • (1 - spectralProjectionGE G d)) - ⟪Q, R⟫_ℂ‖ ≤
      windowError (Fintype.card ι) T δ s + response s d := by
  have hw := response_isolated h.hermitian s hd hgap
  rw [← window_eq_cfc h.hermitian] at hw
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (amplitude Q R (window G s)) _).trans ?_
  apply add_le_add
  · rw [norm_sub_rev]
    exact h.window_bound s
  · rw [← map_sub]
    exact (norm_amplitude_le h.left h.right _).trans hw

private theorem norm_response (Q R : EuclideanSpace ℂ n) (P : Matrix n n ℂ)
    (s : ℝ≥0) (e : ℝ) :
    ‖amplitude Q R (response s e • P)‖ = response s e * ‖amplitude Q R P‖ := by
  rw [← Complex.coe_smul, map_smul, norm_smul, norm_real, Real.norm_eq_abs,
    abs_of_pos (response_pos _ _)]

theorem Witness.retained (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x) :
    ‖⟪Q, R⟫_ℂ‖ - isolationError (Fintype.card ι) T δ d s ≤
      ‖amplitude Q R (response s e • (1 - spectralProjectionGE G d))‖ := by
  have h₁ := h.isolate s hd hgap
  have h₂ := norm_le_norm_add_norm_sub
    (amplitude Q R (response s e • (1 - spectralProjectionGE G d))) ⟪Q, R⟫_ℂ
  unfold isolationError
  linarith [le_max_left (windowError (Fintype.card ι) T δ s)
    (windowError (Fintype.card ι) T δ (s + s))]

/-- Two variances locate the isolated level without assuming where it lies
relative to zero. -/
theorem Witness.energy_bound (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x)
    (hz : isolationError (Fintype.card ι) T δ d s ≤ ‖⟪Q, R⟫_ℂ‖) :
    (‖⟪Q, R⟫_ℂ‖ - isolationError (Fintype.card ι) T δ d s) * (s : ℝ) * e ^ 2 ≤
      4 * isolationError (Fintype.card ι) T δ d s := by
  apply two_variances (u := ‖amplitude Q R (1 - spectralProjectionGE G d)‖) s _ _ hz
  · rw [← norm_response]
    have hi := h.isolate s hd hgap
    rw [norm_sub_rev] at hi
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add le_rfl (hi.trans (add_le_add (le_max_left _ _) le_rfl)))
  · rw [← norm_response]
    have hi := h.isolate (s + s) hd hgap
    have hb := norm_le_norm_add_norm_sub
      (amplitude Q R (response (s + s) e • (1 - spectralProjectionGE G d))) ⟪Q, R⟫_ℂ
    unfold isolationError
    linarith [le_max_right (windowError (Fintype.card ι) T δ s)
      (windowError (Fintype.card ι) T δ (s + s)), response_mono s d]

/-- A centered test on the ket controls the corresponding difference of
expectations on the physical ground line, with arbitrary spectators. -/
theorem Witness.test_bound (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x)
    {A : Matrix n n ℂ} {x : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : (1 - spectralProjectionGE G d) * A * (1 - spectralProjectionGE G d) =
      x • (1 - spectralProjectionGE G d))
    (ha : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (A * hermitianUnitaryPath G t) R‖ ≤ ε) :
    ‖x‖ * (‖⟪Q, R⟫_ℂ‖ - isolationError (Fintype.card ι) T δ d s) ≤
      ε + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * ‖A‖ + ‖A‖ * response s d := by
  have hw := response_isolated h.hermitian s hd hgap
  rw [← window_eq_cfc h.hermitian] at hw
  exact (mul_le_mul_of_nonneg_left (h.retained s hd hgap) (norm_nonneg x)).trans
    (compressed_test h.left h.right (norm_below_le h.hermitian d) hc hw
      (window_test h.hermitian h.right s h.time hε ha))

end TNLean.PEPS.TorusCover
