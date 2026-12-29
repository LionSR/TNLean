/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UniformProfile
public import TNLean.Algebra.IntervalIntensity

/-!
# Fourier test for unshifted uniform windows

The first nonzero ring momentum is twice the frequency used for the
vacuum weight. The uniform window cannot have greater intensity there
or at any higher folded momentum.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

/-- Fourier intensity at a ring momentum. -/
theorem norm_windowWave_sq (hL : L ≤ N) (m : Fin N) :
    ‖windowWave hL m‖ ^ 2 = intensity L (ringMomentum m) := by
  have he : ‖windowWave hL m‖ ^ 2 = (windowWave hL m * star (windowWave hL m)).re := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [he, windowWave, star_sum, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have he' := pvbsSiteWave_shift hL m 0 j i
  rw [zero_sub, neg_add_eq_sub, show pvbsSiteWave N m 0 = 1 by simp [pvbsSiteWave],
    mul_one] at he'
  rw [← pvbsSiteWave_sub, he', Complex.exp_ofReal_mul_I_re, cos_neg]

/-- Dominance over all nonzero periodic waves. -/
theorem norm_windowWave_sq_le (hp : 0 < L) (hL : L ≤ N) {m : Fin N} (hm : m ≠ 0) :
    ‖windowWave hL m‖ ^ 2 ≤ (L : ℝ) ^ 2 * uniformWeight N L := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨u, hu, ht, he⟩ := exists_folded_momentum hm
  have hs : π / N * L ≤ π := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) pi_pos.le
  have hb := intensity_le hp (by positivity) hs
    ((div_le_div_of_nonneg_right (by linarith [pi_pos]) hn.le).trans hu) ht
  rw [norm_windowWave_sq, uniformWeight_mul (NeZero.pos N) hp]
  rcases he with rfl | rfl
  · exact hb
  rwa [intensity_reflect] at hb

end MPSTensor.WState
