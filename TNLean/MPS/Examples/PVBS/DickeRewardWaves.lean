/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRewards
public import TNLean.MPS.Examples.PVBS.WState.Fourier

/-!
# One-particle spectrum of translated Dicke rewards

The form factor is the squared modulus of the window's Fourier sum.
For a nonzero momentum it can equally be taken on the complementary
window. This gives a bound in the number of omitted sites.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor

variable {N L : ℕ} [NeZero N]

omit [NeZero N] in
theorem norm_pvbsSiteWave (m i : Fin N) : ‖pvbsSiteWave N m i‖ = 1 := by
  simpa only [pvbsSiteWave, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * m.val * i.val / N))

theorem pvbsSiteWave_sub (m i j : Fin N) :
    pvbsSiteWave N m (i - j) = pvbsSiteWave N m i * star (pvbsSiteWave N m j) := by
  have he : pvbsSiteWave N m j * star (pvbsSiteWave N m j) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pvbsSiteWave]
    simp
  rw [← mul_one (pvbsSiteWave N m (i - j)), ← he, ← mul_assoc, ← pvbsSiteWave_add,
    sub_add_cancel]

namespace Dicke

/-- Fourier sum over the initial interval. -/
def windowWave (hL : L ≤ N) (m : Fin N) : ℂ :=
  ∑ i : Fin L, pvbsSiteWave N m (Fin.castLE hL i)

theorem windowWave_zero (hL : L ≤ N) : windowWave hL 0 = L := by
  simp [windowWave, pvbsSiteWave]

/-- Every oscillating mode has zero total, so its window transform
is bounded by the size of the omitted region. -/
theorem norm_windowWave_le (hL : L ≤ N) {m : Fin N} (hm : m ≠ 0) :
    ‖windowWave hL m‖ ≤ (N : ℝ) - L := by
  let S := univ.map (Fin.castLEEmb hL)
  have he : windowWave hL m + ∑ i ∈ Sᶜ, pvbsSiteWave N m i = 0 := by
    have h := (sum_add_sum_compl S (pvbsSiteWave N m)).trans (sum_pvbsSiteWave hm)
    unfold S at h
    rw [sum_map] at h
    exact h
  rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pvbsSiteWave, card_compl, S, Nat.cast_sub hL])

/-- Exact one-particle eigenvalue, including the vacuum contribution. -/
def windowSymbol (hL : L ≤ N) (a : ℕ → ℝ) (m : Fin N) : ℝ :=
  ((N : ℝ) - L) * a 0 + a 1 / L * ‖windowWave hL m‖ ^ 2

theorem windowSymbol_zero (hL : L ≤ N) (hp : 0 < L) (a : ℕ → ℝ) :
    windowSymbol hL a 0 = ((N : ℝ) - L) * a 0 + L * a 1 := by
  have hp' : (0 : ℝ) < L := Nat.cast_pos.mpr hp
  rw [windowSymbol, windowWave_zero, Complex.norm_natCast]
  field_simp

private theorem windowWave_sum (hL : L ≤ N) (m x : Fin N) (z : ℂ) :
    ∑ i : Fin L, ∑ j : Fin L, z * pvbsSiteWave N m (x - Fin.castLE hL i + Fin.castLE hL j) =
      z * (↑(‖windowWave hL m‖ ^ 2) : ℂ) * pvbsSiteWave N m x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def]
  simp only [pvbsSiteWave_add, pvbsSiteWave_sub, ← mul_assoc, ← mul_sum, ← sum_mul,
    windowWave, star_sum]
  ring

/-- The site matrix is diagonalized by the periodic Fourier basis
even when a window covers more than half the ring. -/
theorem siteMatrix_layerReward_wave (hL : L ≤ N) (a : ℕ → ℝ) (m : Fin N) :
    siteMatrix (Interaction.translationInvariant N (layerReward (Fin L) a)).hamiltonian *ᵥ
      pvbsSiteWave N m = (windowSymbol hL a m : ℂ) • pvbsSiteWave N m := by
  have he (i j : Fin L) : siteMatrix (layerReward (Fin L) a) i j = (a 1 : ℂ) / L := by
    simp [siteMatrix, layerReward, weight_singleDown, div_eq_mul_inv]
  have hz : layerReward (Fin L) a 0 0 = (a 0 : ℂ) := by
    simp [layerReward, (weight_eq_zero_iff (0 : Fin L → Fin 2)).mpr rfl]
  funext x
  rw [siteMatrix_translationInvariant_mulVec hL (layerReward_weight a), hz]
  simp only [he, windowWave_sum hL, Pi.smul_apply, smul_eq_mul, windowSymbol,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, add_mul]

end Dicke

end MPSTensor
