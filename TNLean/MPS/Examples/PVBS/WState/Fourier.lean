/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingFourier
public import TNLean.MPS.Examples.PVBS.WState.Placement
public import TNLean.Algebra.PinnedSine

/-!
# Dispersion of a translated spin interaction

Every Fourier wave diagonalizes the one-particle block of a
number-conserving interaction of arbitrary range. The local matrix
can be complex. For a real quadratic profile all nonconstant modes
lose at least the loss at the pinned frequency.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody SpinChain Fin.CommRing IntervalDispersion Real
open scoped ComplexOrder MatrixOrder

namespace MPSTensor

variable {N L : ℕ} [NeZero N]

/-- Momentum of the periodic wave in the positive Brillouin zone. -/
def ringMomentum (m : Fin N) : ℝ := 2 * π * m.val / N

theorem pvbsSiteWave_add (m x y : Fin N) :
    pvbsSiteWave N m (x + y) = pvbsSiteWave N m x * pvbsSiteWave N m y := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let k := (x.val + y.val) / N
  have hv : ((x + y).val : ℂ) = x.val + (y.val : ℂ) - N * k := by
    rw [eq_sub_iff_add_eq, Fin.val_add]
    exact_mod_cast Nat.mod_add_div (x.val + y.val) N
  unfold pvbsSiteWave
  rw [← Complex.exp_add]
  push_cast
  rw [hv]
  convert (Complex.exp_add _ _).trans
    (congrArg (· * Complex.exp _) (Complex.exp_nat_mul_two_pi_mul_I (m.val * k))) |>.trans
      (one_mul _) using 2
  push_cast
  field_simp
  ring

theorem sum_pvbsSiteWave {m : Fin N} (hm : m ≠ 0) : ∑ x, pvbsSiteWave N m x = 0 := by
  have h : ∃ y, pvbsSiteWave N m y ≠ 1 := by
    by_contra! hn
    exact hm ((linearIndependent_pvbsSiteWave N).injective (by
      funext x
      rw [hn x]
      simp [pvbsSiteWave]))
  obtain ⟨y, hy⟩ := h
  have he := Equiv.sum_comp (Equiv.addRight y) (pvbsSiteWave N m)
  simp only [Equiv.coe_addRight, pvbsSiteWave_add, ← sum_mul] at he
  exact (mul_eq_zero.mp (by rw [mul_sub, he, mul_one, sub_self] :
    (∑ x, pvbsSiteWave N m x) * (pvbsSiteWave N m y - 1) = 0)).resolve_right
      (sub_ne_zero.mpr hy)

private theorem wave_shift (hL : L ≤ N) (m x : Fin N) (i j : Fin L) :
    pvbsSiteWave N m (x - Fin.castLE hL i + Fin.castLE hL j) =
      Complex.exp ((-(ringMomentum m * (coord j - coord i)) : ℝ) * Complex.I) *
        pvbsSiteWave N m x := by
  apply mul_right_cancel₀ (show pvbsSiteWave N m (Fin.castLE hL i) ≠ 0 from Complex.exp_ne_zero _)
  rw [← pvbsSiteWave_add, add_right_comm, sub_add_cancel, pvbsSiteWave_add,
    mul_right_comm _ (pvbsSiteWave N m x), mul_comm (pvbsSiteWave N m x)]
  congr 1
  rw [pvbsSiteWave, pvbsSiteWave, ← Complex.exp_add, coord_sub, ringMomentum]
  congr 1
  push_cast
  rw [Fin.val_castLE, Fin.val_castLE]
  ring

namespace Dicke

/-- Fourier diagonalization for an arbitrary translated local matrix. -/
theorem siteMatrix_translationInvariant_wave (hL : L ≤ N)
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) (m : Fin N) :
    siteMatrix (Interaction.translationInvariant N A).hamiltonian *ᵥ pvbsSiteWave N m =
      (((N : ℂ) - L) * A 0 0 + ∑ i, ∑ j, siteMatrix A i j *
        Complex.exp ((-(ringMomentum m * (coord j - coord i)) : ℝ) * Complex.I)) •
          pvbsSiteWave N m := by
  funext x
  rw [siteMatrix_translationInvariant_mulVec hL hA, Pi.smul_apply, smul_eq_mul, add_mul]
  simp only [wave_shift, Finset.sum_mul, mul_assoc]

/-- The uniform projector removes precisely the zero frequency. -/
theorem siteMatrix_stateProjection_wave (m : Fin N) :
    siteMatrix (stateProjection (Fin N) 1) *ᵥ pvbsSiteWave N m =
      (if m = 0 then (1 : ℂ) else 0) • pvbsSiteWave N m := by
  funext x
  simp only [siteMatrix, mulVec, dotProduct, submatrix_apply, stateProjection_apply,
    weight_singleDown, and_self, ↓reduceIte, Fintype.card_fin, Nat.choose_one_right, ← mul_sum]
  by_cases h : m = 0
  · subst m
    simp [pvbsSiteWave, NeZero.ne N]
  simp [h, sum_pvbsSiteWave h]

end Dicke

namespace WState

omit [NeZero N] in
private theorem loss_reflect (L : ℕ) (t : ℝ) : loss L (2 * π - t) = loss L t := by
  unfold loss
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [coord_sub, show (2 * π - t) * ((j.val : ℝ) - i.val) =
      (((j.val : ℤ) - i.val : ℤ) : ℝ) * (2 * π) - t * (j.val - (i.val : ℝ)) by push_cast; ring,
    cos_int_mul_two_pi_sub]

theorem loss_frequency_le_momentum (hL : 2 ≤ L) (hN : L ≤ N) {m : Fin N} (hm : m ≠ 0) :
    loss L (frequency N L) ≤ loss L (ringMomentum m) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hu : frequency N L ≤ π / N :=
    div_le_div_of_nonneg_left pi_pos.le hn (le_add_of_nonneg_right (by positivity))
  have hb {θ : ℝ} := loss_le_of_le (θ := θ) hL (frequency_pos hL N).le
    ((frequency_le hL hN).trans (by norm_num))
  rcases le_total (ringMomentum m) π with h | h
  · apply hb (hu.trans _) h
    apply div_le_div_of_nonneg_right _ hn.le
    have hm' : 1 ≤ (m.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hm)
    nlinarith [pi_pos]
  rw [← loss_reflect L (ringMomentum m)]
  apply hb (hu.trans _) (by linarith)
  rw [ringMomentum, le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
  have hm' : (m.val : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
  nlinarith [pi_pos]

end WState

end MPSTensor
