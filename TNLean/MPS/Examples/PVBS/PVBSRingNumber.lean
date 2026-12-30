/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingOrder
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberSector

/-!
# Exact minimum at every particle number on a PVBS ring

Restricting the spin Hamiltonian to weight `k` gives the sums of `k`
distinct energies from the appropriate parity band. The sorted angles
alternate sides of the nearest point. For even `k` the change of grid
cancels the endpoint correction to the trigonometric sum. The same
residual phase therefore appears at every filling, including `0` and `N`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial ManyBody.Fermion Real

namespace MPSTensor

variable {N : ℕ}

/-- The exact energy of the lowest `k`-particle state. The sine ratio
is well defined throughout the physical range `N ≥ 2`. -/
def pvbsRingSectorEnergy (q : ℂ) (N k : ℕ) : ℝ :=
  k - 2 * ‖q‖ / (1 + ‖q‖ ^ 2) * (sin (k * (π / N)) * cos ((q ^ N).arg / N) / sin (π / N))

private theorem residual_filled (q : ℂ) (N k : ℕ) :
    (if k % 2 = 0 then π - pvbsRingResidual q N ((-1) ^ k)
     else pvbsRingResidual q N ((-1) ^ k)) = |(q ^ N).arg| := by
  by_cases h : k % 2 = 0
  · have h₁ : (-1 : ℂ) ^ k = 1 := (Nat.even_iff.mpr h).neg_one_pow
    rw [ite_eq_left h, h₁, pvbsRingResidual, ite_eq_left rfl, sub_sub_cancel]
  · have h₁ : (-1 : ℂ) ^ k = -1 := (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow
    rw [ite_eq_right h, h₁, pvbsRingResidual, ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]

/-- Telescoping the first `k` modes gives the closed form. -/
theorem pvbsRingSectorEnergy_eq_sum (q : ℂ) (hN : 2 ≤ N) (k : ℕ) :
    pvbsRingSectorEnergy q N k =
      ∑ i ∈ Finset.range k, pvbsOrderedDispersion q N ((-1) ^ k) i := by
  simp only [pvbsOrderedDispersion, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_cosGridAngle _ hN, residual_filled]
  unfold pvbsRingSectorEnergy
  rw [show |(q ^ N).arg| / (N : ℝ) = |(q ^ N).arg / N| by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ N)], cos_abs]

variable [NeZero N]

/-- The entire characteristic polynomial in the physical spin sector
of weight `k`. The labels are in ascending one-particle order. -/
theorem charpoly_numberSector_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) (k : ℕ) :
    (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k},
        (X - C (↑(∑ i ∈ s.val, pvbsOrderedDispersion q N ((-1) ^ k) i.val) : ℂ)) := by
  have hp := neg_one_pow_eq_or ℂ k
  exact charpoly_numberSector k (d := fun i : Fin N ↦ pvbsOrderedDispersion q N ((-1) ^ k) i.val)
    (isHermitian_conjTranspose_mul_self _) (charpoly_pvbsRingFactor_ordered q hN hp)
    (fun _ hx ↦ hamiltonian_parentRingInteraction_pvbs_eq_quadratic q hN hp hx)

/-- Exact fixed-number ground energy, including the empty and fully
occupied chain. This refers to the physical spin compression. -/
theorem isLeast_numberSector_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N)
    {k : ℕ} (hk : k ≤ N) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue (toEuclideanLin
      (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k)) (μ : ℂ)}
        (pvbsRingSectorEnergy q N k) := by
  rw [pvbsRingSectorEnergy_eq_sum q hN]
  exact isLeast_numberSector (pvbsOrderedDispersion q N ((-1) ^ k))
    (monotone_pvbsOrderedDispersion q _ N) hk
    (charpoly_numberSector_parentRingInteraction_pvbs q hN k)

end MPSTensor
