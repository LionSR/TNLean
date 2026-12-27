/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryMoments
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySmallGroups
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic moments and a same-curve pair

A single cycle of length `m` reads the number of `m`th roots of the identity.
At length two this separates the square and quaternion groups although their
entire negativity curves coincide.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix TensorPower PermutationRepresentation Equiv Finset

namespace TNLean.PEPS.RegularBoundary

private theorem rotation_cycle (n : ℕ) :
    (finRotate (n + 2)).IsCycleOn (↑(univ : Finset (Fin (n + 2)))) := by
  rw [← supportFinset_finRotate]
  convert (isCycle_finRotate (n := n)).isCycleOn using 1
  ext i
  simp

theorem rotation_gcd (n : ℕ) : periodGCD (finRotate (n + 2)) = n + 2 := by
  have he (i : Fin (n + 2)) :
      Function.minimalPeriod (finRotate (n + 2)) i = n + 2 := by
    have h (k : ℕ) : Function.minimalPeriod (finRotate (n + 2)) i ∣ k ↔ n + 2 ∣ k := by
      have hh := (rotation_cycle n).pow_apply_eq (mem_univ i) (n := k)
      rw [Perm.coe_pow, card_univ, Fintype.card_fin] at hh
      rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
      exact hh
    exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)
  unfold periodGCD
  apply Nat.dvd_antisymm
  · exact (gcd_dvd (s := univ) (f := Function.minimalPeriod (finRotate (n + 2)))
      (mem_univ 0)).trans (he 0).dvd
  · exact Finset.dvd_gcd fun i _ => (he i).symm.dvd

theorem rotation_cycles (n : ℕ) : Nat.card (Cycles (finRotate (n + 2))) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨Quotient.mk _ 0, ?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ i => exact Quotient.sound ((rotation_cycle n).2 (mem_univ i) (mem_univ 0))

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- At every length at least two the full cycle measures the power count. -/
theorem trace_rotation (n : ℕ) :
    (regularBoundaryDensity (G := G) (n + 1) *
      permOp (copyPerm G (n + 2)) (finRotate (n + 2))).trace =
        (↑(univ.filter fun g : G => g ^ (n + 2) = 1).card : ℂ) /
          (Fintype.card G : ℂ) ^ (n + 1) := by
  rw [trace_permutation, rotation_gcd, rotation_cycles, pow_one, pow_succ _ (n + 1)]
  field_simp

/-- Six elements of the square group square to the identity. -/
theorem trace_swap_square :
    (regularBoundaryDensity (G := DihedralGroup 4) 1 *
      permOp (copyPerm (DihedralGroup 4) 2) (finRotate 2)).trace = 3 / 4 := by
  rw [trace_rotation 0, DihedralGroup.card]
  rw [show (univ.filter fun g : DihedralGroup 4 => g ^ (0 + 2) = 1).card = 6 by decide]
  norm_num

/-- Only the two central elements of the quaternion group square to the identity. -/
theorem trace_swap_quaternion :
    (regularBoundaryDensity (G := QuaternionGroup 2) 1 *
      permOp (copyPerm (QuaternionGroup 2) 2) (finRotate 2)).trace = 1 / 4 := by
  rw [trace_rotation 0, QuaternionGroup.card]
  rw [show (univ.filter fun g : QuaternionGroup 2 => g ^ (0 + 2) = 1).card = 2 by decide]
  norm_num

end TNLean.PEPS.RegularBoundary
