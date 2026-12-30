/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingComparison
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Thermal

/-!
# Partition functions of the open and periodic PVBS chains

Both Gibbs traces reduce to products over one-particle levels. The
boundary-condition comparison is uniform in temperature, including
the critical circle and all resonances.
-/

@[expose] public section

open Matrix ManyBody ManyBody.Fermion
open scoped ComplexOrder

namespace MPSTensor

variable {N : ℕ}

/-- The open partition function includes a free zero mode. -/
theorem gibbsTrace_parentChainInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) (β : ℝ) :
    gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β =
      2 * modeProduct (pvbsOpenDispersion ‖q‖ N) β 1 :=
  gibbsTrace_of_zero_mode_charpoly
    (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian
    _ (charpoly_hamiltonian_parentChainInteraction_pvbs q hN) β

variable [NeZero N]

/-- The ring partition function combines both parity sectors. -/
theorem gibbsTrace_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) (β : ℝ) :
    gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β =
      ((modeProduct (pvbsParityDispersion q N 1) β 1 +
        modeProduct (pvbsParityDispersion q N 1) β (-1)) +
       (modeProduct (pvbsParityDispersion q N (-1)) β 1 -
        modeProduct (pvbsParityDispersion q N (-1)) β (-1))) / 2 :=
  gibbsTrace_of_parity_charpoly
    (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
    (pvbsParityDispersion q N) (charpoly_hamiltonian_parentRingInteraction_pvbs q hN) β

/-- The Boltzmann factors of the two band edges give two-sided control
on the ratio of the Gibbs traces, uniform in the twist. -/
theorem pvbs_gibbsTrace_shifted (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    let O := gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β
    let R := gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β
    let v := 2 * ‖q‖ / (1 + ‖q‖ ^ 2)
    (1 + Real.exp (-β * (1 + v))) * O ≤ 2 * R ∧
      2 * R ≤ (1 + Real.exp (-β * (1 - v))) * O := by
  have h := pvbs_spectral_sum_shifted q hN (f := fun x ↦ Real.exp (-β * x))
    (fun _ _ h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ)))
  dsimp only at h ⊢
  rw [gibbsTrace_eq_sum
      (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian,
    gibbsTrace_eq_sum
      (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian]
  simp only [mul_add, Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simpa only [mul_add, Real.exp_add, add_mul, one_mul, mul_one] using h

/-- Cutting the ring increases the partition function by a factor in
`[1,2]`, uniformly in length, hopping and nonnegative inverse temperature. -/
theorem pvbs_gibbsTrace_comparison (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    let O := gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β
    let R := gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β
    O ≤ 2 * R ∧ R ≤ O := by
  dsimp only
  rw [gibbsTrace_eq_sum
      (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian,
    gibbsTrace_eq_sum
      (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian]
  exact pvbs_spectral_sum_comparison q hN (f := fun x ↦ Real.exp (-β * x))
    (fun _ _ h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ)))
    (fun _ ↦ (Real.exp_pos _).le)

end MPSTensor
