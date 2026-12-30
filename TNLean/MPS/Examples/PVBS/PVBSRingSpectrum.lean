/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingFourier
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.ParityGap

/-!
# Full spectrum of the periodic one-species PVBS model

For odd particle number use the periodic one-particle energies. For
even particle number shift all wave numbers by half the spacing. Each
occupation pattern contributes one factor to the characteristic
polynomial. No resonance, noncriticality or nonzero hopping assumption
is required. This is a project calculation beyond the one-particle
dispersion of arXiv:1112.4097, Section II, following equation (8).
-/

@[expose] public section

noncomputable section

open Matrix Polynomial ManyBody.Fermion
open scoped Real

namespace MPSTensor

/-- Allowed single-mode energy in a parity sector. Even parity uses
half-integer momenta, odd parity uses integer momenta. -/
def pvbsParityDispersion (q : ℂ) (N : ℕ) (p : ℂ) : Fin N → ℝ :=
  pvbsPeriodicDispersion ‖q‖ (q.arg + if p = 1 then π / N else 0) N

theorem pvbsPeriodicDispersion_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (θ : ℝ) {N : ℕ}
    (m : Fin N) : 0 ≤ pvbsPeriodicDispersion μ θ N m := by
  have hh := (pvbsPeriodicMinDispersion_bounds μ hμ θ m.pos).1
  rw [pvbsPeriodicMinDispersion, dite_eq_left m.pos] at hh
  exact le_trans (by positivity) (hh.trans (Finset.inf'_le _ (Finset.mem_univ m)))

variable {N : ℕ} [NeZero N]

/-- Spectrum of the single-particle matrix with either boundary twist. -/
theorem charpoly_pvbsRingFactor (q : ℂ) (hN : 2 ≤ N) {p : ℂ} (hp : p = 1 ∨ p = -1) :
    let B := pvbsRingFactor q p N
    (Bᴴ * B).charpoly = ∏ m, (X - C (pvbsParityDispersion q N p m : ℂ)) := by
  let α : ℝ := if p = 1 then π / N else 0
  have hα : Complex.exp (((N : ℝ) * α : ℝ) * Complex.I) = -p := by
    unfold α
    rcases hp with rfl | rfl
    · rw [ite_eq_left rfl, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
        Complex.exp_pi_mul_I]
    · norm_num
  have he := charpoly_pvbsRingFactor_odd ‖q‖ (q.arg + α) hN
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I q] at he
  exact (charpoly_pvbsRingFactor_twist q p α hα).trans he

/-- **Periodic PVBS spectrum with multiplicities.** The parity of the
chosen subset specifies which Fourier grid to use for all its elements. -/
theorem charpoly_hamiltonian_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) :
    (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian.charpoly =
      ∏ σ : Fin N → Fin 2, (X - C (energy (fun i ↦ pvbsParityDispersion q N (parity σ) i) σ)) := by
  apply charpoly_of_parity_quadratic (fun p i ↦ pvbsParityDispersion q N p i)
  intro p hp
  exact ⟨_, isHermitian_conjTranspose_mul_self _, charpoly_pvbsRingFactor q hN hp,
    fun _ hx ↦ hamiltonian_parentRingInteraction_pvbs_eq_quadratic q hN hp hx⟩

/-- A scalar is a many-body eigenvalue precisely when it is the sum of
a subset on the correct Fourier grid. -/
theorem hasEigenvalue_hamiltonian_parentRingInteraction_pvbs_iff (q : ℂ) (hN : 2 ≤ N) {z : ℂ} :
    Module.End.HasEigenvalue
        (toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian) z ↔
      ∃ s : Finset (Fin N), z = ↑(∑ i ∈ s, pvbsParityDispersion q N ((-1) ^ s.card) i) :=
  hasEigenvalue_iff_of_parity_charpoly (pvbsParityDispersion q N)
    (charpoly_hamiltonian_parentRingInteraction_pvbs q hN)

/-- Testing one mode on the periodic grid and two distinct modes on the
shifted grid is sufficient for a gap on the full Hilbert space. -/
theorem isGapped_hamiltonian_parentRingInteraction_pvbs_iff_modes (q : ℂ) (hN : 2 ≤ N)
    {γ : ℝ} :
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ ↔
      (∀ i, pvbsPeriodicDispersion ‖q‖ q.arg N i = 0 ∨
        γ ≤ pvbsPeriodicDispersion ‖q‖ q.arg N i) ∧
      ∀ i j, i ≠ j → pvbsParityDispersion q N 1 i + pvbsParityDispersion q N 1 j = 0 ∨
        γ ≤ pvbsParityDispersion q N 1 i + pvbsParityDispersion q N 1 j := by
  rw [isGapped_iff_of_parity_spectrum (pvbsParityDispersion q N)
    (fun _ _ i ↦ pvbsPeriodicDispersion_nonneg (norm_nonneg q) _ i)
    (fun _ ↦ hasEigenvalue_hamiltonian_parentRingInteraction_pvbs_iff q hN)]
  norm_num [pvbsParityDispersion]

end MPSTensor
