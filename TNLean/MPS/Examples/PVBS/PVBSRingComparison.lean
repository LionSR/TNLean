/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingOrder
public import TNLean.MPS.Examples.PVBS.PVBSOpenSpectrum
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.SpectralSums
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Many-body spectral comparison for the two boundary conditions

At every threshold, closing the chain retains between one half and
all of the states below that threshold, with multiplicities. The same
comparison holds for any decreasing nonnegative spectral weight.
-/

@[expose] public section

open Matrix Polynomial ManyBody.Fermion
open scoped ComplexOrder

namespace MPSTensor

variable {N : ℕ} [NeZero N]

/-- The full periodic characteristic polynomial using the ordered
labels in the two parity bands. -/
theorem charpoly_parentRingInteraction_pvbs_ordered (q : ℂ) (hN : 2 ≤ N) :
    (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian.charpoly =
      ∏ σ : Fin N → Fin 2, (X - C (energy (fun i ↦
        pvbsOrderedDispersion q N (parity σ) i.val) σ)) := by
  apply charpoly_of_parity_quadratic (fun p (i : Fin N) ↦ pvbsOrderedDispersion q N p i.val)
  exact fun p hp ↦ ⟨_, isHermitian_conjTranspose_mul_self _,
    charpoly_pvbsRingFactor_ordered q hN hp,
    fun _ hx ↦ hamiltonian_parentRingInteraction_pvbs_eq_quadratic q hN hp hx⟩

/-- **Shifted interlacing on spin space.** Add a fictitious mode at
each band edge to bracket the periodic trace for any decreasing weight.
The factor two removes the free boundary mode from the open trace. -/
theorem pvbs_spectral_sum_shifted (q : ℂ) (hN : 2 ≤ N)
    {f : ℝ → ℝ} (hf : Antitone f) :
    let O := (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian
    let R := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
    let S (a : ℝ) := ∑ i, (f (O.eigenvalues i) + f (a + O.eigenvalues i))
    let v := 2 * ‖q‖ / (1 + ‖q‖ ^ 2)
    S (1 + v) ≤ 2 * ∑ i, f (R.eigenvalues i) ∧
      2 * ∑ i, f (R.eigenvalues i) ≤ S (1 - v) := by
  intro O R S v
  have hS (a : ℝ) : S a = 2 * ∑ σ : Fin (N - 1) → Fin 2,
      (f (∑ i ∈ occupied σ, pvbsOpenDispersion ‖q‖ N i) +
        f (a + ∑ i ∈ occupied σ, pvbsOpenDispersion ‖q‖ N i)) :=
    sum_eigenvalues_of_zero_mode_charpoly O (pvbsOpenDispersion ‖q‖ N)
      (charpoly_hamiltonian_parentChainInteraction_pvbs q hN) (fun x ↦ f x + f (a + x))
  rw [sum_eigenvalues_of_parity_charpoly R (fun p (i : Fin N) ↦ pvbsOrderedDispersion q N p i.val)
    (charpoly_parentRingInteraction_pvbs_ordered q hN), hS, hS]
  have hv : 0 ≤ v := by unfold v; positivity
  cases N with
  | zero => omega
  | succ n =>
    have h := sum_occupation_of_interlace
      (fun p (i : Fin (n + 1)) ↦ pvbsOrderedDispersion q (n + 1) p i.val)
      (pvbsOpenDispersion ‖q‖ (n + 1)) (a := 1 - v) (b := 1 + v)
      (fun p ↦ sub_le_sub_left (mul_le_of_le_one_right hv (Real.cos_le_one _)) 1)
      (fun p ↦ by
        unfold pvbsOrderedDispersion
        rw [sub_le_iff_le_add]
        have he := mul_le_mul_of_nonneg_left
          (Real.neg_one_le_cos (Real.cosGridAngle (pvbsRingResidual q (n + 1) p)
            (n + 1) (Fin.last n).val)) hv
        unfold v at *
        linarith only [he])
      (fun p i ↦ pvbsOrderedDispersion_interlace (N := n + 1) q p i) hf
    exact ⟨mul_le_mul_of_nonneg_left h.1 zero_le_two, mul_le_mul_of_nonneg_left h.2 zero_le_two⟩

/-- The two boundary conditions give comparable spectral sums for every
nonnegative decreasing observable, with a sharp factor two. -/
theorem pvbs_spectral_sum_comparison (q : ℂ) (hN : 2 ≤ N)
    {f : ℝ → ℝ} (hf : Antitone f) (hf' : ∀ x, 0 ≤ f x) :
    let O := (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian
    let R := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
    (∑ i, f (O.eigenvalues i)) ≤ 2 * ∑ i, f (R.eigenvalues i) ∧
      (∑ i, f (R.eigenvalues i)) ≤ ∑ i, f (O.eigenvalues i) := by
  intro O R
  have h := pvbs_spectral_sum_shifted q hN hf
  have he : 0 ≤ 1 - 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith only [sq_nonneg (‖q‖ - 1)]
  constructor
  · exact (Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (hf' _)).trans h.1
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    refine h.2.trans ?_
    rw [two_mul (∑ i, f (O.eigenvalues i)), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ add_le_add le_rfl (hf (le_add_of_nonneg_left he))

/-- **Counting functions.** At every cutoff `t` the number of ring
levels up to `t` lies between one half and all of the open-chain count. -/
theorem pvbs_count_le_comparison (q : ℂ) (hN : 2 ≤ N) (t : ℝ) :
    let O := (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian
    let R := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
    let cO := (Finset.univ.filter fun i ↦ O.eigenvalues i ≤ t).card
    let cR := (Finset.univ.filter fun i ↦ R.eigenvalues i ≤ t).card
    cO ≤ 2 * cR ∧ cR ≤ cO := by
  let f (x : ℝ) := if x ≤ t then (1 : ℝ) else 0
  have hf : Antitone f := by
    intro x y h
    unfold f
    split <;> split <;> norm_num
    linarith
  have h := pvbs_spectral_sum_comparison q hN hf (fun x ↦ by unfold f; split <;> norm_num)
  simp only [f, Finset.sum_boole] at h
  exact_mod_cast h

end MPSTensor
