/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSOpenOneParticle
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Spectrum
import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion
import TNLean.Algebra.CycleDirichlet

/-!
# Exact finite-volume spectrum and scaling of the open PVBS chain

For every complex parameter, each subset of the positive Dirichlet modes
contributes twice to the spectrum, with the doubling coming from the boundary
zero mode. The optimal finite-volume and uniform gaps follow. At criticality
the finite-size gap scales as `π²/(2N²)`. In the scaling window
`N (‖q‖ - 1) → c` the rescaled gap tends to `(π² + c²)/2`.

These are project results for the canonical nearest-neighbour model of
Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8).
-/

@[expose] public section

noncomputable section

open Matrix Polynomial ManyBody.Fermion Filter Real
open scoped Topology ComplexOrder

namespace MPSTensor

/-- The positive Dirichlet modes contribute all subset sums, each twice.
The square accounts for the zero mode even at accidental degeneracies. -/
theorem charpoly_hamiltonian_parentChainInteraction_pvbs (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian.charpoly =
      (∏ σ, (X - C (energy (fun m ↦ pvbsOpenDispersion ‖q‖ N m) σ))) ^ 2 := by
  rw [hamiltonian_parentChainInteraction_pvbs_eq_quadratic q hN]
  exact charpoly_quadratic_of_zero_mode (isHermitian_conjTranspose_mul_self _)
    (charpoly_pvbsOpenOneParticle q hN)

/-- The exact open-chain gap, including its finite-size correction. -/
def pvbsOpenGap (q : ℂ) (N : ℕ) : ℝ :=
  1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * cos (π / N)

/-- **Full finite-volume gap.** For arbitrary complex hopping, even on
the critical circle, a single Dirichlet mode realizes the first excitation. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_iff (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) {γ : ℝ} :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ ↔
      γ ≤ pvbsOpenGap q N := by
  obtain ⟨h, hle⟩ := isGapped_pvbsOpenOneParticle_exact q hN
  rw [hamiltonian_parentChainInteraction_pvbs_eq_quadratic q hN,
    isGapped_quadratic_iff_of_zero_mode (posSemidef_conjTranspose_mul_self _) h.1]
  exact ⟨hle γ, h.mono⟩

theorem pvbsOpenGap_pos (q : ℂ) {N : ℕ} (hN : 2 ≤ N) : 0 < pvbsOpenGap q N := by
  simpa [pvbsOpenGap, pvbsOpenDispersion] using
    pvbsOpenDispersion_pos ‖q‖ (norm_nonneg q) hN ⟨0, by omega⟩

/-- Splitting into the bulk mass and a finite-size kinetic contribution. -/
theorem pvbsOpenGap_eq_bulk_add (q : ℂ) (N : ℕ) :
    pvbsOpenGap q N =
      (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) +
        (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * (1 - cos (π / N)) := by
  rw [pvbsOpenGap, pvbsBulkGap_eq_one_sub]
  ring

private theorem le_pvbsOpenGap (q : ℂ) (N : ℕ) :
    (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) ≤ pvbsOpenGap q N := by
  rw [pvbsOpenGap_eq_bulk_add]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _)))

/-- **Sharp uniform gap.** The same constant is optimal on every
infinite tail of lengths, including the critical case. -/
theorem eventually_isGapped_hamiltonian_parentChainInteraction_pvbs_iff
    (q : ℂ) {γ : ℝ} :
    (∀ᶠ N : ℕ in atTop,
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) ↔
      γ ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) := by
  constructor
  · intro h
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pvbsOpenOneParticleGap q) ?_
    filter_upwards [h, eventually_ge_atTop 2] with N hgap hN
    exact (isGapped_hamiltonian_parentChainInteraction_pvbs_iff q hN).mp hgap
  intro h
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (isGapped_hamiltonian_parentChainInteraction_pvbs_iff q hN).mpr
    (h.trans (le_pvbsOpenGap q N))

/-- The optimal bulk gap is valid from the very first nontrivial length. -/
theorem forall_isGapped_hamiltonian_parentChainInteraction_pvbs_iff
    (q : ℂ) {γ : ℝ} :
    (∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) ↔
      γ ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) := by
  refine ⟨fun h ↦ (eventually_isGapped_hamiltonian_parentChainInteraction_pvbs_iff q).mp
    ((eventually_ge_atTop 2).mono fun _ hn ↦ h hn), fun h N hN ↦ ?_⟩
  exact (isGapped_hamiltonian_parentChainInteraction_pvbs_iff q hN).mpr
    (h.trans (le_pvbsOpenGap q N))

/-- Uniformly in the complex parameter, the error after the leading
finite-size correction is at most `π⁴/(24N⁴)`. -/
theorem pvbsOpenGap_error (q : ℂ) {N : ℕ} (hN : 0 < N) :
    let y := (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)
    let z := (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * (π ^ 2 / 2)
    0 ≤ z - (N : ℝ) ^ 2 * (pvbsOpenGap q N - y) ∧
    z - (N : ℝ) ^ 2 * (pvbsOpenGap q N - y) ≤ (π ^ 2 / N) ^ 2 / 24 := by
  dsimp only
  rw [pvbsOpenGap_eq_bulk_add, add_sub_cancel_left, mul_left_comm ((N : ℝ) ^ 2), ← mul_sub]
  have h := one_sub_cos_scaled_error π (Nat.cast_pos.mpr hN)
  have hw : 2 * ‖q‖ / (1 + ‖q‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (‖q‖ - 1)]
  exact ⟨mul_nonneg (by positivity) h.1, (mul_le_of_le_one_left h.1 hw).trans h.2⟩

/-- **Critical window.** If the radial displacement times the volume
tends to `c`, then the gap times the squared volume tends to
`(c² + π²)/2`. Neither the phase nor the side of approach matters. -/
theorem tendsto_sq_mul_pvbsOpenGap {q : ℕ → ℂ} {c : ℝ}
    (hq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖q n‖ - 1)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsOpenGap (q n) n)
      atTop (𝓝 ((c ^ 2 + π ^ 2) / 2)) := by
  exact Real.tendsto_sq_mul_cosine_dispersion (r := fun n ↦ ‖q n‖) (x := fun _ ↦ π)
    hq tendsto_const_nhds

end MPSTensor
