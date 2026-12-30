/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRewardWaves
public import TNLean.MPS.Examples.PVBS.DickeWindowCounts

/-!
# A uniform one-particle reward on a long window

Unit reward on the local W line and a free local vacuum weight give
simple tests on all number sectors other than two. In a configuration
with `s≥2` particles the score is at most `s/(s-1)` times the number
of omitted sites. Thus it often suffices to solve a single two-particle
problem. These are project bounds.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

variable {w : ℝ}

/-- A vacuum reward `w` and a unit reward for one coherent excitation. -/
def singleProfile (w : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then w else if j = 1 then 1 else 0

theorem singleProfile_mem (hw : w ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    singleProfile w j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold singleProfile
  split_ifs
  · exact hw
  · exact ⟨zero_le_one, le_rfl⟩
  exact ⟨le_rfl, zero_le_one⟩

theorem windowScore_single_zero (hL : L ≤ N) (w : ℝ)
    (σ : Fin N → Fin 2) (hσ : weight σ = 0) :
    windowScore hL (singleProfile w) σ = N * w := by
  rw [windowScore_affine hL σ (u := w) (v := 0)
    (fun j hj ↦ by simp [show j = 0 by omega, singleProfile])]
  simp

theorem windowScore_single_one (hL : L ≤ N) (w : ℝ)
    (σ : Fin N → Fin 2) (hσ : weight σ = 1) :
    windowScore hL (singleProfile w) σ = N * w + L * (1 - w) := by
  rw [windowScore_affine hL σ (u := w) (v := 1 - w) (by
    intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp [singleProfile]), hσ]
  push_cast
  ring

/-- Count particles outside each contributing window. -/
theorem windowScore_single_mul_le (hL : L ≤ N) (hw : w ≤ 1)
    (σ : Fin N → Fin 2) (hσ : 2 ≤ weight σ) :
    windowScore hL (singleProfile w) σ * ((weight σ : ℝ) - 1) ≤
      ((N : ℝ) - L) * weight σ := by
  apply windowScore_mul_le
  intro j hj
  have ht : 2 ≤ (weight σ : ℝ) := by exact_mod_cast hσ
  rcases show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega with rfl | rfl | hj'
  · rw [Nat.cast_zero]
    change w * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ (weight σ : ℝ) - 1)]
  · simp [singleProfile]
  simpa [singleProfile, show j ≠ 0 by omega, show j ≠ 1 by omega] using
    sub_nonneg.mpr (show (j : ℝ) ≤ weight σ by exact_mod_cast hj)

/-- For `k≥2` the scalar test follows from a single threshold for
the vacuum reward. -/
theorem windowScore_single_le (hL : L ≤ N) (hw : w ≤ 1)
    (σ : Fin N → Fin 2) (hσ : 2 ≤ weight σ)
    (ht : ((N : ℝ) - L) * weight σ ≤ N * w * ((weight σ : ℝ) - 1)) :
    windowScore hL (singleProfile w) σ ≤ N * w := by
  have hh : 2 ≤ (weight σ : ℝ) := by exact_mod_cast hσ
  exact le_of_mul_le_mul_right ((windowScore_single_mul_le hL hw σ hσ).trans ht)
    (by linarith)

/-- One-sector test from any uniform Fourier bound. -/
theorem numberSector_single_one_le_of_wave (hp : 0 < L) (hL : L ≤ N) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ m ≠ 0, ‖windowWave hL m‖ ^ 2 ≤ (L : ℝ) ^ 2 * w) :
    numberSector
      (Interaction.translationInvariant N (layerReward (Fin L) (singleProfile w))).hamiltonian 1 ≤
    numberSector ((N * w) • (1 : Matrix _ _ ℂ) +
      (L * (1 - w)) • stateProjection (Fin N) 1) 1 := by
  have hh := (nonneg_iff_posSemidef.mp
    (layerReward_bounds (V := Fin L) (singleProfile_mem hw)).1).isHermitian
  refine numberSector_one_le_of_waves (Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_translationInvariant_term hh))
    (siteMatrix_layerReward_wave hL (singleProfile w)) ?_ (fun m hm ↦ ?_)
  · rw [windowSymbol_zero hL hp]
    simp [singleProfile]
    linarith
  have hp' : 0 < (L : ℝ) := Nat.cast_pos.mpr hp
  have he := ht m hm
  simp only [windowSymbol, singleProfile, ↓reduceIte, one_ne_zero]
  field_simp
  linarith only [he]

/-- One-sector test via the Fourier sum on the omitted sites. -/
theorem numberSector_single_one_le (hp : 0 < L) (hL : L ≤ N) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (ht : ((N : ℝ) - L) ^ 2 ≤ (L : ℝ) ^ 2 * w) :
    numberSector
      (Interaction.translationInvariant N (layerReward (Fin L) (singleProfile w))).hamiltonian 1 ≤
    numberSector ((N * w) • (1 : Matrix _ _ ℂ) +
      (L * (1 - w)) • stateProjection (Fin N) 1) 1 := by
  refine numberSector_single_one_le_of_wave hp hL hw fun m hm ↦ ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_windowWave_le hL hm) 2).trans ht

end MPSTensor.WState
