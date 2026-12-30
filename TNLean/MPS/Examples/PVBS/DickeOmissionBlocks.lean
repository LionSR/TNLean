/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeOmissionCoefficients

/-!
# Exact blocks of the interaction omitting one site

In every nontrivial number sector, translations of a local Dicke
reward on all but one site sum to a linear combination of two
orthogonal projections. The coefficients are the two possible
nonzero rewards. This gives a scalar sufficient condition for an
admissible gap. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {N k : ℕ} [NeZero N] {a : ℕ → ℝ} {c δ : ℝ}

local notation "R" => layerReward (Fin (N - 1)) a
local notation "P" => stateProjection (Fin N) k
local notation "Q" => fluctuationProjection (Fin N) k
local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N R)

/-- **Two projections on each number block.** The first has rank
one, the second has rank `N-1`, and they have orthogonal ranges. -/
theorem numberSector_omission (hk : 0 < k) (hN : k < N) (a : ℕ → ℝ) :
    numberSector (Interaction.translationInvariant N (layerReward (Fin (N - 1)) a)).hamiltonian k =
      numberSector (omissionScore N k a • P + omissionFluctuation N k a • Q) k := by
  have he := congrArg Complex.ofReal (omissionCoeff_score hk hN a)
  have hf : omissionFluctuation N k a * (pairCount N k)⁻¹ =
      omissionCoeff N a k + omissionCoeff N a (k - 1) := by
    rw [← omissionCoeff_fluctuation hk hN a, mul_assoc, mul_inv_cancel₀ (pairCount_pos hk hN).ne',
      mul_one]
  ext σ τ
  have hσ : weight σ.val = k := σ.property
  have hτ : weight τ.val = k := τ.property
  simp only [numberSector, submatrix_apply, omission_kernel a hσ hτ, Matrix.add_apply,
    Matrix.smul_apply, stateProjection_apply, hσ, hτ, and_self, ↓reduceIte, Fintype.card_fin,
    fluctuationProjection, columnProjection, smul_smul, hf, Complex.real_smul]
  push_cast at he ⊢
  linear_combination he

/-- Controlling the centered mode suffices on the target sector. -/
theorem numberSector_omission_le (hk : 0 < k) (hN : k < N) (hc : 0 ≤ c)
    (he : omissionScore N k a = c + δ) (hf : omissionFluctuation N k a ≤ c) :
    numberSector H k ≤ numberSector (c • (1 : Matrix _ _ ℂ) + δ • P) k := by
  have hN' : k < Fintype.card (Fin N) := by simpa
  have hp := isStarProjection_stateProjection hN'.le
  have hq := isStarProjection_fluctuationProjection hk hN'
  have hsum := (hp.add hq (stateProjection_mul_fluctuationProjection k)).le_one
  rw [numberSector_omission hk hN, he]
  apply numberSector_mono
  calc
    _ ≤ (c + δ) • P + c • Q :=
      add_le_add_right (smul_le_smul_of_nonneg_right hf hq.nonneg) _
    _ = c • (P + Q) + δ • P := by rw [smul_add, add_smul]; abel
    _ ≤ _ := add_le_add_left (smul_le_smul_of_nonneg_left hsum hc) _

/-- A scalar sufficient test for selecting a unique Dicke ground state
by translates on `N-1` sites. -/
theorem realizesGap_of_omission (hk : 0 < k) (hN : k < N) (hc : 0 ≤ c) (hδ : 0 < δ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (he : omissionScore N k a = c + δ)
    (hf : omissionFluctuation N k a ≤ c)
    (hu : ∀ j ≤ N, j ≠ k → omissionScore N j a ≤ c) :
    (Interaction.translationInvariant N (1 - R)).RealizesGap (amplitude (Fin N) k)
      ((N : ℝ) - (c + δ)) δ := by
  refine realizesGap_of_windowScore hN.le (Nat.sub_le N 1) hδ ha ?_ ?_
    (numberSector_omission_le hk hN hc he hf)
  · intro σ hσ
    rw [windowScore_pred, hσ]
    exact he
  intro σ hσ
  rw [windowScore_pred]
  exact hu _ (by simpa using weight_le_card σ) hσ

end MPSTensor.Dicke
