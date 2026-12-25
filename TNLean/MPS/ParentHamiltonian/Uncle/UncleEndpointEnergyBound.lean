/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleTrialPinnedWalls
import TNLean.MPS.ParentHamiltonian.Uncle.UncleTrialTransferNorm
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicRestrictionNorm
import TNLean.Algebra.InstanceShortcuts

/-!
# The actual finite two-wall trial has linear energy

At each endpoint bond the trial may be replaced by a five-segment trial with
one wall pinned there. The squared norms of these four pinned trials grow at most
linearly in the remaining moving-wall length, uniformly in all padding.
The exact cyclic norm partition removes the redundant exterior-window
labels. Together with the derived endpoint residuals this bounds the actual
source trial energy by a constant times N, with no supplied state-rate or
energy-support premise.

Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1289–1296.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder MatrixOrder

namespace MPSTensor

open ManyBody.Interaction (translationInvariant)

variable {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}

omit [DecidableEq α] in
/-- The four actual globally pinned states have a common linear
squared-norm bound in N+1, under precisely the normalized block inputs
needed for their actual one-wall Gram bounds. No state-rate premise is
supplied. Source: arXiv:1210.6613, Lemma lowenergystates, lines 1289–1296. -/
theorem norm_uncleTrialPinnedGlobalState_sq_le_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hB : Kraus.mapLM B 1 = 1)
    (ρA : Matrix (Fin a) (Fin a) ℂ) (hρA : ρA.PosDef)
    (ρB : Matrix (Fin b) (Fin b) ℂ) (hρB : ρB.PosDef)
    (hfixA : Kraus.adjointMap A ρA = ρA) (hfixB : Kraus.adjointMap B ρB = ρB)
    (hAB : Kraus.mixedMapSpectralRadius A B < 1)
    (hBA : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N) (i : Fin (6 * N + 1)),
      i ∈ uncleTrialEndpointBonds N hN →
        ‖uncleTrialPinnedGlobalState A B R L N hN i‖ ^ 2 ≤ C * ((N + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨CR, hCR, hR⟩ := norm_uncleTwoWallTrial_one_wall_sq_le_mul
    A B R L hA hB ρB hρB hfixB hBA
  obtain ⟨CL, hCL, hL⟩ := norm_uncleTwoWallTrial_second_wall_sq_le_mul
    A B R L hA hB ρA hρA hfixA hAB
  let C := max CR CL
  have hC : 0 < C := lt_of_lt_of_le hCR (le_max_left _ _)
  refine ⟨C, hC, fun N hN i hi ↦ ?_⟩
  have h01 : N - 1 < 2 * N := by omega
  have h12 : 2 * N < 4 * N - 1 := by omega
  have h23 : 4 * N - 1 < 5 * N := by omega
  have hRC : CR ≤ C := le_max_left _ _
  have hLC : CL ≤ C := le_max_right _ _
  have hRcast (p q s t : ℕ) (hlen : p + 1 + q + s + t = 6 * N + 1) :
      ‖(WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (fun σ ↦ uncleTwoWallTrial A B R L p 1 q s t (σ ∘ Fin.cast hlen))‖ ^ 2 ≤
          C * s := by
    rw [norm_uncleTwoWallTrial_cast A B R L p 1 q s t (6 * N + 1) hlen]
    exact (hR p q s t).trans
      (mul_le_mul_of_nonneg_right hRC (Nat.cast_nonneg s))
  have hLcast (p r q t : ℕ) (hlen : p + r + q + 1 + t = 6 * N + 1) :
      ‖(WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (fun σ ↦ uncleTwoWallTrial A B R L p r q 1 t (σ ∘ Fin.cast hlen))‖ ^ 2 ≤
          C * r := by
    rw [norm_uncleTwoWallTrial_cast A B R L p r q 1 t (6 * N + 1) hlen]
    exact (hL p r q t).trans
      (mul_le_mul_of_nonneg_right hLC (Nat.cast_nonneg r))
  rcases (mem_uncleTrialEndpointBonds_iff N hN i).mp hi with rfl | rfl | rfl | rfl
  · simpa only [uncleTrialPinnedGlobalState, ite_true] using
      hRcast N (3 * N - 1) (N + 1) N (by omega)
  · simpa only [uncleTrialPinnedGlobalState, ite_true, ite_eq_right (ne_of_gt h01)] using
      hRcast (2 * N) (2 * N - 1) (N + 1) N (by omega)
  · simpa only [uncleTrialPinnedGlobalState, ite_true,
      ite_eq_right (ne_of_gt (h01.trans h12)), ite_eq_right (ne_of_gt h12)] using
      hLcast N (N + 1) (2 * N - 1) (2 * N) (by omega)
  · simpa only [uncleTrialPinnedGlobalState, ite_true,
      ite_eq_right (ne_of_gt (h01.trans (h12.trans h23))),
      ite_eq_right (ne_of_gt (h12.trans h23)), ite_eq_right (ne_of_gt h23)] using
      hLcast N (N + 1) (3 * N - 1) N (by omega)

/-- The energy of the actual source two-wall trial is uniformly O(N).
The bound is derived from the actual four pinned residuals, actual Gram
estimates and the exact cyclic norm partition, rather than a supplied
energy or state-rate condition. These are the source normalized-block
hypotheses used for the variational construction; no injective perturbation
or generic nonvanishing is needed for this energy upper bound alone.
Source: arXiv:1210.6613, Lemma lowenergystates, item 3, lines 1289–1296. -/
theorem re_inner_hamiltonian_uncleInteraction_trial_le_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hB : Kraus.mapLM B 1 = 1)
    (ρA : Matrix (Fin a) (Fin a) ℂ) (hρA : ρA.PosDef)
    (ρB : Matrix (Fin b) (Fin b) ℂ) (hρB : ρB.PosDef)
    (hfixA : Kraus.adjointMap A ρA = ρA) (hfixB : Kraus.adjointMap B ρB = ρB)
    (hAB : Kraus.mixedMapSpectralRadius A B < 1)
    (hBA : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      let φ := (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (uncleTwoWallTrialSource A B R L N)
      (⟪Matrix.toEuclideanLin
          (translationInvariant (6 * N + 1) (uncleInteraction A B R L)).hamiltonian φ, φ⟫_ℂ).re ≤ C
            * N := by
  obtain ⟨C, hC, hPinned⟩ := norm_uncleTrialPinnedGlobalState_sq_le_mul A B R L hA hB
    ρA hρA ρB hρB hfixA hfixB hAB hBA
  refine ⟨8 * C, by positivity, fun N hN ↦ ?_⟩
  dsimp only
  by_cases hd : Fintype.card α = 0
  · have hzero : uncleTwoWallTrialSource A B R L N = 0 := by
      funext σ
      exact (Fintype.card_eq_zero_iff.mp hd).elim (σ ⟨0, by omega⟩)
    simp only [hzero, map_zero, inner_zero_left, Complex.zero_re]
    positivity
  calc
    _ ≤ (((Fintype.card α ^ 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ uncleTrialEndpointBonds N hN,
        ∑ τ : (Fin (6 * N + 1) → α), ‖LinearMap.withLpMap 2 (cyclicRestrictₗ 2 i τ)
          (uncleTrialPinnedGlobalState A B R L N hN i)‖ ^ 2 :=
      re_inner_hamiltonian_uncleInteraction_trial_le_pinned_norms A B R L N hN
    _ = ∑ i ∈ uncleTrialEndpointBonds N hN,
        ‖uncleTrialPinnedGlobalState A B R L N hN i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        inv_pow_mul_sum_norm_sq_withLpMap_cyclicRestrictₗ hd (by omega) i _
    _ ≤ ∑ _i ∈ uncleTrialEndpointBonds N hN, C * ((N + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ hPinned N hN i hi
    _ = 4 * (C * ((N + 1 : ℕ) : ℝ)) := by
      simp only [Finset.sum_const, uncleTrialEndpointBonds_card, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 8 * C * N := by
      push_cast
      have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hN)
      linarith [mul_le_mul_of_nonneg_left hNreal hC.le]

end MPSTensor
