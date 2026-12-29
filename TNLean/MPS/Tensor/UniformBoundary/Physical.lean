/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Overlap
public import TNLean.MPS.Tensor.UniformBoundary.Realization

/-!
# Uniform letters for an open chain with cyclic amplitudes

A translation-invariant state on a single ring with open bond at most \(K\)
has a translation-independent tuple of matrices of size at most \(2K^3+K^2\),
with a boundary of rank at most one. The bound uses only intervals of length at
most \(K^2+2K\). In terms of the middle Schmidt rank \(R\) alone one can take
\(K=R^2\). No compatibility of the input states at different lengths is assumed.
-/

@[expose] public section

noncomputable section

open ManyBody (cutRank interval)
open MPSTensor.UniformBoundary

namespace MPSTensor

variable {d K N : ℕ} {ψ : (Fin N → Fin d) → ℂ}

/-- Uniform open-boundary letters from the Schmidt ranks on short intervals. -/
theorem exists_boundary_of_short_cuts
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hr : ∀ k ≤ N, k ≤ K ^ 2 + 2 * K → cutRank (interval N 0 k) ψ ≤ K) :
    ∃ D ≤ 2 * K ^ 3 + K ^ 2, ∃ (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ),
      C.rank ≤ 1 ∧ ∀ σ, (C * Kraus.evalWord A (List.ofFn σ)).trace = ψ σ := by
  have hf (k) (hk : k ≤ K ^ 2 + 2 * K) : Module.finrank ℂ (rows (ofState ψ) k) ≤ K := by
    by_cases h : k ≤ N
    · rw [finrank_rows_eq_cutRank ψ h]
      exact hr k h hk
    rw [rows_eq_bot_of_lt ψ (by omega), finrank_bot]
    exact Nat.zero_le _
  obtain ⟨D, hD, A, C, hC, he⟩ := exists_boundary_of_rows (ofState_cyclic hti) hf N
  exact ⟨D, hD, A, C, hC, fun σ ↦ (he _ List.length_ofFn).trans (ofState_apply _ σ)⟩

/-- Uniform open-boundary letters from just the middle Schmidt rank. -/
theorem exists_boundary_of_middle_cut
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hr : cutRank (interval N 0 (N / 2)) ψ ≤ K) :
    ∃ D ≤ 2 * K ^ 6 + K ^ 4, ∃ (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ),
      C.rank ≤ 1 ∧ ∀ σ, (C * Kraus.evalWord A (List.ofFn σ)).trace = ψ σ := by
  rw [show 2 * K ^ 6 + K ^ 4 = 2 * (K ^ 2) ^ 3 + (K ^ 2) ^ 2 by ring]
  refine exists_boundary_of_short_cuts hti ?_
  intro k hk _
  rw [← finrank_rows_eq_cutRank _ hk]
  exact (finrank_rows_le_sq_middle hti k).trans (Nat.pow_le_pow_left hr 2)

end MPSTensor

/-- Homogenization of a site-dependent, rectangular open chain, keeping a
rank-one or zero boundary. The cost is independent of the physical length. -/
theorem OBCChainTensor.exists_uniform_boundary {d K N : ℕ} (B : OBCChainTensor d K N)
    (hti : B.IsTranslationInvariantState) :
    ∃ D ≤ 2 * K ^ 3 + K ^ 2, ∃ (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ),
      C.rank ≤ 1 ∧ ∀ σ, (C * Kraus.evalWord A (List.ofFn σ)).trace = B.coeff σ :=
  MPSTensor.exists_boundary_of_short_cuts hti fun k hk _ ↦
    (B.cutRank_coeff_le ⟨k, by omega⟩).trans (B.bondDim_le _)
