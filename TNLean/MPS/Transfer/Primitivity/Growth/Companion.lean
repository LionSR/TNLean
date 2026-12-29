/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Channel
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Sharp
import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.SmallDimension
import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import QICLean.Kraus.Wielandt.Inequality.Shitov
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sharp blocking thresholds for low ranks and small dimensions

The bound `q ≤ i ≤ D(D−1)+1` holds if the one-letter span contains a
rank-one or corank-one matrix, or a matrix of nonzero trace. It holds
unconditionally in dimensions at most five. These project results
refer to arXiv:1903.09439, Questions 2 and 3.
-/

@[expose] public section

open Matrix Module LinearMap

namespace MPSTensor

variable {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}
  {X : Matrix (Fin D) (Fin D) ℂ}

/-- A single test encompassing both extreme ranks, nonzero trace, and
bond dimensions at most five. It applies to any linear combination. -/
theorem indices_le_companion_of_letter [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1)
    (hh : X.rank = 1 ∨ X.rank + 1 = D ∨ X.trace ≠ 0 ∨ D ≤ 5) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 := by
  by_cases hd : 2 ≤ D
  · let e : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ] End ℂ (Fin D → ℂ) := Matrix.toLinAlgEquiv'
    refine ⟨qIndex_le_iIndex A hA, Nat.sInf_le ⟨Nat.succ_pos _, ?_⟩⟩
    obtain ⟨N, hN, he⟩ := hA
    unfold Kraus.IsNBlkInjective at he
    rw [Kraus.wordSpan_eq_span_range_pow, WordGrowth.matrix_pow_eq_top_iff] at he ⊢
    rw [Kraus.wordSpan_eq_span_range_pow, pow_one] at hx
    have hx' := Submodule.mem_map_of_mem (f := e.toLinearMap) hx
    have hF : finrank ℂ (Fin D → ℂ) = D := by simp
    have hd' : 2 ≤ finrank ℂ (Fin D → ℂ) := hF.symm ▸ hd
    have hr : finrank ℂ (range (e X)) = X.rank := finrank_range_mulVecLin _
    have hk : finrank ℂ (Fin D → ℂ) * (finrank ℂ (Fin D → ℂ) - 1) + 1 ≤ D * (D - 1) + 1 :=
      by rw [hF]
    rcases hh with hh | hh | hh | hh
    · exact WordGrowth.full_of_rank_one hd' hN he hk hx' (hr.trans hh)
    · apply WordGrowth.full_of_corank_one hd' hN he hk hx'
      have ht := (e X).finrank_range_add_finrank_ker
      rw [hr, hF] at ht
      exact Nat.add_left_cancel (ht.trans hh.symm)
    · apply WordGrowth.full_of_trace hd' hN he hk hx'
      change LinearMap.trace ℂ _ X.mulVecLin ≠ 0
      rwa [Matrix.trace_mulVecLin_eq]
    · exact WordGrowth.Pencil.full_of_le_five hd' (hF.le.trans hh) hN he hk
  simpa [show D = 1 by have := NeZero.pos D; omega, blockInjectivityBound] using
    indices_le_blockInjectivityBound A hA

/-- Rank one, with arbitrary trace. -/
theorem indices_le_of_rank_one [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (hr : X.rank = 1) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 :=
  indices_le_companion_of_letter hA hx (.inl hr)

/-- Corank one, with arbitrary spectrum. -/
theorem indices_le_of_corank_one [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (hr : X.rank + 1 = D) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 :=
  indices_le_companion_of_letter hA hx (.inr (.inl hr))

/-- Nonzero trace, including the case of an invertible witness. -/
theorem indices_le_companion_of_trace [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (ht : X.trace ≠ 0) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 :=
  indices_le_companion_of_letter hA hx (.inr (.inr (.inl ht)))

/-- The sharp companion threshold for arbitrary alphabets in small dimensions. -/
theorem indices_le_companion_of_le_five [NeZero D] (hA : Kraus.IsNormal A) (hd : D ≤ 5) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 :=
  indices_le_companion_of_letter hA (Submodule.zero_mem _) (.inr (.inr (.inr hd)))

/-- The sharp upper bound for a qutrit, allowing arbitrary alphabets. -/
theorem indices_le_seven {K : MPTensor α (Fin 3)} (hK : Kraus.IsNormal K) :
    qIndex K ≤ iIndex K ∧ iIndex K ≤ 7 :=
  indices_le_companion_of_le_five hK (by decide)

end MPSTensor
