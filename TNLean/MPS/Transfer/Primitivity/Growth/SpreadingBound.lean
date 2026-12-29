/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Spreading
public import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Threshold
import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import TNLean.MPS.Transfer.Primitivity.Equivalence
import QICLean.Kraus.Wielandt.Inequality.Shitov
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The optimal primitivity bound for quantum channels

For every normal complex tensor the vector-spreading index is at
most `D(D−1)+1`. For a channel one can use the same length as a
single test for primitivity, without choosing a Kraus representation
in the statement. The trace-preserving examples in `CompanionChannel`
attain the bound.

Project answer to Question 2 of arXiv:1903.09439, lines 925–929.
-/

@[expose] public section

open Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}

/-- Sharp positive vector-spreading bound. No trace preservation or
finiteness assumption on the alphabet is needed. -/
theorem qIndex_le_companion (hA : Kraus.IsNormal A) : qIndex A ≤ D * (D - 1) + 1 := by
  by_cases hd : 2 ≤ D
  · apply (qIndex_le_iff_of_isNormal hA (Nat.succ_pos _)).mpr
    intro v hv
    apply Kraus.vectorSpreadSpan_eq_top_iff.mpr
    obtain ⟨N, hn, he⟩ := hA
    unfold Kraus.IsNBlkInjective at he
    rw [Kraus.wordSpan_eq_span_range_pow] at he ⊢
    simpa only [Fintype.card_fin] using
      WordGrowth.matrix_transitive_companion (by simpa using hd) hn he hv
  obtain ⟨hq, hi⟩ := indices_le_blockInjectivityBound A hA
  exact hq.trans (hi.trans (by interval_cases D <;> decide))

/-- The positive injectivity index is at most one more than the
optimal vector-spreading threshold. -/
theorem iIndex_le_companion_succ (hA : Kraus.IsNormal A) : iIndex A ≤ D * (D - 1) + 2 := by
  by_cases hd : 2 ≤ D
  · apply (iIndex_le_iff_of_isNormal hA (Nat.succ_pos _)).mpr
    obtain ⟨N, hn, he⟩ := hA
    unfold Kraus.IsNBlkInjective at he ⊢
    rw [Kraus.wordSpan_eq_span_range_pow] at he ⊢
    exact WordGrowth.matrix_full_after_companion (by simpa using hd) hn he (by simp)
  exact (indices_le_blockInjectivityBound A hA).2.trans (by interval_cases D <;> decide)

/-- A trace-preserving family is normal exactly when this one power
of its channel is positivity improving. -/
theorem isNormal_iff_companion_improving [Fintype α] [NeZero D] (htp : Kraus.IsTP A) :
    Kraus.IsNormal A ↔ IsPositivityImproving (Kraus.mapLM A ^ (D * (D - 1) + 1)) := by
  rw [Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
  refine ⟨fun h ↦ (qIndex_le_iff_of_isNormal h (Nat.succ_pos _)).mp (qIndex_le_companion h),
    fun hv ↦ ?_⟩
  have hab := (primitivity_tfae A htp).out 1 2
  exact hab.mp ⟨_, Nat.succ_pos _, hv⟩

/-- Representation-independent sharp test for a quantum channel. -/
theorem channel_improving_iff_companion [NeZero D]
    {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hE : IsChannel E) :
    (∃ n : ℕ, 0 < n ∧ IsPositivityImproving (E ^ n)) ↔
      IsPositivityImproving (E ^ (D * (D - 1) + 1)) := by
  obtain ⟨r, K, rfl, htp⟩ := hE.exists_kraus_map_eq_and_normalized
  refine ⟨?_, fun h ↦ ⟨_, Nat.succ_pos _, h⟩⟩
  rintro ⟨n, hn, hp⟩
  apply (isNormal_iff_companion_improving (A := K) htp).mp
  have hab := (primitivity_tfae K htp).out 1 2
  exact hab.mp ⟨n, hn,
    (Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K n).mp hp⟩

end MPSTensor
