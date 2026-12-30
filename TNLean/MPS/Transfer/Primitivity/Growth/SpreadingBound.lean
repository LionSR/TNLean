/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Spreading
public import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import TNLean.MPS.Transfer.Primitivity.Equivalence

/-!
# The optimal primitivity bound for quantum channels

For every normal complex tensor the vector-spreading index is at
most `D(D−1)+1`. For a channel one can use the same length as a
single test for primitivity, without choosing a Kraus representation
in the statement. The trace-preserving examples in `CompanionChannel`
attain the bound.

Project answers to Questions 2 and 3 of arXiv:1903.09439, lines 925–929 and 944–948.
-/

@[expose] public section

open Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}

/-- Sharp positive injectivity bound. The alphabet may be infinite. -/
theorem iIndex_le_companion (hA : Kraus.IsNormal A) : iIndex A ≤ D * (D - 1) + 1 :=
  (indices_le_blockInjectivityBound A hA).2

/-- Sharp vector-spreading bound without trace preservation. -/
theorem qIndex_le_companion (hA : Kraus.IsNormal A) : qIndex A ≤ D * (D - 1) + 1 :=
  (qIndex_le_iIndex A hA).trans (iIndex_le_companion hA)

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
