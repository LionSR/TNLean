/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Definitions
public import QICLean.Kraus.Blocking
public import QICLean.Kraus.Wielandt.QuantumWielandt
import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Kraus.Wielandt.Inequality.Shitov
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# A uniform blocking length of `D² − 1`

For a normal tensor the nonnegative threshold is at most `D² − 1`,
with natural subtraction. A one-dimensional bond already spans at length
zero. For positive block lengths use `max 1 (D² − 1)`.

Project result for the questions of arXiv:1903.09439, `FinalversionOP.tex`,
lines 925–929 and 944–948, sharpening Shitov's `D² + 2D − 3` bound.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Kraus

variable {α : Type*} {D k : ℕ} {A : α → Matrix (Fin D) (Fin D) ℂ}

/-- All lengths at least `D² − 1` have full matrix span, allowing an empty
word when the bond has dimension zero or one. -/
theorem IsNormal.isNBlkInjective_of_sq_sub_one_le (hA : IsNormal A)
    (hk : D ^ 2 - 1 ≤ k) : IsNBlkInjective A k := by
  by_cases hd : 2 ≤ D
  · obtain ⟨N, hN, he⟩ := hA
    unfold IsNBlkInjective at he ⊢
    rw [wordSpan_eq_span_range_pow] at he ⊢
    exact MPSTensor.WordGrowth.matrix_pow_eq_top _ (by simpa using hd) hN he
      (by simpa only [Fintype.card_fin] using hk)
  exact wordSpan_eq_top_of_isNormal_of_shitov_bound A hA
    (by interval_cases D <;> norm_num)

/-- The nonnegative quantum Wielandt threshold is bounded by `D² − 1`. -/
theorem IsNormal.wielandtIndex_le_sq_sub_one (hA : IsNormal A) :
    wielandtIndex A ≤ D ^ 2 - 1 :=
  wielandtIndex_minimal A fun _ hk ↦ hA.isNBlkInjective_of_sq_sub_one_le hk

end Kraus

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- A positive blocking length for a normal tensor or inequivalent normal
blocks of total dimension at most `D`. -/
def blockInjectivityBound (D : ℕ) : ℕ := max 1 (D ^ 2 - 1)

theorem blockInjectivityBound_pos (D : ℕ) : 0 < blockInjectivityBound D :=
  lt_max_of_lt_left Nat.one_pos

theorem blockInjectivityBound_mono : Monotone blockInjectivityBound := by
  intro a b hab
  exact max_le_max_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_left hab 2) _)

/-- The bound for a single normal block, allowing an upper bound on its dimension. -/
theorem isNBlkInjective_of_blockInjectivityBound_le {K L : ℕ}
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A)
    (hDK : D ≤ K) (hL : blockInjectivityBound K ≤ L) : Kraus.IsNBlkInjective A L :=
  hA.isNBlkInjective_of_sq_sub_one_le
    ((le_max_right 1 _).trans ((blockInjectivityBound_mono hDK).trans hL))

/-- Every normal family attains full word span by the positive uniform length. -/
theorem isNBlkInjective_blockInjectivityBound (A : MPTensor α (Fin D))
    (hA : Kraus.IsNormal A) : Kraus.IsNBlkInjective A (blockInjectivityBound D) :=
  isNBlkInjective_of_blockInjectivityBound_le A hA le_rfl le_rfl

/-- Blocking at every length `k ≥ D² − 1` gives a one-site injective tensor. -/
theorem isInjective_block_of_sq_sub_one_le (A : MPTensor α (Fin D))
    (hA : Kraus.IsNormal A) {k : ℕ} (hk : D ^ 2 - 1 ≤ k) :
    Kraus.IsInjective (Kraus.block A k) :=
  (Kraus.isNBlkInjective_iff_isInjective_block A k).mp (hA.isNBlkInjective_of_sq_sub_one_le hk)

/-- Both positive indices are at most `max 1 (D² − 1)`. No normalization
or finiteness of the physical alphabet is assumed. -/
theorem indices_le_blockInjectivityBound (A : MPTensor α (Fin D))
    (hA : Kraus.IsNormal A) : qIndex A ≤ iIndex A ∧ iIndex A ≤ blockInjectivityBound D :=
  ⟨qIndex_le_iIndex A hA, Nat.sInf_le
    ⟨blockInjectivityBound_pos _, isNBlkInjective_blockInjectivityBound A hA⟩⟩

/-- The upper bound on the primitivity index for a primitive quantum channel. -/
theorem qIndex_le_blockInjectivityBound_of_isPrimitive [Fintype α] [NeZero D]
    (A : MPTensor α (Fin D)) (hNorm : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hPrim : IsPrimitive (Kraus.mapLM A)) :
    qIndex A ≤ blockInjectivityBound D := by
  obtain ⟨hq, hi⟩ := indices_le_blockInjectivityBound A
    (Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive A hNorm hIrr hPrim)
  exact hq.trans hi

/-- A single positive blocking test decides normality in every dimension. -/
theorem isNormal_iff_isInjective_block (A : MPTensor α (Fin D)) :
    Kraus.IsNormal A ↔ Kraus.IsInjective (Kraus.block A (blockInjectivityBound D)) := by
  rw [← Kraus.isNBlkInjective_iff_isInjective_block]
  exact ⟨isNBlkInjective_blockInjectivityBound A, fun h ↦ ⟨_, blockInjectivityBound_pos _, h⟩⟩

end MPSTensor
