/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Definitions
public import QICLean.Kraus.Blocking
public import QICLean.Kraus.Wielandt.QuantumWielandt
import TNLean.MPS.Transfer.Primitivity.Growth.Companion
import Mathlib.Analysis.Complex.Polynomial.Basic
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Kraus.Wielandt.Inequality.Shitov
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Optimal uniform blocking length

A normal tensor attains full word span at every length at least
`D(D−1)+1`. This is the best positive threshold in each dimension.
The nonnegative version allows length zero when `D ≤ 1`.

Project result for Questions 2 and 3 of arXiv:1903.09439, `FinalversionOP.tex`,
lines 925–929 and 944–948, sharpening Shitov's `D² + 2D − 3` bound.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace MPSTensor

/-- Optimal positive blocking length for a normal tensor or inequivalent
normal blocks of total dimension at most `D`. -/
def blockInjectivityBound (D : ℕ) : ℕ := D * (D - 1) + 1

/-- The corresponding threshold for exact word spaces when length zero
is allowed. The empty word already spans in dimensions zero and one. -/
def wordSpanBound (D : ℕ) : ℕ := if D ≤ 1 then 0 else blockInjectivityBound D

theorem blockInjectivityBound_pos (D : ℕ) : 0 < blockInjectivityBound D :=
  Nat.succ_pos _

theorem blockInjectivityBound_mono : Monotone blockInjectivityBound :=
  fun _ _ h ↦ Nat.succ_le_succ (Nat.mul_le_mul h (Nat.sub_le_sub_right h _))

/-- The positive threshold in a form convenient for adding block dimensions. -/
theorem blockInjectivityBound_add (D : ℕ) : blockInjectivityBound D + D = D ^ 2 + 1 := by
  cases D with
  | zero => rfl
  | succ D => simp only [blockInjectivityBound, Nat.add_sub_cancel]; ring

theorem wordSpanBound_le (D : ℕ) : wordSpanBound D ≤ blockInjectivityBound D := by
  unfold wordSpanBound
  split <;> omega

end MPSTensor

namespace Kraus

open MPSTensor

variable {α : Type*} {D k : ℕ} {A : α → Matrix (Fin D) (Fin D) ℂ}

/-- The optimal threshold for exact word spaces, including the empty word. -/
theorem IsNormal.isNBlkInjective_of_wordSpanBound_le (hA : IsNormal A)
    (hk : wordSpanBound D ≤ k) : IsNBlkInjective A k := by
  by_cases hd : D ≤ 1
  · exact wordSpan_eq_top_of_isNormal_of_shitov_bound A hA
      (by interval_cases D <;> norm_num)
  obtain ⟨N, hN, he⟩ := hA
  unfold IsNBlkInjective at he ⊢
  rw [wordSpan_eq_span_range_pow] at he ⊢
  rw [wordSpanBound, ite_eq_right hd, blockInjectivityBound] at hk
  exact WordGrowth.matrix_full_companion (by simp; omega) hN he (by simpa using hk)

/-- Sharp nonnegative quantum Wielandt threshold. -/
theorem IsNormal.wielandtIndex_le_wordSpanBound (hA : IsNormal A) :
    wielandtIndex A ≤ wordSpanBound D :=
  wielandtIndex_minimal A fun _ hk ↦ hA.isNBlkInjective_of_wordSpanBound_le hk

end Kraus

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The bound for a single normal block, allowing an upper bound on its dimension. -/
theorem isNBlkInjective_of_blockInjectivityBound_le {K L : ℕ}
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A)
    (hDK : D ≤ K) (hL : blockInjectivityBound K ≤ L) : Kraus.IsNBlkInjective A L :=
  hA.isNBlkInjective_of_wordSpanBound_le
    ((wordSpanBound_le D).trans ((blockInjectivityBound_mono hDK).trans hL))

/-- Every normal family attains full word span by the positive uniform length. -/
theorem isNBlkInjective_blockInjectivityBound (A : MPTensor α (Fin D))
    (hA : Kraus.IsNormal A) : Kraus.IsNBlkInjective A (blockInjectivityBound D) :=
  isNBlkInjective_of_blockInjectivityBound_le A hA le_rfl le_rfl

/-- Blocking at every length `k ≥ wordSpanBound D` gives a one-site injective tensor. -/
theorem isInjective_block_of_wordSpanBound_le (A : MPTensor α (Fin D))
    (hA : Kraus.IsNormal A) {k : ℕ} (hk : wordSpanBound D ≤ k) :
    Kraus.IsInjective (Kraus.block A k) :=
  (Kraus.isNBlkInjective_iff_isInjective_block A k).mp (hA.isNBlkInjective_of_wordSpanBound_le hk)

/-- Both positive indices are at most `D(D−1)+1`. No normalization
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
