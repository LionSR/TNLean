/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.RenewalArithmetic
public import TNLean.MPS.Transfer.Primitivity.IndexGauge
public import TNLean.MPS.Transfer.Primitivity.Growth.Channel
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
import QICLean.Kraus.Wielandt.SpanGrowth.InvertibleWordSpan
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Realization of the return-time indices by trace-preserving channels

Every subset of `{1,…,D}` containing `D` with gcd one gives a binary
trace-preserving example. Both indices equal `2D-1` plus its conductor.
In particular, `2D-1` is sharp among all normal families admitting a
rank-one combination with nonzero trace.

Project results for arXiv:1903.09439, `FinalversionOP.tex`, questions
2 and 3, lines 925–929 and 944–948.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

open MPTensor

omit [NeZero D] in
/-- The reset vector with a specified set of return times. -/
def profile (D : ℕ) (s : Set ℕ) : Fin D → ℂ := by
  classical
  exact fun i ↦ if D - i.val ∈ s then 1 else 0

/-- A return at `D` makes the frame invertible. -/
theorem profile_zero {s : Set ℕ} (hd : D ∈ s) : profile D s 0 ≠ 0 := by
  simp [profile, hd]

omit [NeZero D] in
/-- Realize any subset of the physically available delays. -/
theorem returns_profile {s : Set ℕ} (hs : ∀ r ∈ s, 0 < r ∧ r ≤ D) :
    returns (profile D s) = s := by
  ext r
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [profile] using hi
  · intro hr
    obtain ⟨h0, hd⟩ := hs r hr
    refine ⟨⟨D - r, by omega⟩, ?_, by dsimp; omega⟩
    simp [profile, show D - (D - r) = r by omega, hr]

private theorem gauge_witness {A : MPSTensor 2 D} (h : GaugePhaseEquiv (tensor u) A)
    (hl : u (last D) ≠ 0) :
    ∃ X ∈ Kraus.wordSpan A 1, X.trace ≠ 0 ∧ X.rank ≤ 1 := by
  obtain ⟨U, ζ, hz, hu⟩ := h
  refine ⟨(U : Matrix _ _ ℂ) * reset u * ((U⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ), ?_, ?_, ?_⟩
  · have hi := Kraus.apply_mem_wordSpan_one A 1
    rw [hu, tensor_one] at hi
    exact (Submodule.smul_mem_iff _ hz).mp hi
  · rw [Matrix.trace_mul_cycle]
    simpa [reset, Matrix.trace_vecMulVec] using hl
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      (Matrix.rank_vecMulVec_le _ _))

omit [NeZero D] in
/-- A trace-preserving channel with the prescribed index. If `1` is
a return length, its Kraus span still has a rank-one witness. -/
theorem exists_channel (hD : 2 ≤ D) {s : Set ℕ} (hd : D ∈ s)
    (hs : ∀ r ∈ s, 0 < r ∧ r ≤ D) (hg : Nat.setGcd s = 1) :
    ∃ A : MPSTensor 2 D, Kraus.IsTP A ∧ Kraus.IsNormal A ∧
      positivityImprovingIndex (Kraus.mapLM A) = 2 * D - 1 + conductor s ∧
      iIndex A = 2 * D - 1 + conductor s ∧
      (1 ∈ s → ∃ X ∈ Kraus.wordSpan A 1, X.trace ≠ 0 ∧ X.rank ≤ 1) := by
  let : NeZero D := ⟨by omega⟩
  let : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  have hn := normal_iff.mpr ⟨profile_zero hd, (returns_profile hs).symm ▸ hg⟩
  obtain ⟨A, ζ, hz, hu, _, htp, _⟩ :=
    exists_leftCanonical_normalTensor_scale_of_isNormal hn
  have h := hu.gaugePhaseEquiv_of_smul hz
  have hi := indices_eq hn
  rw [returns_profile hs] at hi
  exact ⟨A, htp, isNormal_of_gaugeEquiv ((isNormal_smul_iff hz _).mpr hn) hu,
    (positivityImprovingIndex_eq_qIndex A).trans (h.qIndex_eq.symm.trans hi.1),
    h.iIndex_eq.symm.trans hi.2, fun h1 ↦ gauge_witness h
      (by simp [profile, show D - (D - 1) = 1 by omega, h1])⟩

omit [NeZero D] in
/-- Sharpness of the rank-one bound simultaneously for both indices. -/
theorem exists_channel_two_mul_sub_one (hD : 2 ≤ D) :
    ∃ A : MPSTensor 2 D, Kraus.IsTP A ∧ Kraus.IsNormal A ∧
      (∃ X ∈ Kraus.wordSpan A 1, X.trace ≠ 0 ∧ X.rank ≤ 1) ∧
      positivityImprovingIndex (Kraus.mapLM A) = 2 * D - 1 ∧ iIndex A = 2 * D - 1 := by
  have h1 : 1 ∈ ({D, 1} : Set ℕ) := by simp
  obtain ⟨A, ht, hn, hq, hi, hx⟩ := exists_channel hD (s := {D, 1}) (by simp)
    (by simp; omega) (Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem h1))
  rw [conductor_eq_zero h1, add_zero] at hq hi
  exact ⟨A, ht, hn, hx h1, hq, hi⟩

end MPSTensor.Renewal
