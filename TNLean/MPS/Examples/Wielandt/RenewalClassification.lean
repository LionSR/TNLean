/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.RenewalGauge
public import TNLean.MPS.Examples.Wielandt.RenewalArithmetic

/-!
# A trace test for binary tensors with a nilpotent and a rank-one letter

Only the zero pattern of `D` traces is needed. The last trace must be
nonzero and the nonzero positions must be coprime. For normal tensors
the two indices coincide, with a sharp characterization of the maximum.

Project results for arXiv:1903.09439, `FinalversionOP.tex`, lines 925–929
and 944–948, and the extremal question of quant-ph/0608197, lines 2094–2111.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

open MPTensor

variable {A : MPSTensor 2 D}

omit [NeZero D] in
/-- Nonzero positions among the first `D` traces, numbered from one. -/
def traceSupport (A : MPSTensor 2 D) : Set ℕ :=
  {r | 0 < r ∧ r ≤ D ∧ ((A 0) ^ (r - 1) * A 1).trace ≠ 0}

omit [NeZero D] in
/-- The returns in the transformed basis are read off from traces
in the original basis. -/
theorem returns_traceProfile (A : MPSTensor 2 D) :
    returns (traceProfile A) = traceSupport A := by
  ext r
  constructor
  · rintro ⟨i, h, rfl⟩
    exact ⟨by omega, by omega, by rw [show D - i.val - 1 = D - 1 - i.val by omega]; exact h⟩
  · rintro ⟨hr, hd, ht⟩
    refine ⟨⟨D - r, by omega⟩, ?_, by dsimp; omega⟩
    simpa [traceProfile, show D - 1 - (D - r) = r - 1 by omega] using ht

/-- Decide normality by `D` traces. This test needs neither a prior
irreducibility proof nor a normalization. -/
theorem normal_iff_trace (hn : IsNilpotent (A 0)) (hr : (A 1).rank = 1) :
    Kraus.IsNormal A ↔ ((A 0) ^ (D - 1) * A 1).trace ≠ 0 ∧
      Nat.setGcd (traceSupport A) = 1 := by
  have h : Kraus.IsNormal A ↔ Kraus.IsNormal (tensor (traceProfile A)) :=
    ⟨fun ha ↦ isNormal_of_gaugeEquiv ha (gaugeEquiv_traceProfile hn hr (.inl ha)),
      fun hb ↦ isNormal_of_gaugeEquiv hb (gaugeEquiv_traceProfile hn hr (.inr hb)).symm⟩
  rw [h, normal_iff, returns_traceProfile]
  simp [traceProfile]

/-- The indices only depend on the pattern of zero and nonzero traces. -/
theorem indices_eq_trace (hn : IsNilpotent (A 0)) (hr : (A 1).rank = 1)
    (ha : Kraus.IsNormal A) :
    qIndex A = 2 * D - 1 + conductor (traceSupport A) ∧
    iIndex A = 2 * D - 1 + conductor (traceSupport A) := by
  have hg := gaugeEquiv_traceProfile hn hr (.inl ha)
  rw [hg.toGaugePhaseEquiv.qIndex_eq, hg.toGaugePhaseEquiv.iIndex_eq, ← returns_traceProfile]
  exact indices_eq (isNormal_of_gaugeEquiv ha hg)

/-- The common bound is sharp precisely when the only nonvanishing traces
occur at lengths `D-1` and `D`. -/
theorem maximal_iff_trace (hD : 2 ≤ D) (hn : IsNilpotent (A 0)) (hr : (A 1).rank = 1)
    (ha : Kraus.IsNormal A) :
    iIndex A = D * (D - 1) + 1 ↔ traceSupport A = {D, D - 1} := by
  have hg := gaugeEquiv_traceProfile hn hr (.inl ha)
  rw [hg.toGaugePhaseEquiv.iIndex_eq, ← returns_traceProfile]
  exact maximal_iff hD (isNormal_of_gaugeEquiv ha hg)

/-- A sharp universal upper bound for normal binary tensors of this form. -/
theorem indices_le (hn : IsNilpotent (A 0)) (hr : (A 1).rank = 1)
    (ha : Kraus.IsNormal A) :
    qIndex A = iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 := by
  have hg := gaugeEquiv_traceProfile hn hr (.inl ha)
  have hb := isNormal_of_gaugeEquiv ha hg
  obtain ⟨hu, hc⟩ := normal_iff.mp hb
  rw [hg.toGaugePhaseEquiv.qIndex_eq, hg.toGaugePhaseEquiv.iIndex_eq]
  have hd : D ∈ returns (traceProfile A) := ⟨0, hu, by simp⟩
  by_cases hD : 2 ≤ D
  · obtain ⟨r, h, hlt⟩ : ∃ r ∈ returns (traceProfile A), r < D := by
      by_contra! hh
      have : D ∣ Nat.setGcd (returns (traceProfile A)) :=
        Nat.dvd_setGcd_iff.mpr fun x hx ↦ by rw [le_antisymm (return_bounds hx).2 (hh _ hx)]
      rw [hc, Nat.dvd_one] at this
      omega
    obtain ⟨he, hle⟩ := indices_le_of_return hb h
    refine ⟨he, hle.trans ?_⟩
    have := Nat.mul_le_mul_left (D - 1) (show r ≤ D - 1 by omega)
    nlinarith [show D - 1 + 1 = D by omega]
  obtain ⟨he, hle⟩ := indices_le_of_return hb hd
  exact ⟨he, hle.trans (by have := NeZero.pos D; interval_cases D; decide)⟩

end MPSTensor.Renewal
