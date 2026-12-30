/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.CompanionIndex
public import TNLean.MPS.Transfer.Primitivity.IndexGauge
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.Primitivity.ShitovBounds
public import TNLean.MPS.Transfer.Primitivity.Growth.SpreadingBound
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Exact maxima of the primitivity and injectivity indices

Project results for the questions of Cirac, Garre-Rubio and Pérez-García,
arXiv:1903.09439, `FinalversionOP.tex`, lines 925–929 and 944–948. The same
binary, trace-preserving family attains `q = i = D(D-1)+1`. Both indices
are maximal in every dimension at least two.

The bound `2(D-1)²` quoted at line 929 has an additional Schwarz hypothesis
in the cited arXiv:1807.06872, `wielandt-revised-sept20.tex`, lines 469–472.
See `docs/paper-gaps/cgp19_primitivity_schwarz.tex`.
-/

@[expose] public section

open Matrix MPTensor

namespace MPSTensor

namespace CompanionWielandt

/-- Two Kraus operators suffice to attain both indices simultaneously for a
trace-preserving primitive channel in every dimension at least two. -/
theorem exists_isTP_indices_eq {D : ℕ} (hD : 2 ≤ D) :
    ∃ A : MPSTensor 2 D, Kraus.IsTP A ∧ Kraus.IsNormal A ∧
      positivityImprovingIndex (Kraus.mapLM A) = D * (D - 1) + 1 ∧
      iIndex A = D * (D - 1) + 1 := by
  let : NeZero D := ⟨by omega⟩
  let : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  obtain ⟨A, ζ, hz, hg, _, htp, _⟩ :=
    exists_leftCanonical_normalTensor_scale_of_isNormal (isNormal hD)
  have hs := hg.gaugePhaseEquiv_of_smul hz
  have hi := indices_eq hD
  have hn : Kraus.IsNormal A :=
    ⟨_, Nat.succ_pos _, isNBlkInjective_of_gaugeEquiv
      ((isNBlkInjective_smul_iff hz _ _).mpr (wordSpan_full_length hD)) hg⟩
  exact ⟨A, htp, hn, (positivityImprovingIndex_eq_qIndex A).trans
    (hs.qIndex_eq.symm.trans hi.1), hs.iIndex_eq.symm.trans hi.2⟩

end CompanionWielandt

/-- The sharp positive injectivity index among all normal MPS of bond
dimension `D ≥ 2`. A two-letter family attains the maximum. -/
theorem isGreatest_iIndex {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsNormal A ∧ iIndex A = n}
      (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  refine ⟨⟨2, CompanionWielandt.tensor D, CompanionWielandt.isNormal hD,
    (CompanionWielandt.indices_eq hD).2⟩, ?_⟩
  rintro _ ⟨d, A, hn, rfl⟩
  exact iIndex_le_companion hn

/-- The vector-spreading maximum, with no normalization required. -/
theorem isGreatest_qIndex {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsNormal A ∧ qIndex A = n}
      (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  refine ⟨⟨2, CompanionWielandt.tensor D, CompanionWielandt.isNormal hD,
    (CompanionWielandt.indices_eq hD).1⟩, ?_⟩
  rintro _ ⟨_, _, hn, rfl⟩
  exact qIndex_le_companion hn

/-- Sharp quantum Wielandt inequality, stated for channels without
reference to a Kraus family. Primitivity means that some positive
power sends every nonzero positive input to a positive definite output. -/
theorem isGreatest_positivityImprovingIndex {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | ∃ E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsChannel E ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (E ^ m)) ∧
      positivityImprovingIndex E = n} (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  constructor
  · obtain ⟨A, htp, ha, he, _⟩ := CompanionWielandt.exists_isTP_indices_eq hD
    exact ⟨_, Kraus.isChannel_mapLM A htp,
      ⟨_, Nat.succ_pos _, (isNormal_iff_companion_improving htp).mp ha⟩, he⟩
  rintro _ ⟨E, hE, hp, rfl⟩
  exact Nat.sInf_le (s := {q : ℕ | IsPositivityImproving (E ^ q)})
    ((channel_improving_iff_companion hE).mp hp)

/-- The same maximum for channels given by finite Kraus families. -/
theorem isGreatest_positivityImprovingIndex_kraus {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsTP A ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (Kraus.mapLM A ^ m)) ∧
      positivityImprovingIndex (Kraus.mapLM A) = n} (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  constructor
  · obtain ⟨A, htp, ha, he, _⟩ := CompanionWielandt.exists_isTP_indices_eq hD
    exact ⟨2, A, htp, ⟨_, Nat.succ_pos _, (isNormal_iff_companion_improving htp).mp ha⟩, he⟩
  rintro _ ⟨_, A, htp, hp, rfl⟩
  exact (isGreatest_positivityImprovingIndex hD).2 ⟨_, Kraus.isChannel_mapLM A htp, hp, rfl⟩

/-- The exact maximum also holds with the nonnegative index convention
of Wolf, Theorem 6.9. -/
theorem isGreatest_wielandtIndex {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsNormal A ∧ Kraus.wielandtIndex A = n}
      (D * (D - 1) + 1) := by
  have h := isGreatest_iIndex hD
  obtain ⟨d, A, hn, he⟩ := h.1
  refine ⟨⟨d, A, hn, (iIndex_eq_wielandtIndex_of_two_le A hD hn).symm.trans he⟩, ?_⟩
  rintro _ ⟨d, B, hb, rfl⟩
  exact h.2 ⟨d, B, hb, iIndex_eq_wielandtIndex_of_two_le B hD hb⟩

end MPSTensor
