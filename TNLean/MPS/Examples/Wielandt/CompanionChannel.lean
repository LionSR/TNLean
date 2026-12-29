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
import TNLean.MPS.Transfer.Primitivity.QubitBound
import TNLean.MPS.Transfer.Primitivity.Growth.Companion
import TNLean.MPS.Transfer.Primitivity.Equivalence
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Trace-preserving examples and the exact maxima through dimension five

Project results for the questions of Cirac, Garre-Rubio and Pérez-García,
arXiv:1903.09439, `FinalversionOP.tex`, lines 925–929 and 944–948. The same
binary, trace-preserving family attains `q = i = D(D-1)+1`. In dimensions
two through five these are the largest possible positive indices.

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

private theorem greatest_i_of_upper {D : ℕ} (hD : 2 ≤ D)
    (hu : ∀ d, ∀ A : MPSTensor d D, Kraus.IsNormal A → iIndex A ≤ D * (D - 1) + 1) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsNormal A ∧ iIndex A = n}
      (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  refine ⟨⟨2, CompanionWielandt.tensor D, CompanionWielandt.isNormal hD,
    (CompanionWielandt.indices_eq hD).2⟩, ?_⟩
  rintro _ ⟨d, A, hn, rfl⟩
  exact hu d A hn

private theorem greatest_q_of_upper {D : ℕ} (hD : 2 ≤ D)
    (hu : ∀ d, ∀ A : MPSTensor d D, Kraus.IsNormal A → qIndex A ≤ D * (D - 1) + 1) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsTP A ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (Kraus.mapLM A ^ m)) ∧
      positivityImprovingIndex (Kraus.mapLM A) = n} (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  let : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  constructor
  · obtain ⟨A, htp, ha, he, _⟩ := CompanionWielandt.exists_isTP_indices_eq hD
    obtain ⟨m, hm, hv⟩ := exists_vectorSpreadSpan_eq_top_of_isNormal A ha
    exact ⟨2, A, htp, ⟨m, hm,
      (Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan A m).mpr hv⟩, he⟩
  · rintro _ ⟨d, A, htp, ⟨m, hm, hv⟩, rfl⟩
    have hab := (primitivity_tfae A htp).out 1 2
    have ha : Kraus.IsNormal A := hab.mp
      ⟨m, hm, (Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan A m).mp hv⟩
    rw [positivityImprovingIndex_eq_qIndex]
    exact hu d A ha

/-- The worst positive injectivity index of a normal bond-two MPS is three.
The upper bound holds for arbitrary alphabets. -/
theorem isGreatest_iIndex_two :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d 2, Kraus.IsNormal A ∧ iIndex A = n} 3 :=
  greatest_i_of_upper (D := 2) le_rfl fun _ ↦ iIndex_le_three_of_isNormal_two

/-- The worst primitivity index among all primitive qubit channels is three.
Primitivity is stated directly as positivity improvement of a positive power. -/
theorem isGreatest_positivityImprovingIndex_two :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d 2, Kraus.IsTP A ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (Kraus.mapLM A ^ m)) ∧
      positivityImprovingIndex (Kraus.mapLM A) = n} 3 :=
  greatest_q_of_upper (D := 2) le_rfl fun _ A ha ↦
    (qIndex_le_iIndex A ha).trans (iIndex_le_three_of_isNormal_two A ha)

/-- The largest injectivity index in any dimension from two to five. -/
theorem isGreatest_iIndex_of_le_five {D : ℕ} (hd : 2 ≤ D) (hu : D ≤ 5) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsNormal A ∧ iIndex A = n}
      (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  exact greatest_i_of_upper hd fun _ _ ha ↦ (indices_le_companion_of_le_five ha hu).2

/-- The largest primitivity index of a primitive channel in any dimension
from two to five. -/
theorem isGreatest_positivityImprovingIndex_of_le_five {D : ℕ} (hd : 2 ≤ D) (hu : D ≤ 5) :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d D, Kraus.IsTP A ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (Kraus.mapLM A ^ m)) ∧
      positivityImprovingIndex (Kraus.mapLM A) = n} (D * (D - 1) + 1) := by
  let : NeZero D := ⟨by omega⟩
  exact greatest_q_of_upper hd fun _ _ ha ↦
    (indices_le_companion_of_le_five ha hu).1.trans (indices_le_companion_of_le_five ha hu).2

/-- The largest positive injectivity index of a normal bond-three MPS is seven. -/
theorem isGreatest_iIndex_three :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d 3, Kraus.IsNormal A ∧ iIndex A = n} 7 :=
  isGreatest_iIndex_of_le_five (D := 3) (by decide) (by decide)

/-- The largest primitivity index of a primitive qutrit channel is seven. -/
theorem isGreatest_positivityImprovingIndex_three :
    IsGreatest {n | ∃ d, ∃ A : MPSTensor d 3, Kraus.IsTP A ∧
      (∃ m : ℕ, 0 < m ∧ IsPositivityImproving (Kraus.mapLM A ^ m)) ∧
      positivityImprovingIndex (Kraus.mapLM A) = n} 7 :=
  isGreatest_positivityImprovingIndex_of_le_five (D := 3) (by decide) (by decide)

end MPSTensor
