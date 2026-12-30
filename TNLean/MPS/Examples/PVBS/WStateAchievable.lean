/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePairTest
public import TNLean.MPS.Examples.PVBS.DickeAdmissible

/-!
# Attainable nearest-neighbour W gaps

The set of strictly positive gaps attainable with an extensive bound
on the sum of centred norms is exactly the set passing the two-particle
test. Every such gap is attained as the exact gap by a repeated positive
contraction. The open-chain gap provides a convenient explicit choice.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.WState

open Dicke

variable {N : ℕ} [NeZero N] {δ γ : ℝ}

local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N (bond δ))
local notation "E" => referenceEnergy N δ

/-- A strictly positive gap for the specified W line at extensive
centred norm budget `N/2`, with arbitrary many terms of range at most two. -/
def Achievable (N : ℕ) [NeZero N] (δ : ℝ) : Prop :=
  AdmitsGap N 1 2 δ

theorem Achievable.mono (h : Achievable N δ) (hγ : 0 < γ) (hle : γ ≤ δ) : Achievable N γ :=
  AdmitsGap.mono h hγ hle

/-- The single repeated bond realizes the requested lower bound as
an exact gap. Its vacuum state gives a competing eigenvalue. -/
theorem Feasible.exact_gap (h : Feasible N δ) (hN : 2 ≤ N) (hδ : 0 < δ) :
    Matrix.IsHermitian H ∧ ManyBody.groundSpace H E = Submodule.span ℂ {state (Fin N) 1} ∧
      ∀ γ : ℝ, IsGapped H E γ ↔ γ ≤ δ := by
  have hk : 1 ≤ Fintype.card (Fin N) := by simp; omega
  obtain ⟨hh, hg, hs⟩ := (gapBounds_stateProjection_iff hk hδ).mp h
  refine ⟨hh, hs, fun γ ↦ ⟨fun hγ ↦ ?_, hg.mono⟩⟩
  rcases le_or_gt γ 0 with h | h
  · exact h.trans hδ.le
  exact gap_le_charge hN ((gapBounds_stateProjection_iff hk h).mpr ⟨hh, hγ, hs⟩)

theorem PairTest.le_two (h : PairTest N δ) (hN : 2 ≤ N) (hδ : 0 ≤ δ) : δ ≤ 2 :=
  (h.le_two_mul hN hδ).trans (by linarith [pvbsOpenGap_one_le_one hN])

theorem Feasible.term_bounds (h : Feasible N δ) (hN : 2 ≤ N) (hδ : 0 ≤ δ) (i : Fin N) :
    0 ≤ (Interaction.translationInvariant N (bond δ)).term i ∧
      (Interaction.translationInvariant N (bond δ)).term i ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := bond_bounds hδ ((h.pairTest hN).le_two hN hδ)
  exact ⟨Interaction.translationInvariant_term_nonneg h₀ i,
    Interaction.translationInvariant_term_le_one h₁ i⟩

theorem Feasible.achievable (h : Feasible N δ) (hN : 2 ≤ N) (hδ : 0 < δ) :
    Achievable N δ := by
  obtain ⟨_, hs, hg⟩ := h.exact_gap hN hδ
  exact admitsGap_of_translationInvariant hN hδ (A := bond δ) («E» := E)
    ⟨fun i ↦ (h.term_bounds hN hδ.le i).1, fun i ↦ (h.term_bounds hN hδ.le i).2,
      (hg δ).mpr le_rfl, hs⟩

/-- **Dimension reduction with attainment.** A matrix inequality on
the two-particle sector characterizes the attainable positive gaps for
arbitrary nearest-neighbour interactions under the budget. -/
theorem achievable_iff (hN : 2 ≤ N) : Achievable N δ ↔ 0 < δ ∧ PairTest N δ := by
  constructor
  · rintro ⟨hδ, _, _, _, Φ, c, _, hs, hc, hH, hg, hw⟩
    exact ⟨hδ, (feasible_of_unique Φ hN hs hH hδ hg hw c hc).2.pairTest hN⟩
  rintro ⟨hδ, h⟩
  exact ((feasible_iff_pairTest hN hδ).mpr h).achievable hN hδ

/-- A direct positive-contraction construction at the open-chain
gap. The added pair repulsion is positive. -/
theorem feasible_openGap (hN : 2 ≤ N) : Feasible N (pvbsOpenGap 1 N) := by
  have hp := pvbsOpenGap_pos 1 hN
  apply (feasible_iff_pairTest hN hp).mpr
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor 1) 2 N).isHermitian
  have he := isLeast_numberSector_parentRingInteraction_pvbs 1 hN hN
  rw [pvbsRingSectorEnergy_two hN] at he
  refine ((smul_one_le_iff_of_isLeast (hh.submatrix _) he).mpr le_rfl).trans ?_
  exact numberSector_mono 2 (le_add_of_nonneg_right
    (smul_nonneg (by positivity) (repulsion_nonneg N)))

theorem achievable_openGap (hN : 2 ≤ N) : Achievable N (pvbsOpenGap 1 N) :=
  (feasible_openGap hN).achievable hN (pvbsOpenGap_pos 1 hN)

theorem Achievable.upper (h : Achievable N δ) (hN : 2 ≤ N) :
    δ ≤ pvbsOpenGap 1 N / (1 - pvbsOpenGap 1 N / 2) :=
  (le_div_iff₀ (by linarith [pvbsOpenGap_one_le_one hN] :
    0 < 1 - pvbsOpenGap 1 N / 2)).mpr (((achievable_iff hN).mp h).2.mul_bound hN h.1.le)

end MPSTensor.WState
