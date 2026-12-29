/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePairs
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.SymmetricRepresentative

/-!
# A one-parameter reduction for optimizing the nearest-neighbour W gap

Fix a lower bound on the gap. We replace every admissible interaction
by a single positive contraction on each oriented bond. Its two
one-particle eigenvalues are zero and one, the double occupancy costs
one, and the vacuum costs half the requested gap. For the converse,
this is itself an admissible interaction. These are project results for
rings of all lengths at least two.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody Fin.CommRing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.WState

open Dicke

variable {N : ℕ} [NeZero N] {α δ E : ℝ}

local notation "H₀" => LocalInteraction.hamiltonian (parentRingInteraction (pvbsTensor 1) 2 N)
local notation "D" => stateProjection (Fin N)
local notation "T" => Interaction.translationInvariant N

/-- Energy of the W line for the chosen bond, relative to a local
one-particle symmetric level of zero. -/
def referenceEnergy (N : ℕ) (α : ℝ) : ℝ := α / 2 * ((N : ℝ) - 2)

/-- The candidate repeated bond realizes a W gap at least `δ`. The
vacuum then realizes equality in the gap bound. -/
def Feasible (N : ℕ) [NeZero N] (δ : ℝ) : Prop :=
  GapBounds (Interaction.translationInvariant N (bond δ)).hamiltonian
    (stateProjection (Fin N) 1) (referenceEnergy N δ) δ

theorem bond_mul_one (hN : 2 ≤ N) (α : ℝ) :
    (T (bond α)).hamiltonian * D 1 = referenceEnergy N α • D 1 := by
  rw [hamiltonian_bond hN, add_mul, parent_mul_one hN, zero_add, Matrix.smul_mul,
    emptyBonds_mul_stateProjection hN le_rfl, smul_smul, Nat.cast_one, mul_one]
  rfl

theorem bond_mul_zero (hN : 2 ≤ N) (α : ℝ) :
    (T (bond α)).hamiltonian * D 0 = (referenceEnergy N α + α) • D 0 := by
  rw [hamiltonian_bond hN, add_mul, parent_mul_zero hN, zero_add, Matrix.smul_mul,
    emptyBonds_mul_stateProjection hN (by decide : 0 ≤ 1), smul_smul, referenceEnergy]
  congr 1
  push_cast
  ring

/-- The vacuum competitor bounds the gap by twice the local vacuum
charge. This applies before adjusting that charge. -/
theorem gap_le_charge (hN : 2 ≤ N)
    (hg : GapBounds (T (bond α)).hamiltonian (D 1) (referenceEnergy N α) δ) : δ ≤ α := by
  refine le_of_add_le_add_left (a := referenceEnergy N α)
    (le_of_mul_stateProjection (by simp : 0 ≤ Fintype.card (Fin N)) hg.lower ?_
      (bond_mul_zero hN α))
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, sub_mul,
    stateProjection_mul_ne (by decide : 1 ≠ 0),
    Matrix.one_mul, sub_zero, add_smul]

/-- Lowering an excessive vacuum charge to half the requested gap
preserves the gap. Removing the exact vacuum part of the positive
slack is essential in this step. -/
theorem feasible_of_gapBounds (hN : 2 ≤ N)
    (hg : GapBounds (T (bond α)).hamiltonian (D 1) (referenceEnergy N α) δ) :
    Feasible N δ := by
  have ha := gap_le_charge hN hg
  let L := referenceEnergy N α • (1 : Matrix (Fin N → Fin 2) _ ℂ) + δ • (1 - D 1)
  let B := (T (bond α)).hamiltonian - L
  have hb : 0 ≤ B := sub_nonneg.mpr hg.lower
  have hp := isStarProjection_stateProjection (V := Fin N) (k := 0) (by simp)
  have he : B * D 0 = (α - δ) • D 0 := by
    rw [show B = _ from rfl, sub_mul, bond_mul_zero hN, show L = _ from rfl, add_mul,
      Matrix.smul_mul, Matrix.smul_mul, sub_mul, stateProjection_mul_ne (by decide : 1 ≠ 0),
      Matrix.one_mul, sub_zero]
    module
  have h := Matrix.mul_projection_le hb hp (by
    rw [he]
    exact (nonneg_iff_posSemidef.mp (smul_nonneg (sub_nonneg.mpr ha) hp.nonneg)).isHermitian)
  rw [he] at h
  have hm := smul_le_smul_of_nonneg_left (emptyBonds_le hN)
    (show 0 ≤ (α - δ) / 2 by linarith)
  refine ⟨bond_mul_one hN δ, ?_⟩
  have hh := add_le_add h hm
  unfold B L at hh
  rw [hamiltonian_bond hN, referenceEnergy] at hh
  rw [hamiltonian_bond hN, referenceEnergy]
  exact sub_nonneg.mp (by
    convert sub_nonneg.mpr hh using 1
    module)

private theorem hamiltonian_one (hN : 2 ≤ N) :
    (T (1 : Matrix (Fin 2 → Fin 2) _ ℂ)).hamiltonian = (N : ℝ) • 1 := by
  simp only [LocalInteraction.hamiltonian, Interaction.translationInvariant_term_one hN,
    sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private theorem hamiltonian_lower (hN : 2 ≤ N) (v s : ℝ) :
    (T (v • stateProjection (Fin 2) 0 + s • stateProjection (Fin 2) 1)).hamiltonian =
      (T (bond (2 * (v - s)))).hamiltonian + (N * s) • 1 - (1 + s) • H₀ := by
  have he : stateProjection (Fin 2) 1 =
      1 + (-1 : ℝ) • LinearMap.toMatrix' (parentInteraction (pvbsTensor 1) 2) +
        (-1 : ℝ) • stateProjection (Fin 2) 0 := by
    rw [parent_eq]
    module
  simp only [he, Interaction.hamiltonian_translationInvariant_add,
    Interaction.hamiltonian_translationInvariant_real_smul, hamiltonian_one hN,
    hamiltonian_vacuum hN, hamiltonian_bond hN, parentRingInteraction]
  module

/-- A reversal-symmetric, charge-preserving contraction can be
replaced by the proposed bond at the specified gap. -/
theorem feasible_of_symmetric (hN : 2 ≤ N)
    {A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (hr : permuteSites Fin.revPerm A = A)
    (hc : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (hg : GapBounds (T A).hamiltonian (D 1) E δ) : δ ≤ 2 ∧ Feasible N δ := by
  obtain ⟨v, s, _, hv, hs, _, hlo, hhi⟩ := exists_comparison h₀ h₁ hr hc
  let β := 2 * (v - s)
  let U := (T (bond β)).hamiltonian + (N * s) • 1
  have hl : U - (1 + s) • H₀ ≤ (T A).hamiltonian := by
    rw [← hamiltonian_lower hN]
    exact Interaction.hamiltonian_translationInvariant_mono hlo
  have hu : (T A).hamiltonian ≤ U := by
    refine (Interaction.hamiltonian_translationInvariant_mono hhi).trans ?_
    rw [Interaction.hamiltonian_translationInvariant_add, hamiltonian_lower hN]
    have hp := (repulsion_nonneg N).trans (repulsion_le_parent hN)
    change U - (1 + s) • H₀ + H₀ ≤ U
    rw [add_smul, one_smul, ← sub_sub, sub_right_comm, sub_add_cancel]
    exact sub_le_self _ (smul_nonneg hs hp)
  have he : U * D 1 = (referenceEnergy N β + N * s) • D 1 := by
    rw [show U = _ from rfl, add_mul, bond_mul_one hN, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have hk : 1 ≤ Fintype.card (Fin N) := by simp; omega
  have hE : E = referenceEnergy N β + N * s := by
    refine (le_of_mul_stateProjection hk hu hg.eigen he).antisymm
      (le_of_mul_stateProjection hk hl ?_ hg.eigen)
    rw [sub_mul, he, Matrix.smul_mul, parent_mul_one hN, smul_zero, sub_zero]
  rw [hE] at hg
  have ht := (hg.of_le hu he).shift (-(N * s))
  unfold U at ht
  rw [neg_smul, ← sub_eq_add_neg, add_sub_cancel_right, add_neg_cancel_right] at ht
  exact ⟨(gap_le_charge hN ht).trans (by unfold β; linarith), feasible_of_gapBounds hN ht⟩

/-- **Universal nearest-neighbour reduction.** No number conservation,
translation symmetry, separate Hermiticity, or individual norm bound
is required of the input terms. The only budget is extensive. -/
theorem feasible_of_unique {ι : Type*} [Fintype ι] {S : ι → Finset (Fin N)}
    (Φ : Interaction (fun _ : Fin N ↦ Fin 2) S) (hN : 2 ≤ N)
    (hS : ∀ t, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (S t) 2)
    (hH : Φ.hamiltonian.IsHermitian) (hδ : 0 < δ) (hg : IsGapped Φ.hamiltonian E δ)
    (hw : ManyBody.groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) 1})
    (c : ι → ℂ) (hc : 2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N) :
    δ ≤ 2 ∧ Feasible N δ := by
  have hk : 1 ≤ Fintype.card (Fin N) := by simp; omega
  obtain ⟨A, F, h₀, h₁, hr, ha, h⟩ := exists_symmetric_of_gapBounds Φ hN hS hH
    ((gapBounds_stateProjection_iff hk hδ).mpr ⟨hH, hg, hw⟩) c (b := 1)
    (by simpa using hc)
  rw [one_smul] at h₁
  exact feasible_of_symmetric hN h₀ h₁ hr ha h

end MPSTensor.WState
