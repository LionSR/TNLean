/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeAdmissible
public import TNLean.MPS.Examples.PVBS.WState.Windows
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberOrder
import TNLean.MPS.Examples.PVBS.WStatePairTest

/-!
# Constructing gapped Hamiltonians from local rewards

A top-eigenvalue bound for a positive contraction repeated around
a ring gives a feasible gap by taking local complements. With charge
conservation the comparison splits into the target sector and the
other particle counts. These are project lemmas.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace ManyBody

/-- Translating complements on the ring. -/
theorem Interaction.hamiltonian_translationInvariant_one_sub {N L : ℕ} [NeZero N]
    {α : Type*} [Fintype α] [DecidableEq α] (hN : L ≤ N)
    (A : Matrix (Fin L → α) (Fin L → α) ℂ) :
    (Interaction.translationInvariant N (1 - A)).hamiltonian =
      (N : ℝ) • (1 : Matrix _ _ ℂ) - (Interaction.translationInvariant N A).hamiltonian := by
  simp only [Interaction.hamiltonian_translationInvariant_of_le _ hN, placeAlong_sub,
    placeAlong_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Dual form of the linear gap conditions at the top of a spectrum. -/
theorem gapBounds_sub_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℂ} {c E δ : ℝ} :
    GapBounds (c • 1 - H) P E δ ↔ H * P = (c - E) • P ∧
      H ≤ (c - E - δ) • (1 : Matrix _ _ ℂ) + δ • P := by
  have he : c • (1 : Matrix ι ι ℂ) - (E • 1 + δ • (1 - P)) =
      (c - E - δ) • (1 : Matrix ι ι ℂ) + δ • P := by
    rw [sub_smul, sub_smul, smul_sub]; abel
  have hev : H * P = (c - E) • P ↔ (c • 1 - H) * P = E • P := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_smul,
      eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
  rw [← he, hev, le_sub_comm]
  exact ⟨fun h ↦ ⟨h.eigen, h.lower⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end ManyBody

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] {N L k : ℕ} [NeZero N]
  {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {c δ : ℝ}

/-- Check a reward bound separately on the selected particle number
and against a scalar on all remaining blocks. -/
theorem le_of_numberSector_reward (hw : ∀ σ τ, weight σ ≠ weight τ → H σ τ = 0)
    (hk : numberSector H k ≤ numberSector (c • (1 : Matrix _ _ ℂ) +
      δ • stateProjection V k) k)
    (hu : ∀ j ≤ Fintype.card V, j ≠ k → numberSector H j ≤ c • (1 : Matrix _ _ ℂ)) :
    H ≤ c • (1 : Matrix _ _ ℂ) + δ • stateProjection V k := by
  apply (le_iff_numberSector ?_).mpr
  · intro j hj
    by_cases h : j = k
    · exact h.symm ▸ hk
    rw [numberSector_add, numberSector_smul, numberSector_one, numberSector_smul,
      WState.numberSector_stateProjection_of_ne h, smul_zero, add_zero]
    exact hu j hj h
  intro σ τ h
  have hn : weight σ ≠ weight τ := h
  have ho : ¬(weight σ = k ∧ weight τ = k) := by omega
  simp only [hw σ τ hn, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (ne_of_apply_ne _ hn), stateProjection_apply,
    ite_eq_right ho, smul_zero, add_zero]

/-- Principal eigenvalue comparison for a local contraction repeated
around the ring. The advertised gap is measured from the reward `c+δ`. -/
theorem realizesGap_of_reward {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hk : k ≤ N) (hL : L ≤ N) (hδ : 0 < δ) (hA : 0 ≤ A ∧ A ≤ 1)
    (he : (Interaction.translationInvariant N A).hamiltonian * stateProjection (Fin N) k =
      (c + δ) • stateProjection (Fin N) k)
    (hu : (Interaction.translationInvariant N A).hamiltonian ≤
      c • (1 : Matrix _ _ ℂ) + δ • stateProjection (Fin N) k) :
    (Interaction.translationInvariant N (1 - A)).RealizesGap (amplitude (Fin N) k)
      ((N : ℝ) - (c + δ)) δ := by
  have h : GapBounds (Interaction.translationInvariant N (1 - A)).hamiltonian
      (stateProjection (Fin N) k) ((N : ℝ) - (c + δ)) δ := by
    rw [Interaction.hamiltonian_translationInvariant_one_sub hL, gapBounds_sub_iff,
      sub_sub_cancel, add_sub_cancel_right]
    exact ⟨he, hu⟩
  obtain ⟨_, hg, hw⟩ := (gapBounds_stateProjection_iff (by simpa) hδ).mp h
  exact ⟨Interaction.translationInvariant_term_nonneg (sub_nonneg.mpr hA.2),
    Interaction.translationInvariant_term_le_one (sub_le_self _ hA.1), hg, hw⟩

end MPSTensor.Dicke
