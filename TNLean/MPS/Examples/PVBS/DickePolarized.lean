/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeWindowCounts
public import TNLean.MPS.Examples.PVBS.DickeComplement

/-!
# Exact gap at the two polarized endpoints

The upper bound by the interaction range is attained by a diagonal
penalty on every nonempty window. Particle-hole symmetry gives the
same optimum at full filling. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {N L : ℕ} [NeZero N]

/-- The vacuum block is one-dimensional. -/
theorem numberSector_stateProjection_zero (V : Type*) [Fintype V] :
    numberSector (stateProjection V 0) 0 = 1 := by
  ext σ τ
  have hσ : weight σ.val = 0 := σ.property
  have hτ : weight τ.val = 0 := τ.property
  have he : σ = τ := Subtype.ext (((weight_eq_zero_iff _).mp hσ).trans
    ((weight_eq_zero_iff _).mp hτ).symm)
  subst τ
  simp [numberSector, stateProjection_apply, hσ]

/-- Every interval that touches an excitation pays one unit. -/
theorem realizesGap_polarized (hp : 0 < L) (hL : L ≤ N) :
    (Interaction.translationInvariant N
      (1 - layerReward (Fin L) (fun j ↦ if j = 0 then 1 else 0))).RealizesGap
      (amplitude (Fin N) 0) 0 L := by
  let a : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have ha (j) : a j ∈ Set.Icc (0 : ℝ) 1 := by unfold a; split <;> simp
  have he (σ : Fin N → Fin 2) (hσ : weight σ = 0) : windowScore hL a σ = N := by
    rw [windowScore_affine hL σ (u := 1) (v := 0)
      (fun j hj ↦ by simp [a, show j = 0 by omega])]
    ring
  have h : (Interaction.translationInvariant N (1 - layerReward (Fin L) a)).RealizesGap
      (amplitude (Fin N) 0) ((N : ℝ) - (N - (L : ℝ) + L)) L := by
    refine realizesGap_of_windowScore (Nat.zero_le N) hL (Nat.cast_pos.mpr hp) ha
      (fun σ hσ ↦ by rw [he σ hσ, sub_add_cancel]) ?_ ?_
    · intro σ hσ
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hσ) :
        0 < (weight σ : ℝ))
      refine windowScore_mul_le hL σ fun j hj ↦ ?_
      by_cases h : j = 0
      · simp [a, h]
      simpa [a, h] using sub_nonneg.mpr (show (j : ℝ) ≤ weight σ by exact_mod_cast hj)
    rw [numberSector_add, numberSector_smul, numberSector_one, numberSector_smul,
      numberSector_stateProjection_zero, ← add_smul, sub_add_cancel]
    exact numberSector_layerReward_le hL ha fun σ hσ ↦ (he σ hσ).le
  simpa only [sub_add_cancel, sub_self] using h

/-- Sharp gap as a function of range in the empty sector. -/
theorem maximumGap_zero_filling (hL : L ≤ N) : maximumGap N 0 L = L := by
  refine le_antisymm (maximumGap_le (by omega) hL (by positivity)
    (fun _ h ↦ h.le_range (by omega) hL)) ?_
  rcases Nat.eq_zero_or_pos L with rfl | hp
  · rw [Nat.cast_zero]
    exact maximumGap_nonneg _ _ _
  exact (admitsGap_of_translationInvariant hL (Nat.cast_pos.mpr hp)
    (realizesGap_polarized hp hL)).le_maximumGap (by omega) hL

/-- Sharp gap as a function of range in the full sector. -/
theorem maximumGap_full_filling (hL : L ≤ N) : maximumGap N N L = L := by
  simpa using (maximumGap_complement (Nat.zero_le N) hL).trans (maximumGap_zero_filling hL)

end MPSTensor.Dicke
