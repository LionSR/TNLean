/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberOrder

/-!
# Coordinates on the two-particle sector

An unordered pair of occupied sites specifies the spin configuration.
Symmetric functions of those sites extend by zero to the full spin
basis. In this convention a proposed hop into the other occupied
site automatically has zero amplitude.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V]

/-- On a vector supported in a number sector, full matrix multiplication
followed by restriction agrees with multiplication by the compression. -/
theorem numberSector_mulVec [DecidableEq V] (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) {k : ℕ}
    (x : (V → Fin 2) → ℂ) (h : ∀ σ, (occupied σ).card ≠ k → x σ = 0)
    (σ : {σ : V → Fin 2 // (occupied σ).card = k}) :
    (numberSector H k *ᵥ fun τ ↦ x τ.val) σ = (H *ᵥ x) σ.val := by
  rw [mulVec, mulVec, dotProduct, dotProduct, ← Fintype.sum_subtype_add_sum_subtype
    (fun τ ↦ (occupied τ).card = k), eq_comm]
  refine add_eq_left.mpr (sum_eq_zero fun τ _ ↦ ?_)
  simp [h τ τ.property]

variable [DecidableEq V] {a b c : V}

/-- Occupy the sites `a,b`, giving a one-particle configuration when
the two sites coincide. -/
def pairConfig (a b : V) : V → Fin 2 := occupiedEquiv.symm {a, b}

theorem occupied_pairConfig (a b : V) : occupied (pairConfig a b) = {a, b} :=
  occupiedEquiv.apply_symm_apply _

theorem pairConfig_apply (a b i : V) :
    pairConfig a b i = if i = a ∨ i = b then 1 else 0 := by
  simp [pairConfig, occupiedEquiv]

theorem pairConfig_comm (a b : V) : pairConfig a b = pairConfig b a := by
  rw [pairConfig, pairConfig, pair_comm]

theorem exists_pairConfig {σ : V → Fin 2} (hσ : (occupied σ).card = 2) :
    ∃ a b : V, a ≠ b ∧ σ = pairConfig a b := by
  obtain ⟨a, b, hab, h⟩ := card_eq_two.mp hσ
  exact ⟨a, b, hab, occupiedEquiv.injective (h.trans (occupied_pairConfig a b).symm)⟩

theorem pairConfig_comp_swap (hab : a ≠ b) (hcb : c ≠ b) :
    pairConfig a b ∘ Equiv.swap a c = pairConfig c b := by
  funext i
  simp only [Function.comp_apply, pairConfig_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm]

/-- Extension by zero of the symmetric part of a two-particle profile.
The argument is a spin configuration, so the choice of particle
labelling drops out. -/
def pairAmplitude (F : V → V → ℝ) (σ : V → Fin 2) : ℝ :=
  if (occupied σ).card = 2 then
    (∑ a ∈ occupied σ, ∑ b ∈ occupied σ, if a = b then 0 else F a b) / 2
  else 0

theorem pairAmplitude_eq_zero (F : V → V → ℝ) {σ : V → Fin 2}
    (h : (occupied σ).card ≠ 2) : pairAmplitude F σ = 0 :=
  ite_eq_right h

theorem pairAmplitude_pairConfig {F : V → V → ℝ} (h : ∀ i j, F i j = F j i) (a b : V) :
    pairAmplitude F (pairConfig a b) = if a = b then 0 else F a b := by
  by_cases he : a = b
  · subst b
    simp [pairAmplitude, occupied_pairConfig]
  simp only [pairAmplitude, occupied_pairConfig, card_pair he, ↓reduceIte, sum_pair he,
    ite_eq_right he, ite_eq_right (Ne.symm he), zero_add, add_zero, h b a]
  ring

/-- Moving one of the particles has zero amplitude at a collision. -/
theorem pairAmplitude_swap (F : V → V → ℝ) (hab : a ≠ b) (hac : a ≠ c) :
    (if pairConfig a b c = 0 then pairAmplitude F (pairConfig a b ∘ Equiv.swap a c)
      else 0) = pairAmplitude F (pairConfig c b) := by
  by_cases he : c = b
  · subst c
    simp [pairAmplitude, occupied_pairConfig, pairConfig_apply]
  rw [pairConfig_comp_swap hab he]
  simp [pairConfig_apply, hac.symm, he]

end ManyBody.Fermion
