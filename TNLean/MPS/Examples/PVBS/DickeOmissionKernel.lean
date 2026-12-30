/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeWindowCounts
public import TNLean.MPS.Examples.PVBS.DickeFluctuationProjection

/-!
# The kernel of a translated all-but-one-site reward

At a fixed particle count the sum has only two components. The first
is constant on the block. The second is proportional to the centered
occupation kernel. The coefficients apply to arbitrary real local
scores, including signed ones.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {N k : ℕ} [NeZero N] {σ τ : Fin N → Fin 2}

local notation "Y" => occupationColumns (Fin N) k

omit [NeZero N] in
private theorem sum_bits (hσ : weight σ = k) :
    ∑ i, ((σ i).val : ℂ) = k := by
  rw [← hσ, weight_eq_sum_val, Nat.cast_sum]

/-- Summed overlap of the occupied indicators with the uniform
component separated off. -/
theorem occupied_kernel (hσ : weight σ = k) (hτ : weight τ = k) :
    ∑ i, ((σ i).val : ℂ) * (τ i).val = (k : ℂ) ^ 2 / N + (Y * Yᴴ) σ τ := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, occupationColumns_apply _ hσ, occupationColumns_apply _ hτ,
    Fintype.card_fin, star_sub, star_div₀, star_natCast, mul_sub, sub_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum, sum_bits hσ, sum_bits hτ]
  field_simp
  ring

/-- The corresponding overlap for vacancies has the same fluctuation
component. -/
theorem vacant_kernel (hσ : weight σ = k) (hτ : weight τ = k) :
    ∑ i, (1 - ((σ i).val : ℂ)) * (1 - ((τ i).val : ℂ)) =
      ((N : ℂ) - k) ^ 2 / N + (Y * Yᴴ) σ τ := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [mul_sub, sub_mul, one_mul, mul_one, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, sum_bits hσ, sum_bits hτ, occupied_kernel hσ hτ]
  field_simp
  ring

/-- Coefficient multiplying each entry of a local Dicke block. -/
def omissionCoeff (N : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ := a j / (N - 1).choose j

local notation "hN" => Nat.sub_le N 1
local notation "R" => layerReward (Fin (N - 1))

private theorem omission_entry (a : ℕ → ℝ) (hσ : weight σ = k) (hτ : weight τ = k)
    (i : Fin N) :
    let x := i + lastOffset N
    placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN i) (R a) σ τ =
      (omissionCoeff N a k : ℂ) * ((1 - ((σ x).val : ℂ)) * (1 - ((τ x).val : ℂ))) +
      (omissionCoeff N a (k - 1) : ℂ) * (((σ x).val : ℂ) * (τ x).val) := by
  intro x
  have ho : (∀ v, (∀ j, ringWindow hN i j ≠ v) → σ v = τ v) ↔ σ x = τ x := by
    simp [← show i + lastOffset N = x from rfl, -ringWindow_apply, ringWindow_pred_outside]
  have he : weight (σ ∘ ringWindow hN i) = k - (σ x).val := by
    have h := weight_ringWindow_pred i σ
    unfold x
    omega
  have he' : weight (τ ∘ ringWindow hN i) = k - (τ x).val := by
    have h := weight_ringWindow_pred i τ
    unfold x
    omega
  simp only [placeAlong_apply, ho, ← Function.comp_def]
  rcases show σ x = 0 ∨ σ x = 1 by omega with h | h <;>
    rcases show τ x = 0 ∨ τ x = 1 by omega with h' | h' <;>
    simp [h, h', layerReward, he, he', omissionCoeff, div_eq_mul_inv]

/-- Entrywise decomposition at a fixed weight. -/
theorem omission_kernel (a : ℕ → ℝ) (hσ : weight σ = k) (hτ : weight τ = k) :
    (Interaction.translationInvariant N (R a)).hamiltonian σ τ =
      (omissionCoeff N a k : ℂ) * (((N : ℂ) - k) ^ 2 / N + (Y * Yᴴ) σ τ) +
      (omissionCoeff N a (k - 1) : ℂ) * ((k : ℂ) ^ 2 / N + (Y * Yᴴ) σ τ) := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hN, Matrix.sum_apply,
    ← vacant_kernel hσ hτ, ← occupied_kernel hσ hτ, mul_sum, mul_sum, ← sum_add_distrib]
  refine (sum_congr rfl fun i _ ↦ omission_entry a hσ hτ i).trans ?_
  exact Fintype.sum_equiv (Equiv.addRight (lastOffset N)) _ _ (fun _ ↦ rfl)

end MPSTensor.Dicke
