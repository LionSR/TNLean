/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Series reduction for two adjacent swaps

For a unitary representation of a permutation group the displacements
`‖x - ρ (swap i j) x‖` satisfy the triangle inequality in the site
indices. This gives the degree-two case of the octopus inequality,
the estimate used in Aldous' spectral gap theorem for a path or cycle.
The proof below uses only the relations of three transpositions.
It applies also to nonfaithful actions and to infinite-dimensional spaces.
-/

@[expose] public section

noncomputable section

open Equiv
open scoped InnerProductSpace

namespace ManyBody.Swap

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_triangle (A B C : E ≃ₗᵢ[ℂ] E) (x : E)
    (ha : ∀ y, A (A y) = y) (hb : ∀ y, B (B y) = y)
    (hac : ∀ y, A (B (A y)) = C y) (hbc : ∀ y, B (A (B y)) = C y) :
    ‖x - C x‖ ≤ ‖x - A x‖ + ‖x - B x‖ := by
  let z := B (x - A x) + A (x - B x)
  let d := (x - C x) - z
  have hdA : A d = -d := by
    have he : A (C x) = B (A x) := by rw [← hac, ha]
    simp only [d, z, map_add, map_sub, he, ha, hac]
    abel
  have hdB : B d = -d := by
    have he : B (C x) = A (B x) := by rw [← hbc, hb]
    simp only [d, z, map_add, map_sub, he, hb, hbc]
    abel
  have hdC : C d = -d := by rw [← hac, hdA, map_neg, hdB, neg_neg, hdA]
  have hr (S : E ≃ₗᵢ[ℂ] E) (hs : S d = -d) (y : E) : ⟪S y, d⟫_ℂ = -⟪y, d⟫_ℂ := by
    simpa only [hs, inner_neg_right, neg_eq_iff_eq_neg] using S.inner_map_map y d
  have h₁ : ⟪x - C x, d⟫_ℂ = 2 * ⟪x, d⟫_ℂ := by
    rw [inner_sub_left, hr C hdC]
    ring
  have h₂ : ⟪z, d⟫_ℂ = -(4 * ⟪x, d⟫_ℂ) := by
    unfold z
    rw [inner_add_left, hr B hdB, hr A hdA, inner_sub_left,
      inner_sub_left, hr A hdA, hr B hdB]
    ring
  have h₃ : ⟪d, d⟫_ℂ = 3 * ⟪x - C x, d⟫_ℂ := by
    change ⟪x - C x - z, d⟫_ℂ = _
    rw [inner_sub_left, h₁, h₂]
    ring
  have he : ‖d‖ ^ 2 = 3 * (⟪x - C x, d⟫_ℂ).re := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re h₃
  calc
    _ ≤ ‖z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [show z = x - C x - d by unfold d; abel,
        norm_sub_sq (𝕜 := ℂ) (x - C x) d, RCLike.re_to_complex]
      linarith only [he, sq_nonneg ‖d‖]
    _ ≤ _ := by
      exact (norm_add_le _ _).trans_eq
        (congrArg₂ (· + ·) (B.norm_map _) (A.norm_map _))

variable [DecidableEq V] (ρ : Equiv.Perm V →* E ≃ₗᵢ[ℂ] E)

private theorem swap_twice (i j : V) (y : E) : ρ (swap i j) (ρ (swap i j) y) = y := by
  change (ρ (swap i j) * ρ (swap i j)) y = _
  rw [← map_mul, swap_mul_self, map_one]
  rfl

/-- A swap is a self-adjoint unitary in every unitary representation. -/
theorem inner_swap (i j : V) (x y : E) :
    ⟪ρ (swap i j) x, y⟫_ℂ = ⟪x, ρ (swap i j) y⟫_ℂ := by
  simpa only [swap_twice] using (ρ (swap i j)).inner_map_map x (ρ (swap i j) y)

/-- The displacement of a vector by a swap obeys a triangle inequality
in the swapped sites. This is stronger than counting the three swaps
in the usual word for the transposition of the outer endpoints. -/
theorem norm_sub_swap_le (x : E) (a v b : V) :
    ‖x - ρ (swap a b) x‖ ≤ ‖x - ρ (swap a v) x‖ + ‖x - ρ (swap v b) x‖ := by
  by_cases hav : a = v
  · simp [hav]
  by_cases hbv : b = v
  · simp [hbv]
  by_cases hab : a = b
  · subst a
    rw [show swap b b = (1 : Perm V) from swap_self b, map_one, LinearIsometryEquiv.coe_one,
      id_eq, sub_self, norm_zero]
    positivity
  refine norm_triangle _ _ _ x (swap_twice ρ a v) (swap_twice ρ v b) ?_ ?_
  · intro y
    change (ρ (swap a v) * ρ (swap v b) * ρ (swap a v)) y = _
    rw [← map_mul, ← map_mul, mul_swap_eq_swap_mul (swap a v),
      swap_apply_right,
      swap_apply_of_ne_of_ne (Ne.symm hab) hbv, mul_assoc,
      swap_mul_self, mul_one]
  · intro y
    change (ρ (swap v b) * ρ (swap a v) * ρ (swap v b)) y = _
    rw [← map_mul, ← map_mul, mul_swap_eq_swap_mul (swap v b),
      swap_apply_left,
      swap_apply_of_ne_of_ne hav hab, mul_assoc, swap_mul_self, mul_one]

/-- Replacing two edges of strengths `p` and `q` in series by a single
edge of strength `pq/(p+q)` can only decrease the swap energy. -/
theorem series_le (x : E) (a v b : V) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p + q) :
    p * q / (p + q) * ‖x - ρ (swap a b) x‖ ^ 2 ≤
      p * ‖x - ρ (swap a v) x‖ ^ 2 + q * ‖x - ρ (swap v b) x‖ ^ 2 := by
  calc
    _ ≤ p * q / (p + q) *
        (‖x - ρ (swap a v) x‖ + ‖x - ρ (swap v b) x‖) ^ 2 := by
      gcongr
      exact norm_sub_swap_le ρ x a v b
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      linarith only [sq_nonneg (p * ‖x - ρ (swap a v) x‖ - q * ‖x - ρ (swap v b) x‖)]

end ManyBody.Swap
