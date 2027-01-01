/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Moments
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
# Functions of a count of commuting projections

Evaluate a function of the number of positive outcomes by conditioning
on the first projector. Geometric sequences factor into single-projector
gates, so every function is a short linear combination of products.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Matrix ι ι ℂ} {L : List (Matrix ι ι ℂ)}

/-- Recursion on the two outcomes of the next measurement. -/
noncomputable def count :
    List (Matrix ι ι ℂ) → (ℕ → ℂ) →ₗ[ℂ] Matrix ι ι ℂ
  | [] => {
      toFun := fun f ↦ f 0 • 1
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }
  | P :: L => {
      toFun := fun f ↦ (1 - P) * count L f + P * count L (fun k ↦ f (k + 1))
      map_add' := by
        intro f g
        change _ + P * count L ((fun k ↦ f (k + 1)) + (fun k ↦ g (k + 1))) = _
        rw [map_add, map_add, mul_add, mul_add]
        exact add_add_add_comm ..
      map_smul' := by
        intro z f
        change _ + P * count L (z • fun k ↦ f (k + 1)) = z • _
        rw [map_smul, map_smul, Matrix.mul_smul, Matrix.mul_smul, smul_add] }

theorem count_nil (f : ℕ → ℂ) : count ([] : List (Matrix ι ι ℂ)) f = f 0 • 1 := rfl

theorem count_cons (f : ℕ → ℂ) :
    count (P :: L) f = (1 - P) * count L f + P * count L (fun k ↦ f (k + 1)) := rfl

theorem count_congr {f g : ℕ → ℂ} (h : ∀ k ≤ L.length, f k = g k) :
    count L f = count L g := by
  induction L generalizing f g with
  | nil => rw [count_nil, count_nil, h 0 (by simp)]
  | cons P L ih =>
    rw [count_cons, count_cons, ih (f := f) (g := g) (fun k hk ↦ h k (by simp; omega))]
    exact congrArg (fun X ↦ _ + P * X) (ih (fun k hk ↦ h _ (by simp; omega)))

/-- A test gate acting on a single projector's support. -/
noncomputable def gate (z : ℂ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + (z - 1) • P

theorem count_geometric (L : List (Matrix ι ι ℂ)) (z : ℂ) :
    count L (fun k ↦ z ^ k) = (L.map (gate z)).prod := by
  induction L with
  | nil => simp [count_nil]
  | cons P L ih =>
    rw [count_cons, show (fun k : ℕ ↦ z ^ (k + 1)) = z • (fun k : ℕ ↦ z ^ k) by
      ext k; exact pow_succ' z k, map_smul, ih, Matrix.mul_smul, List.map_cons, List.prod_cons]
    simp only [gate, sub_smul, one_smul, add_mul, sub_mul, one_mul, Matrix.smul_mul]
    abel

/-- Interpolation costs one term per possible count. -/
theorem count_products (L : List (Matrix ι ι ℂ)) (f : ℕ → ℂ) :
    ∃ c : Fin (L.length + 1) → ℂ,
      count L f = ∑ j, c j • (L.map (gate (j.val : ℂ))).prod := by
  obtain ⟨c, hc⟩ := moments L.length f
  refine ⟨c, (count_congr (g := ∑ j, c j • (fun k : ℕ ↦ (j.val : ℂ) ^ k)) ?_).trans ?_⟩
  · intro k hk
    simpa [Finset.sum_apply] using hc k hk
  · simp only [map_sum, map_smul, count_geometric]

end TNLean.PEPS.Approximation.Empirical
