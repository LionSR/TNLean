/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Dirichlet

/-!
# A gap inequality for orthogonal records

Let `Ω = ∑ x, ψ x` be an orthogonal decomposition. The gap bounds the variance
of each cut by the matrix elements of the Hamiltonian across the cut. Summing
over level sets gives a first-moment inequality for every integer observable.
See §1 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace

noncomputable section

namespace WordRecord

variable {X N : Type*} [Fintype X]

/-- Summing the two oriented cuts at each integer level. -/
private theorem coarea (K : X → X → ℝ)
    (hK : ∀ g : X → ℝ, ∑ x, ∑ y, K x y * (g x - g y) ^ 2 ≤ 0) (f : X → ℕ) :
    ∑ x, ∑ y, K x y * |(f x : ℝ) - f y| ≤ 0 := by
  classical
  suffices ∀ n : ℕ, ∀ g : X → ℕ, (∀ x, g x ≤ n) →
      ∑ x, ∑ y, K x y * |(g x : ℝ) - g y| ≤ 0 from
    this _ f fun x ↦ le_sup (f := f) (mem_univ x)
  intro n
  induction n with
  | zero =>
    intro g hg
    simp [fun x ↦ Nat.eq_zero_of_le_zero (hg x)]
  | succ n ih =>
    intro g hg
    have h := add_nonpos (ih (fun x ↦ g x - 1) (fun x ↦ by
      have := hg x
      omega)) (hK (fun x ↦ if g x = 0 then 0 else 1))
    simp only [← sum_add_distrib] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    cases hx : g x <;> cases hy : g y <;>
      simp (disch := positivity) [abs_of_nonneg, mul_add, -neg_add_rev, neg_sq]

variable [Fintype N] {ψ : X → EuclideanSpace ℂ N} {Ω : EuclideanSpace ℂ N}
  {H : Matrix N N ℂ} {E Δ : ℝ}

/-- Absolute matrix element divided by the full gap. -/
def transfer [DecidableEq N] (H : Matrix N N ℂ) (Δ : ℝ) (ψ : X → EuclideanSpace ℂ N)
    (x y : X) : ℝ :=
  |(⟪ψ x, toEuclideanLin H (ψ y)⟫_ℂ).re| / Δ

variable [DecidableEq N]

/-- Pairwise mean absolute differences of an integer observable are controlled by
its changes across the Hamiltonian matrix elements. No sign assumption is made. -/
theorem variation_le (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (hs : ∑ x, ψ x = Ω) (ho : Pairwise fun x y ↦ ⟪ψ x, ψ y⟫_ℂ = 0) (f : X → ℕ) :
    ∑ x, ∑ y, ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2 * |(f x : ℝ) - f y| ≤
      ∑ x, ∑ y, transfer H Δ ψ x y * |(f x : ℝ) - f y| := by
  let a (x y) := (⟪ψ x, toEuclideanLin H (ψ y)⟫_ℂ).re
  let K (x y) := Δ * (‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2) + a x y
  have hK (g : X → ℝ) : ∑ x, ∑ y, K x y * (g x - g y) ^ 2 ≤ 0 := by
    simp only [K, add_mul, sum_add_distrib, mul_assoc Δ, ← mul_sum, ← le_neg_iff_add_nonpos_right]
    exact gap_mul_variation_sq_le hH hΩ hg hl hs ho g
  have h := coarea K hK f
  simp only [K, add_mul, sum_add_distrib, mul_assoc Δ, ← mul_sum,
    ← le_neg_iff_add_nonpos_right] at h
  simp only [transfer, div_mul_eq_mul_div, ← sum_div]
  rw [le_div_iff₀ hΔ, mul_comm]
  refine h.trans ?_
  simp only [← sum_neg_distrib, ← neg_mul]
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (neg_le_abs _) (abs_nonneg _)

end WordRecord
