/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Horizontal

/-!
# Weak joins from one gapped square

Choose the exponential rate and contact constant before the system
sizes. One pure rectangle has all the matched vertical strips and
admits the separated horizontal cycles on every admissible band.
No gap is postulated on the rectangle.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open Approximation TorusInformation TorusHorizontal TorusExtension

variable {m n b h q R : ℕ} [NeZero m] [NeZero n]
  {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable [Fintype I] {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)} {C D : ℝ}

variable {J Δ : ℝ}

/-- **Uniform weak horizontal joins.** At fixed aspect and collar
ratios the cost is bounded independently of both side lengths. -/
theorem square_joins (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∃ b₀ : ℕ, ∀ {m n b : ℕ} [NeZero m] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)},
      b₀ ≤ b → (n : ℝ) ≤ D * b →
      (64 * b ≤ m ∧ m ≤ n ∨
        20 * b ≤ n ∧ ∃ k : ℕ, 0 < k ∧ m = k * n ∧ (k : ℝ) ≤ Real.exp (a * b)) →
      IsTorusGround R J Δ Ω →
      (∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) →
      ∃ u : EuclideanSpace ℂ (TorusVertex m n → Fin q), ‖u‖ = 1 ∧
        (∀ t, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft t))) ∧
        Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) ∧
        ∀ {h : ℕ}, b ≤ h → 16 * h + 8 * b ≤ min m n →
          ∃ σ : Cells m h (Fin (m / (8 * h))), ∀ Y : Rows n h,
            Joins σ Y (K * ↑(m / (8 * h))) u := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨a, C, ha, hc, b₀, ht⟩ := TorusHorizontal.rectangle R hD hq hJ hΔ
  refine ⟨a, 4 * C, ha, by positivity, b₀ + 1, ?_⟩
  intro m n b _ _ Ω hb hn hm hΩ hsym
  obtain ⟨u, hu, he, hs, hi⟩ := ht (by omega) hn hm hΩ hsym
  refine ⟨u, hu, he, hs, ?_⟩
  intro h hh hw
  obtain ⟨σ⟩ := TorusHorizontal.partition (m := m) (h := h) (by omega) (by omega)
  refine ⟨σ, fun Y ↦ horizontal_join σ Y (hi hh) hu hw ?_⟩
  rw [Fintype.card_fin, mul_right_comm]

end TNLean.PEPS.TorusPreparation
