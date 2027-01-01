/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Uniform

/-!
# A single rectangle for vertical and horizontal tests

The square source has a unique gapped ground state. Choose the
new circumference once. The same pure state then works for every
labelled vertical strip, both horizontal cuts and every taper
scale. Only the square needs a Hamiltonian.

## References

For the finite-size question see Cirac, Garre-Rubio and
Pérez-García, arXiv:1903.09439, §2.2, Question 9.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}

/-- **Changing one circumference.** Shortening and enlargement
admit a common rate. In addition to full-height strip accuracy,
the physical state satisfies the contact bound used by
`ContactBound.retained`, `ContactBound.missing` and
`ContactBound.horizontal`. -/
theorem rectangle (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ b₀ : ℕ, ∀ {m n b : ℕ} [NeZero m] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)},
      b₀ ≤ b → (n : ℝ) ≤ D * b →
      (64 * b ≤ m ∧ m ≤ n ∨
        20 * b ≤ n ∧ ∃ k : ℕ, 0 < k ∧ m = k * n ∧ (k : ℝ) ≤ Real.exp (a * b)) →
      IsTorusGround R J Δ Ω →
      (∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) →
      ∃ u : EuclideanSpace ℂ (TorusVertex m n → Fin q), ‖u‖ = 1 ∧
        (∀ t, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft t))) ∧
        Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) ∧
        ∀ {h : ℕ}, b ≤ h → ContactBound u 6 b h C := by
  obtain ⟨r, hr, b₁, hs⟩ := pure_rectangle R hD hq hJ hΔ
  obtain ⟨s, ht, b₂, hl⟩ := TorusExtension.long_rectangle R hD hq hJ hΔ
  let a := min r s
  have ha : 0 < a := lt_min hr ht
  obtain ⟨C, hC, b₃, hc⟩ := uniform_contacts R ha hD hq hJ hΔ
  refine ⟨a, C, ha, hC, max b₁ (max b₂ b₃), ?_⟩
  intro m n b _ _ Ω hb hn hm hΩ hsym
  have hrate {d : ℝ} (h : a ≤ d) : Real.exp (-(d * b)) ≤ Real.exp (-(a * b)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  rcases hm with ⟨hw, hm⟩ | ⟨hw, k, hk, rfl, h₁⟩
  · obtain ⟨u, hu, ht, he⟩ := hs hm hw (by omega) hn hΩ hsym
    have hf : Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) :=
      Strips.mono he (hrate (min_le_left _ _))
    exact ⟨u, hu, ht, hf, fun hh ↦ hc (by omega) hh hn hΩ hu hf⟩
  · have : NeZero k := ⟨hk.ne'⟩
    have h₂ : (k : ℝ) ≤ Real.exp (s * b) :=
      h₁.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Nat.cast_nonneg _)))
    obtain ⟨u, hu, ht, he⟩ := hl hw (by omega) hn h₂ hΩ hsym
    have hf : Strips n (k * n) b (Embedding.refl _) Ω u (Real.exp (-(a * b))) :=
      Strips.mono he (hrate (min_le_right _ _))
    exact ⟨u, hu, ht, hf, fun hh ↦ hc (by omega) hh hn hΩ hu hf⟩

end TNLean.PEPS.TorusHorizontal
