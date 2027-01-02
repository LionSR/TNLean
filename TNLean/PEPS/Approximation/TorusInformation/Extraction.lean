/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Replacement

/-!
# A single pure state from two buffered comparisons

Apply the torus bound to two interior regions that partition the
physical spins. No hypotheses are needed on the size of the rest
of the system or on correlations within that register.

## References

The finite-volume comparison is motivated by Cirac, Garre-Rubio
and Pérez-García, arXiv:1903.09439, §2.2, Question 9. See the
proof and examples in `docs/new-results/torus-information.md`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

variable {k : ℕ} {D s : ℝ}

/-- The output state on `A` is chosen before the test `B`. -/
theorem replace_tests {A B W : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    {ψ : EuclideanSpace ℂ (W → Fin q)} {u : EuclideanSpace ℂ (A → Fin q)}
    {g : A ↪ W} {f : B ↪ TorusVertex n n} {a : B ↪ A} {δ η : ℝ}
    (h : Matches g (Function.Embedding.refl A) ψ u δ)
    (hm : Matches f (a.trans g) Ω ψ η) : Matches f a Ω u (η + δ) :=
  hm.trans (h.restrict a)

/-- A single pure physical replacement with a simultaneous bound
on the full system and exact preservation of commuting symmetries. -/
theorem extract_physical (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {A W : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
      {ψ : EuclideanSpace ℂ (W → Fin q)} {X : Finset W} {s δ : ℝ} (g : A ↪ W),
      let P := (Finset.univ.map g)ᶜ
      let b := C * Real.exp (-(c * s)) + 12 * √(δ / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)
      let e := windowConfigEquiv (X := Qudits W q) g
      let ρ := (regionState ψ (Finset.univ.map g)).submatrix e e
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * s →
      Buffered Ω ψ X P s δ → Buffered Ω ψ (X ∪ P)ᶜ P s δ → b < Real.log 2 →
      ∃ u : EuclideanSpace ℂ (A → Fin q), ‖u‖ = 1 ∧
        Matches g (Function.Embedding.refl A) ψ u (2 * b) ∧
        ∀ M, Commute ρ M → Commute (vecMulVec u.ofLp (star u.ofLp)) M := by
  obtain ⟨c, C, hc, hC, hi⟩ := register_entropy R hD hq hJ hΔ
  refine ⟨c, C, hc, hC, ?_⟩
  intro n _ Ω A W _ _ _ _ ψ X s δ g P b e ρ hΩ hψ hn hx hy hb
  exact pure_replacement g hψ (hi hΩ hψ hn hx hy) hb

end TNLean.PEPS.TorusInformation
