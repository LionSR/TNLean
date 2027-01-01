/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Transfer

/-!
# Two matched rectangles control a purifier

The rectangles can overlap. Their interiors partition the physical
system. The same auxiliary register lies outside both rectangles,
and its entropy is half the sum of the two mutual informations.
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

variable {W : Type} [Fintype W] [DecidableEq W]
  {ψ : EuclideanSpace ℂ (W → Fin q)} {X P : Finset W}

/-- For a pure tripartite system the two correlations with the
third part sum to twice its entropy. -/
theorem register_identity (ψ : EuclideanSpace ℂ (W → Fin q)) (hd : Disjoint X P) :
    regionMutualInformation ψ X P + regionMutualInformation ψ (X ∪ P)ᶜ P =
      2 * regionEntropy ψ P := by
  have hx : (X ∪ P)ᶜ ∪ P = Xᶜ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_compl]
    have h : i ∈ X → i ∉ P := fun hi ↦ Finset.disjoint_left.mp hd hi
    tauto
  rw [regionMutualInformation, regionMutualInformation, hx,
    regionEntropy_compl, regionEntropy_compl]
  ring

/-- A pair of accurate rectangles bounds the entropy of an arbitrary
purifying register. No independence of the two errors is assumed. -/
theorem register_entropy (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {W : Type} [Fintype W] [DecidableEq W]
      {ψ : EuclideanSpace ℂ (W → Fin q)} {X P : Finset W} {s δ : ℝ},
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * s →
      Buffered Ω ψ X P s δ → Buffered Ω ψ (X ∪ P)ᶜ P s δ →
      regionEntropy ψ P ≤ C * Real.exp (-(c * s)) +
        12 * √(δ / 2) * (1 + (n : ℝ) ^ 2 * Real.log q) := by
  obtain ⟨c, C, hc, hC, hi⟩ := transferred_information R hD hq hJ hΔ
  refine ⟨c, C, hc, hC, ?_⟩
  intro n _ Ω W _ _ ψ X P s δ hΩ hψ hn hx hy
  linarith [register_identity ψ hx.disjoint, hi hΩ hψ hn hx, hi hΩ hψ hn hy]

end TNLean.PEPS.TorusInformation
