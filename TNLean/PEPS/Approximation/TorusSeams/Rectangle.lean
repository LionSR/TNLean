/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Twirl

/-!
# Shortening a square torus to a pure translation-invariant rectangle

Given a gapped square with translation-invariant density, replace
one circumference by any comparable smaller value. A single pure
state on the original spins reproduces every sufficiently narrow
full-height strip to exponential accuracy. No gap or Hamiltonian
on the rectangle is assumed.

## References

For the square-torus convergence problem see Cirac, Garre-Rubio
and Pérez-García, arXiv:1903.09439, §2.2, Question 9. The finite
construction and a worked example are in
`docs/new-results/torus-seams.md`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

open Function

variable {q R : ℕ} {J Δ D ε : ℝ} {W : Type} [Fintype W] [DecidableEq W]
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}
  {hm : m ≤ n} {g : TorusVertex m n ↪ W}

theorem Strips.mono {η : ℝ} (hs : Strips n m b g Ω ψ ε) (h : ε ≤ η) :
    Strips n m b g Ω ψ η := by
  intro w hw x X t T _ _ f F hf
  exact matches_mono (hs hw x X t f F hf) h

/-- **One pure shorter rectangle.** The constants are fixed before
the square, the new circumference, or the test. The physical density
is translation invariant along both axes. All tests of width
`w + 8*b ≤ m` have full trace error at most `exp (-(a*b))`. -/
theorem pure_rectangle (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a : ℝ, 0 < a ∧ ∃ b₀ : ℕ, ∀ {n m b : ℕ} [NeZero n] [NeZero m]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)},
      m ≤ n → 64 * b ≤ m → b₀ ≤ b → (n : ℝ) ≤ D * b → IsTorusGround R J Δ Ω →
      (∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) →
      ∃ u : EuclideanSpace ℂ (TorusVertex m n → Fin q), ‖u‖ = 1 ∧
        (∀ t, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft t))) ∧
        Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, C, hc, hC, hi⟩ := square_bands R hD hq hJ hΔ
  obtain ⟨d, K, hd, hK, hx⟩ := extract_physical R hD hq hJ hΔ
  have he : ExpBound (fun s ↦ K * Real.exp (-(d * (8 * s)))) := by
    simpa only [mul_assoc] using (ExpBound.exp (show 0 < d * 8 by positivity)).scale hK.le
  obtain ⟨a, ha, s₀, hcost⟩ := extraction_cost ((ExpBound.exp hc).scale hC.le).seam he q D
  refine ⟨a, ha, ⌈s₀⌉₊, ?_⟩
  intro n m b _ _ Ω hm hb hb₀ hn hΩ ht
  obtain ⟨p, hp, hs⟩ := shorten hm (by omega) hΩ.norm (ht _) (hi hΩ hn)
  obtain ⟨z, hz, hs', ht'⟩ := Strips.twirl (hs.strips ht) hp
  obtain ⟨X, h₁, h₂⟩ := StripCharts.halves (hs'.charts hm) (by omega)
  obtain ⟨hlt, herr⟩ := hcost b ((Nat.le_ceil _).trans (Nat.cast_le.mpr hb₀)) n hn
  have hn' : (n : ℝ) ≤ D * ↑(8 * b) := hn.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega)) hD)
  have h := hx Embedding.inl hΩ hz hn' h₁ h₂
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨u, hu, hur, hsym⟩ := h hlt
  exact ⟨u, hu, fun t ↦ hsym _ (ht' t), Strips.mono (hs'.replace hur) herr⟩

/-- In particular, a single finite-range interaction repeated at
all anchors needs no separate symmetry hypothesis. The constants
are uniform in the matrix subject to the norm and gap bounds. -/
theorem translated_rectangle {r : ℕ} (hr : 0 < r) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a : ℝ, 0 < a ∧ ∃ b₀ : ℕ, ∀ {n m b : ℕ} [NeZero n] [NeZero m]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {E : ℝ}
      (w : TorusVertex n n → SquareLatticeVertex r r ↪ TorusVertex n n)
      (M : Matrix (SquareLatticeVertex r r → Fin q) (SquareLatticeVertex r r → Fin q) ℂ),
      r ≤ n → (∀ x i, w x i = x + ((i.1.val : ZMod n), (i.2.val : ZMod n))) →
      M.IsHermitian → ‖M‖ ≤ J → m ≤ n → 64 * b ≤ m → b₀ ≤ b → (n : ℝ) ≤ D * b →
      ‖Ω‖ = 1 → IsGapped (Interaction.translates w M).hamiltonian E Δ →
      groundSpace (Interaction.translates w M).hamiltonian E = ℂ ∙ Ω →
      ∃ u : EuclideanSpace ℂ (TorusVertex m n → Fin q), ‖u‖ = 1 ∧
        (∀ t, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft t))) ∧
        Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) := by
  obtain ⟨a, ha, b₀, h⟩ := pure_rectangle r hD hq
    (show 0 ≤ (r : ℝ) ^ 2 * J by positivity) hΔ
  refine ⟨a, ha, b₀, ?_⟩
  intro n m b _ _ Ω E w M hn hw hh hM hm hb hb₀ hD' hΩ hg hl
  exact h hm hb hb₀ hD' ((LocalTerms.square hr hn w hw hh hM).ground hΩ hg hl)
    (translates_invariant w (fun i ↦ (i.1.val, i.2.val)) hw hΩ hl)

end TNLean.PEPS.TorusSeams
