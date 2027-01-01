/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Growth

/-!
# Extending a gapped square to an exponentially long pure rectangle

The state is chosen before the tested strip. Its density is
translation invariant along both axes, and the estimate holds
uniformly up to an exponentially large multiplier. No Hamiltonian
is required on the longer lattice.

## References

For the comparison of torus ground states see Cirac, Garre-Rubio
and Pérez-García, arXiv:1903.09439, §2.2, Question 9. The construction
and example are in `docs/new-results/torus-extension.md`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

variable {W : Type} [Fintype W] [DecidableEq W] {ε μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

variable {R : ℕ} {D J Δ : ℝ}

/-- **Pure extension.** Uniformly for every `k ≤ exp (a*b)`,
one pure state on the original `k*n` by `n` physical spins
reproduces all cyclic strips of width up to `n - 8*b`. -/
theorem long_rectangle (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a : ℝ, 0 < a ∧ ∃ b₀ : ℕ, ∀ {n b k : ℕ} [NeZero n] [NeZero k]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)},
      20 * b ≤ n → b₀ ≤ b → (n : ℝ) ≤ D * b → (k : ℝ) ≤ Real.exp (a * b) →
      IsTorusGround R J Δ Ω →
      (∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) →
      ∃ u : EuclideanSpace ℂ (TorusVertex (k * n) n → Fin q), ‖u‖ = 1 ∧
        (∀ t, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft t))) ∧
        Strips n (k * n) b (Embedding.refl _) Ω u (Real.exp (-(a * b))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨r, C, hr, hC, hi⟩ := square_bands R hD hq hJ hΔ
  obtain ⟨d, K, hd, hK, hx⟩ := long_entropy R hD hq hJ hΔ
  obtain ⟨a, ha, har, s₀, hcost⟩ := extension_cost hr hC ((ExpBound.exp hd).scale hK.le) q D
  refine ⟨a, ha, ⌈s₀⌉₊, ?_⟩
  intro n b k _ _ Ω hb hb₀ hn hk hΩ ht
  obtain ⟨p, hp, hs, ht'⟩ := extend k (by omega) hΩ.norm (hi hΩ hn) ht
  have hs' : Strips n (k * n) b Embedding.inl Ω p
      (2 * seamError (C * Real.exp (-(r / 2 * b)))) :=
    Strips.mono hs (joined_rate (Nat.cast_nonneg b) har hC.le hk)
  have hE := hx hΩ hp hn hb hs'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  obtain ⟨hlt, herr⟩ := hcost b ((Nat.le_ceil _).trans (Nat.cast_le.mpr hb₀)) n hn k hk' hk
  obtain ⟨u, hu, hur, hsym⟩ := pure_replacement Embedding.inl hp hE hlt
  exact ⟨u, hu, fun t ↦ hsym _ (ht' t), Strips.mono (Strips.replace hs' hur) herr⟩

end TNLean.PEPS.TorusExtension
