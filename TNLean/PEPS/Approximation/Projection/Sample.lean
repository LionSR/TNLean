/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.RecordedKet
public import TNLean.PEPS.Approximation.Projection.Rim
public import TNLean.PEPS.Approximation.Periodic.ConvergentTargets
import TNLean.PEPS.Approximation.Local.WindowPEPS

/-!
# A tensor whose bond is independent of sample size

A sample can be arbitrarily large compared to the patch. Compress
its mean into the patch before representing the latter by an exact
open snake. This gives an explicit cost even without a gap or a
quantitative hypothesis on convergence.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection


open scoped BigOperators

variable {W : Type} [Fintype W] [DecidableEq W] {q m r n : ℕ} [NeZero n]

def snakeBond (q r m : ℕ) : ℕ :=
  (period r m + 1) ^ 2 * q ^ (m ^ 2 / 2)

/-- The proof uses only the translates inside the
sampled subsquare. A uniform estimate over the entire torus suffices. -/
theorem from_sample (hq : 2 ≤ q) (w : W ↪ Point r) (hr : 0 < r) (hm : r < m)
    (hroom : records W q ≤ q ^ m) (hn : m - 1 ≤ n) {ψ : Ket (Site n) q} (hψ : ‖ψ‖ = 1)
    {ρ : Density W q} (hρ : traceNorm ρ = 1) {δ : ℝ}
    (hs : ∀ v, traceNorm (marginal (Window.atSite w (by omega : r ≤ n) v) ψ - ρ) ≤ δ) :
    ∃ a : Entry (snakeBond q r m) q, ∃ τ, a.Realizes w τ ∧
      traceNorm (τ - ρ) ≤ δ + (8 * (r : ℝ) + 12) / m := by
  let : NeZero q := ⟨by omega⟩
  let g := Window.atSite (Function.Embedding.refl _) hn 0
  let u (t : Window.Offset r (m - 1)) := w.trans (Window.inside (by omega : r ≤ m - 1) t)
  obtain ⟨φ, hu, hsum⟩ := exists_mean_ket (data m) g u (hroom.trans (room (by omega))) ψ
  have hφ := hu.trans hψ
  obtain ⟨P, hD, hp⟩ := ShiftedTiling.exists_exact_square_snake (by omega : 0 < m)
    (by omega : 1 ≤ q) φ
  obtain ⟨a, he⟩ := synthesize hq r P (fun e ↦ (hD e).2) (hp.symm ▸ hφ)
  have hl := he W w
  rw [hp] at hl
  refine ⟨a, _, hl, (rim_error hq w hr hm hφ hρ).trans (add_le_add ?_ le_rfl)⟩
  have hmean : (𝔼 t, marginal ((u t).trans (data m)) φ) =
      𝔼 t, marginal ((u t).trans g) ψ := by
    rw [Finset.expect_univ, Finset.expect_univ, hsum]
  rw [hmean]
  let f (t) := marginal ((u t).trans g) ψ - ρ
  have hi (t) : traceNorm (f t) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hs (t.1.val, t.2.val))
    unfold f
    congr 3
    ext i
    · exact (zero_add _).trans (Nat.cast_add _ _)
    · exact (zero_add _).trans (Nat.cast_add _ _)
  simpa only [f, Finset.expect_sub_distrib, Fintype.expect_const] using traceNorm_expect_le f hi

end TNLean.PEPS.Approximation.Projection
