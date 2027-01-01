/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.LocalLimit
public import TNLean.PEPS.Tensor.SquareLattice.Basic

/-!
# One tensor from a normalized native open PEPS

The tensor is chosen before both the torus size and the choice of
observed subset in the bounding box. Its bond depends only on the
side of the patch, the guard width and the open PEPS bond.

This implements a variant of the two-clock construction of
Titov, PC-12187, §4, for arXiv:1903.09439, §2.2, Question 9.
The guard and the penalty here give a finite-size estimate even
before passing to the limit. See docs/new-results/periodic-patch.md.
-/

@[expose] public section

open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Periodic

variable {m r q D : ℕ} {W : Type} [Fintype W] (hq : 2 ≤ q)

theorem Patch.realizes {α : Type} [Fintype α] (A : Patch m q α)
    {ψ : Ket (Point m) q} (he : A.value = ψ.ofLp) (hψ : ‖ψ‖ = 1) (w : W ↪ Point r) :
    (A.rule hq r).tensor.Realizes w (Window.limit hq w ψ) := by
  have hs : ∀ᶠ n : ℕ in atTop, ∀ v : Site (n + 3),
      (A.rule hq r).tensor.raw n ≠ 0 ∧
      (∀ hr : r ≤ n + 3, marginal (Window.atSite w hr v) ((A.rule hq r).tensor.states n) =
        Window.mean hq w ψ (n + 3)) := by
    filter_upwards [eventually_ge_atTop (period r m * period r m),
      eventually_ge_atTop ((period r m + 1) * Fintype.card W), eventually_ge_atTop r] with
        n h₁ h₂ h₃
    intro v
    have : Fact (2 < n + 3) := ⟨by omega⟩
    obtain ⟨hp, ht⟩ := Window.phase_average hq w ψ A he hψ
      (show r ≤ n + 3 by omega) v (by omega) (by omega)
    exact ⟨norm_pos_iff.mp hp, fun _ ↦ ht⟩
  refine ⟨hs.mono (fun n h ↦ (h (0, 0)).1), fun v ↦ (Window.tendsto_mean hq w ψ).congr' ?_⟩
  filter_upwards [hs, eventually_ge_atTop r] with n hn h
  rw [observation, dite_eq_left (by omega : r ≤ n + 3), (hn _).2]

/-- Clock padding costs a factor of exactly `(m+r+3)²` in the displayed bond.
For each guard width the same tensor handles every labelled subset. -/
theorem synthesize [NeZero D] (r : ℕ) (A : Tensor (squareLatticeGraph m m) q)
    (hD : ∀ e, A.bondDim e ≤ D) (hu : ‖pepsVector A‖ = 1) :
    ∃ a : Entry ((period r m + 1) ^ 2 * D) q,
      ∀ (W : Type) [Fintype W] (w : W ↪ Point r),
        a.Realizes w (Window.limit hq w (pepsVector A)) := by
  have hd : Rule.bond (period r m) (Fin D) = (period r m + 1) ^ 2 * D := by
    rw [Rule.bond_eq, Fintype.card_fin]
  rw [← hd]
  exact ⟨_, fun _ _ w ↦ (OpenBonds.patch A D).realizes hq (OpenBonds.value A hD) hu w⟩

include hq in
/-- Quantitative transfer from average interior accuracy to the entire
sequence of pure, single-site translation-invariant PEPS. -/
theorem synthesize_approximation [DecidableEq W] [NeZero D] (w : W ↪ Point r)
    (hr : 0 < r) (hm : r ≤ m) (A : Tensor (squareLatticeGraph m m) q)
    (hD : ∀ e, A.bondDim e ≤ D) (hu : ‖pepsVector A‖ = 1)
    {Ω : Family q} {ρ : Density W q} (hΩ : HasLocalLimit w Ω ρ) (hρ : traceNorm ρ = 1) :
    ∃ a : Entry ((period r m + 1) ^ 2 * D) q, a.Approximates w Ω
      (traceNorm (Window.interior w (pepsVector A) hm - ρ) + (8 * (r : ℝ) + 4) / m) := by
  obtain ⟨a, ha⟩ := synthesize hq r A hD hu
  exact ⟨a, (ha W w).approximates hΩ (Window.limit_error hq w _ hr hm hu ρ hρ)⟩

end TNLean.PEPS.Approximation.Periodic
