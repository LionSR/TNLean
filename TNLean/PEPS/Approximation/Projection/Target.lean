/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Homogeneity
public import TNLean.PEPS.Approximation.Periodic.LocalLimit

/-!
# Quantifiers for the local approximation problem

The interaction and gap are fixed before the side length. A local
limit refers to all sizes. Only its rate at the even samples enters
the bond estimate. The approximating tensor is chosen before the
side length and before any moving choice of anchor.
-/

@[expose] public section

open TNLean.PEPS.Approximation.Periodic
open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Projection

variable {W : Type} [Fintype W] [DecidableEq W] {k q r : ℕ}

/-- At all sufficiently large sizes use the same local matrix and gap. -/
def GappedFamily (h : Density (Point k) q) (Δ : ℝ) (Ω : Family q) : Prop :=
  ∀ᶠ n in atTop, ∀ hs : k ≤ n + 3, Ground hs h Δ (Ω n)

/-- The observation at the origin of a torus of side `2*m` when `m ≥ 2`. -/
noncomputable def evenState (w : W ↪ Point r) (Ω : Family q) (m : ℕ) : Density W q :=
  observation w Ω (fun _ ↦ 0) (2 * m - 3)

/-- A power rate on the even subsequence, measured in full trace norm.
This definition on its own makes no assertion about odd sides. -/
def EvenRate (w : W ↪ Point r) (Ω : Family q) (ρ : Density W q) (B α : ℝ) : Prop :=
  ∀ᶠ m in atTop, traceNorm (evenState w Ω m - ρ) ≤ B / (m : ℝ) ^ α

/-- Polynomial bond at a fixed test and a fixed target family, with an
actual limit of the errors at every sequence of translated anchors. -/
def PolynomialAt (w : W ↪ Point r) (Ω : Family q) (s : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ M * (ε⁻¹) ^ s ∧
      ∃ a : Entry D q, a.Approximates w Ω ε

omit [DecidableEq W] in
/-- At the target a single fixed anchor suffices. -/
theorem GappedFamily.local_limit {h : Density (Point k) q} {Δ : ℝ} {Ω : Family q}
    (hg : GappedFamily h Δ Ω) {w : W ↪ Point r} {ρ : Density W q}
    (hl : Tendsto (observation w Ω (fun _ ↦ 0)) atTop (𝓝 ρ)) :
    HasLocalLimit w Ω ρ := by
  intro v
  apply hl.congr'
  filter_upwards [hg, eventually_ge_atTop k, eventually_ge_atTop r] with n hn hk hr
  simp only [observation, dite_eq_left (show r ≤ n + 3 by omega)]
  exact (hn (by omega)).homogeneous w _ _ _

omit [DecidableEq W] in
theorem GappedFamily.even_sample {h : Density (Point k) q} {Δ : ℝ} {Ω : Family q}
    (hg : GappedFamily h Δ Ω) (w : W ↪ Point r) :
    ∀ᶠ m in atTop, ∀ (_ : NeZero m) (hs : k ≤ 2 * m) (hr : r ≤ 2 * m),
      ∃ ψ : Ket (Site (2 * m)) q, Ground hs h Δ ψ ∧
        marginal (Window.atSite w hr 0) ψ = evenState w Ω m := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (N + 2)] with m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [Nat.add_comm 2]
  intro _ hs hr
  refine ⟨Ω (2 * j + 1), hN (2 * j + 1) (by omega) hs, ?_⟩
  unfold evenState observation
  rw [show 2 * (j + 2) - 3 = 2 * j + 1 by omega, dite_eq_left (show r ≤ 2 * j + 1 + 3 by omega)]

end TNLean.PEPS.Approximation.Projection
