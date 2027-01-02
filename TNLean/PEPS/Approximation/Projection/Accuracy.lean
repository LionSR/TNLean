/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Target
public import TNLean.PEPS.Approximation.Projection.Transfer
public import TNLean.PEPS.Approximation.Projection.PowerScale

/-!
# From a finite-volume comparison to the requested error

Only the chosen even sample needs a rate. The full limit is used
separately when assessing the distance from the torus tensor to the
moving target.
-/

@[expose] public section

open TNLean.PEPS.Approximation.Periodic
open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Projection

variable {W : Type} [Fintype W] [DecidableEq W] {q r : ℕ} {C c B α : ℝ}
  {w : W ↪ Point r} {Ω : Family q} {ρ : Density W q}

/-- Accuracy conversion with the constants of the finite comparison visible. -/
theorem polynomial_of_comparison (hC : 0 < C) (hc : 0 < c)
    (hcomp : ∀ᶠ m in atTop, ∃ a : Entry (bond W q r m C c) q, ∃ τ, a.Realizes w τ ∧
      traceNorm (τ - evenState w Ω m) ≤ (8 * (r : ℝ) + 14) / m)
    (hl : HasLocalLimit w Ω ρ) (hB : 0 ≤ B) (hα : 0 < α)
    (hrate : EvenRate w Ω ρ B α) :
    PolynomialAt w Ω ((c + 2) / min α 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomp.and
    ((eventually_gt_atTop r).and hrate))
  have hrec : 0 < records W q := Nat.succ_pos _
  obtain ⟨M, hM, hscale⟩ := polynomial_scale
    (show 0 < 8 * (r : ℝ) + 14 by positivity) hB
    (show 0 < 16 * (records W q : ℝ) * (C + 1) by positivity)
    (show 0 < c + 2 by positivity) hα N
  refine ⟨M, hM, fun ε hε h1 ↦ ?_⟩
  obtain ⟨m, hm, he, hd⟩ := hscale ε hε h1
  obtain ⟨⟨a, τ, ha, ht⟩, hr, hdist⟩ := hN m hm
  exact ⟨_, bond_pos, (bond_le hC hc hr).trans hd, a, ha.approximates hl
    ((traceNorm_sub_le τ (evenState w Ω m) ρ).trans ((add_le_add ht hdist).trans he))⟩

end TNLean.PEPS.Approximation.Projection
