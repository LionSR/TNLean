/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.InteriorBound
public import QICLean.Analysis.TraceNorm.RectangularTraceNormContinuity

/-!
# Local limit with one tensor chosen before the side length

Index the large tori by `n + 3` so the four edges at a vertex are
distinct. A region can be translated differently at every size.
The comparison uses the limit of the full trace norms themselves.
-/

@[expose] public section

open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Periodic

abbrev Family (q : ℕ) := (n : ℕ) → Ket (Site (n + 3)) q
abbrev Anchors := (n : ℕ) → Site (n + 3)

variable {W : Type} {q r D : ℕ}

namespace Entry

/-- Sequence of vectors obtained from a single tensor. -/
noncomputable def raw (a : Entry D q) : Family q :=
  fun n ↦ @vector D q a (n + 3) inferInstance ⟨by omega⟩

noncomputable def states (a : Entry D q) : Family q :=
  fun n ↦ @normalized D q a (n + 3) inferInstance ⟨by omega⟩

theorem normalized_on {a : Entry D q} {n : ℕ} (h : a.raw n ≠ 0) :
    ‖a.states n‖ = 1 := by
  change ‖‖a.raw n‖⁻¹ • a.raw n‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

end Entry

variable [Fintype W]

/-- In the finitely many boxes too small for the embedding, set the
observation to zero. This convention drops out of every limit. -/
noncomputable def observation (w : W ↪ Point r) (Ω : Family q) (v : Anchors) (n : ℕ) :
    Density W q :=
  if h : r ≤ n + 3 then marginal (Window.atSite w h (v n)) (Ω n) else 0

/-- Convergence in the common label coordinates at every sequence of anchors. -/
def HasLocalLimit (w : W ↪ Point r) (Ω : Family q) (ρ : Density W q) : Prop :=
  ∀ v, Tendsto (observation w Ω v) atTop (𝓝 ρ)

/-- The tensor is nonzero eventually and its normalized pure states converge
locally to the specified matrix. -/
def Entry.Realizes (a : Entry D q) (w : W ↪ Point r) (ρ : Density W q) : Prop :=
  (∀ᶠ n in atTop, a.raw n ≠ 0) ∧ HasLocalLimit w a.states ρ

variable [DecidableEq W]

/-- One tensor tracks the finite targets. The limit of the full trace
distance exists and is bounded by the requested error. -/
def Entry.Approximates (a : Entry D q) (w : W ↪ Point r) (Ω : Family q) (ε : ℝ) : Prop :=
  (∀ᶠ n in atTop, a.raw n ≠ 0) ∧ ∃ δ ∈ Set.Icc 0 ε, ∀ v,
    Tendsto (fun n ↦ traceNorm (observation w a.states v n - observation w Ω v n)) atTop (𝓝 δ)

theorem Entry.Realizes.approximates {a : Entry D q} {w : W ↪ Point r}
    {ρ τ : Density W q} {Ω : Family q} {ε : ℝ}
    (ha : a.Realizes w τ) (hΩ : HasLocalLimit w Ω ρ) (he : traceNorm (τ - ρ) ≤ ε) :
    a.Approximates w Ω ε :=
  ⟨ha.1, _, ⟨traceNorm_nonneg _, he⟩,
    fun v ↦ (continuous_traceNorm.tendsto _).comp ((ha.2 v).sub (hΩ v))⟩

theorem HasLocalLimit.traceNorm_eq_one {w : W ↪ Point r} {Ω : Family q}
    {ρ : Density W q} (hΩ : HasLocalLimit w Ω ρ) (hu : ∀ᶠ n in atTop, ‖Ω n‖ = 1) :
    traceNorm ρ = 1 := by
  have he := (continuous_traceNorm.tendsto _).comp (hΩ (fun _ ↦ (0, 0)))
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop r, hu] with n hn he
  simp only [Function.comp_apply, observation, dite_eq_left (by omega : r ≤ n + 3)]
  exact (traceNorm_marginal _ he).symm

end TNLean.PEPS.Approximation.Periodic
