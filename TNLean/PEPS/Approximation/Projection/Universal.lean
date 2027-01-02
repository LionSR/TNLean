/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Sample
import Mathlib.Tactic.Linarith

/-!
# An explicit accuracy bound without a rate of convergence

The number of sites needed for the records grows linearly in the
test size. Neither gap parameters nor a sample size occur in the
bond. The side of the patch is of order the inverse error for a
fixed labelled test.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection


open Filter Topology

variable {q r m : ℕ} {W : Type} [Fintype W]

theorem enough_letters (hq : 2 ≤ q) (hm : 2 * Fintype.card W + 2 ≤ m) :
    records W q ≤ q ^ m := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < q) hm)
  rw [records, pow_add, two_mul, pow_add]
  have h2 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  have hp : 0 < q ^ Fintype.card W * q ^ Fintype.card W := by positivity
  exact le_trans (by omega) (Nat.mul_le_mul_left _ h2)

/-- A side sufficient both for records and for a boundary error of ε/2. -/
noncomputable def patchSide (r s : ℕ) (ε : ℝ) : ℕ :=
  max (max (r + 1) (2 * s + 2)) ⌈(8 * (r : ℝ) + 12) / (ε / 2)⌉₊

theorem patch_cost {s : ℕ} {ε : ℝ} (hε : 0 < ε) :
    let j := patchSide r s ε
    r < j ∧ 2 * s + 2 ≤ j ∧ (8 * (r : ℝ) + 12) / j ≤ ε / 2 := by
  intro j
  have hj : max (r + 1) (2 * s + 2) ≤ j := le_max_left ..
  have hm : r < j := (le_max_left _ _).trans hj
  refine ⟨hm, (le_max_right _ _).trans hj, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < j) : (0 : ℝ) < j),
    mul_comm (ε / 2), ← div_le_iff₀ (half_pos hε)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

variable [DecidableEq W] {w : W ↪ Point r} {ρ : Density W q} {Ω : Family q} {ε : ℝ}

/-- The bond is fixed by the requested accuracy before the sample is chosen.
Only the existence of arbitrarily large and accurate samples is required. -/
theorem universal (hq : 2 ≤ q) (hr : 0 < r) (hρ : traceNorm ρ = 1)
    (hs : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop, ‖Ω n‖ = 1 ∧ ∀ h : r ≤ n + 3,
      ∀ v, traceNorm (marginal (Window.atSite w h v) (Ω n) - ρ) ≤ δ)
    (hε : 0 < ε) :
    ∃ a : Entry (snakeBond q r (patchSide r (Fintype.card W) ε)) q,
      ∃ τ, a.Realizes w τ ∧ traceNorm (τ - ρ) ≤ ε := by
  let m := patchSide r (Fintype.card W) ε
  obtain ⟨hm, hrec, hc⟩ := patch_cost (r := r) (s := Fintype.card W) hε
  obtain ⟨n, ⟨hu, hv⟩, hn⟩ := ((hs _ (half_pos hε)).and_eventually
    (eventually_ge_atTop m)).exists
  change r < m at hm
  obtain ⟨a, τ, ha, ht⟩ := from_sample hq w hr hm (enough_letters hq hrec)
    (by omega : m - 1 ≤ n + 3) hu hρ (hv _)
  exact ⟨a, τ, ha, ht.trans ((add_le_add le_rfl hc).trans (add_halves ε).le)⟩

/-- A single tensor approximates the moving targets at a known bond even
when the full local limit has no prescribed modulus. -/
theorem of_limit (hq : 2 ≤ q) (hr : 0 < r) (hu : ∀ᶠ n in atTop, ‖Ω n‖ = 1)
    (hl : HasLocalLimit w Ω ρ) (hε : 0 < ε) :
    ∃ a : Entry (snakeBond q r (patchSide r (Fintype.card W) ε)) q, a.Approximates w Ω ε := by
  obtain ⟨a, τ, ha, ht⟩ := universal (w := w) (Ω := Ω) hq hr (hl.traceNorm_eq_one hu)
    (fun _ hd ↦ (hu.and (hl.uniform hd)).frequently) hε
  exact ⟨a, ha.approximates hl ht⟩

end TNLean.PEPS.Approximation.Projection
