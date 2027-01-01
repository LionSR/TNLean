/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Finite
public import TNLean.PEPS.Approximation.Projection.Accuracy

/-!
# Polynomial local approximation from even samples

For one fixed finite-range interaction use one tensor on all large
tori, at the original site dimension. Full convergence and an even
power rate are separate hypotheses. The finite comparison itself
requires neither.
-/

@[expose] public section

open TNLean.PEPS.Approximation.Periodic
open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Projection

open scoped Matrix.Norms.L2Operator

variable {W : Type} [Fintype W] [DecidableEq W] {k q r : ℕ} {J Δ : ℝ}
  {h : Density (Point k) q} {Ω : Family q}

/-- A mesh of finite comparison tensors indexed by the sample side alone. -/
theorem GappedFamily.even_comparison (hg : GappedFamily h Δ Ω)
    (hq : 2 ≤ q) (hk : 0 < k) (hh : h.IsHermitian)
    (hJ : 0 < J) (hn : ‖h‖ ≤ J) (hΔ : 0 < Δ)
    (w : W ↪ Point r) (hr : 0 < r) :
    ∀ᶠ m in atTop,
      ∃ a : Entry (bond W q r m (prefactor q k J Δ) (exponent q k J Δ)) q, ∃ τ,
        a.Realizes w τ ∧ traceNorm (τ - evenState w Ω m) ≤ (8 * (r : ℝ) + 14) / m := by
  filter_upwards [hg.even_sample w, eventually_gt_atTop r, eventually_ge_atTop k,
    eventually_ge_atTop (records W q)] with m hs hm hkm hrec
  let : NeZero m := ⟨by omega⟩
  obtain ⟨ψ, hp, he⟩ := hs (by infer_instance) (by omega) (by omega)
  have hroom : records W q ≤ q ^ m :=
    hrec.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq _))
  rw [← he]
  exact hp.finite_comparison hq hk hh hJ hn hΔ w hr hm hroom

/-- A full-sequence conclusion under a full limit and an even power rate.
The bond exponent is the open exponent plus two, divided by `min α 1`. -/
theorem GappedFamily.polynomial (hg : GappedFamily h Δ Ω)
    (hq : 2 ≤ q) (hk : 0 < k) (hh : h.IsHermitian)
    (hJ : 0 < J) (hn : ‖h‖ ≤ J) (hΔ : 0 < Δ)
    (w : W ↪ Point r) (hr : 0 < r) {ρ : Density W q}
    (hl : Tendsto (observation w Ω (fun _ ↦ 0)) atTop (𝓝 ρ))
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hrate : EvenRate w Ω ρ B α) :
    PolynomialAt w Ω ((exponent q k J Δ + 2) / min α 1) :=
  polynomial_of_comparison (C := prefactor q k J Δ) (c := exponent q k J Δ)
    (rangePEPSBondPrefactor_pos _ _ _ _) (rangePEPSBondExponent_pos _ _ _ _)
    (hg.even_comparison hq hk hh hJ hn hΔ w hr) (hg.local_limit hl) hB hα hrate

end TNLean.PEPS.Approximation.Projection
