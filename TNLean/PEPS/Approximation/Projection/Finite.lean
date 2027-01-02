/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Ground
public import TNLean.PEPS.Approximation.Projection.Transfer
public import TNLean.PEPS.Approximation.RangePolynomialPEPSClosedConstant

/-!
# Polynomial bond against a single finite periodic ground state

The source is the actual side-`2*m` torus of a fixed translated
finite-range interaction. The approximating tensor lives at all
large sizes. This extends the nearest-neighbour comparison in
Titov, PC-12187, §§2–4, using the finite-range open-square theorem
and a recorded ensemble in place of a typical outcome.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

open scoped Matrix.Norms.L2Operator

/-- The constants of the open theorem at the parameters of the fold. -/
noncomputable def prefactor (q k : ℕ) (J Δ : ℝ) : ℝ :=
  rangePEPSBondPrefactor (q ^ 4) (4 * k) (4 * (k : ℝ) ^ 2 * J) Δ

noncomputable def exponent (q k : ℕ) (J Δ : ℝ) : ℝ :=
  rangePEPSBondExponent (q ^ 4) (4 * k) (4 * (k : ℝ) ^ 2 * J) Δ

variable {W : Type} [Fintype W] [DecidableEq W] {k q m r : ℕ} [NeZero m]
    {J Δ : ℝ} {h : Density (Point k) q} {hs : k ≤ 2 * m} {Ω : Ket (Site (2 * m)) q}

/-- A finite comparison without any hypothesis about the ground state at
other sizes. The error is measured against the entire specified marginal. -/
theorem Ground.finite_comparison (hg : Ground hs h Δ Ω)
    (hq : 2 ≤ q) (hk : 0 < k) (hh : h.IsHermitian)
    (hJ : 0 < J) (hn : ‖h‖ ≤ J) (hΔ : 0 < Δ)
    (w : W ↪ Point r) (hr : 0 < r) (hm : r < m) (hroom : records W q ≤ q ^ m) :
    ∃ a : Entry (bond W q r m (prefactor q k J Δ) (exponent q k J Δ)) q, ∃ τ,
      a.Realizes w τ ∧
      traceNorm (τ - marginal (Window.atSite w (by omega : r ≤ 2 * m) 0) Ω) ≤
        (8 * (r : ℝ) + 14) / m := by
  have hq' : 2 ≤ q ^ 4 := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_left hq _)
  have hJ' : 0 < 4 * (k : ℝ) ^ 2 * J := by positivity
  have hopen := rangePolynomialPEPSApproximation_explicit hq' (by omega : 1 ≤ 4 * k)
    hJ' hΔ m (by omega) _ (hg.fold hk hJ hh hn)
  exact transfer hq w hr hm hroom hg.1 hopen (fun x ↦ hg.homogeneous w _ x 0)

end TNLean.PEPS.Approximation.Projection
