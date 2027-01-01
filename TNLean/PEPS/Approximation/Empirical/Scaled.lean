/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Extract
public import TNLean.PEPS.Approximation.Empirical.Scale

/-!
# Accuracy from a surface entropy bound and inverse-area variances

One pure column passes every test. Only the patch side and inverse accuracy
enter the degree. The sample from which the patch was taken may be arbitrarily large.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {L : List (Matrix ι ι ℂ)} {H B V : ℝ} {m t : ℕ}

/-- The inverse-area regime. No commutativity is needed between different tests. -/
theorem Tests.scaled (h : Tests L (B / (m : ℝ) ^ 2)) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hH : 0 < H) (he : vonNeumannEntropy ρ hρ.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hV : 0 ≤ V)
    (hv : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ V / (m : ℝ) ^ 2)
    (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hb : 2 * L.length * B ≤ t)
    (hw : 8 * L.length * √V ≤ t) (hn : 16 * L.length ≤ t ^ 2) :
    ∃ z, let v := column (batch L (m * t ^ 2) * σ) z
         v ≠ 0 ∧ ∀ A ∈ L, ‖toEuclideanLin A v‖ ≤ 3 * ((2 * H + 1) / t) * ‖v‖ := by
  obtain ⟨hs, hd, ht'⟩ := scale (t := t) (m := m) (by exact_mod_cast ht)
    (by exact_mod_cast hm) (by positivity) hH hV hb hw (by exact_mod_cast hn)
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  apply h.extract (d := m * t ^ 2) hρ hu (by positivity) he hσ hv
  · push_cast
    exact hs
  · push_cast
    exact hd
  · push_cast
    exact ht'

end TNLean.PEPS.Approximation.Empirical
