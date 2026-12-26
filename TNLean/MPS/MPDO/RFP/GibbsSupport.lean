/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReferenceSupport
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Algebra.Hermitian.HermitianPartSum

/-!
# Support of a weighted Gibbs decomposition

The sum of the spectral projections with positive coefficient equals
the support of the state, even in the presence of a kernel.
See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 6.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Orthogonal sectors with nonzero weights in a decomposition of a
positive state by a commuting Gibbs operator exhaust its support. -/
theorem PosSemidef.supportProj_eq_sum_of_gibbs {ρ H : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) {P : ι → Matrix α α ℂ} {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (hp : ∀ i, IsOrthogonalProjection (P i))
    (ho : ∀ i j, i ≠ j → P i * P j = 0)
    (hH : ∀ i, Commute (P i) H) (he : ρ = exp (-H) * ∑ i, c i • P i) :
    hρ.supportProj = ∑ i, P i := by
  classical
  let S := ∑ i, P i
  have hs : S.IsHermitian := Matrix.isHermitian_sum _ fun i _ ↦ (hp i).1
  have hleft (i : ι) : ρ * P i = c i • (P i * exp (-H)) := by
    rw [he, Matrix.mul_assoc, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, (hp i).2, Matrix.mul_smul, (hH i).neg_right.exp_right.eq]
    · intro j _ hji
      rw [Matrix.smul_mul, ho _ _ hji, smul_zero]
    · simp
  have hfix : ρ * S = ρ := by
    calc
      _ = ∑ i, ρ * P i := Matrix.mul_sum _ _ _
      _ = exp (-H) * ∑ i, c i • P i := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hleft, (hH i).neg_right.exp_right.eq, Matrix.mul_smul]
      _ = ρ := he.symm
  have hfix' := congrArg Matrix.conjTranspose hfix
  rw [conjTranspose_mul, hs.eq, hρ.isHermitian.eq] at hfix'
  have hu : S * hρ.supportProj = hρ.supportProj := by
    obtain ⟨X, hx⟩ := hρ.exists_supportProj_eq_mul
    rw [hx, ← Matrix.mul_assoc, hfix']
  have hv : hρ.supportProj * S = S := by
    unfold S
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply (Matrix.isUnit_exp (-H)).mul_right_cancel
    apply smul_right_injective (Matrix α α ℂ) (hc i)
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← hleft, ← Matrix.mul_assoc,
      hρ.supportProj_mul_self]
  have hw := congrArg Matrix.conjTranspose hv
  rw [conjTranspose_mul, hs.eq, hρ.supportProj_isHermitian.eq, hu] at hw
  exact hw

end Matrix
