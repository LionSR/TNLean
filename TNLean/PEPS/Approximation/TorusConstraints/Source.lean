/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Probe
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Action on the reference ground line

The full filter kills the reference vector after centering. Replacing
its generator only costs the operator-norm error of the two filters.
No local spectral gap is used.
-/

@[expose] public section

open Matrix ManyBody SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

variable {Ω : EuclideanSpace ℂ ι}

/-- The source is a ground state for `H`. The local generator `K`
does not have to share any eigenvectors with `H`. -/
theorem source_action (hδ : 0 < δ) (hH : H.IsHermitian) (hu : ‖Ω‖ = 1)
    (hg : IsGapped H E δ) (hl : groundSpace H E = ℂ ∙ Ω)
    (he : star (WithLp.ofLp Ω) ⬝ᵥ (A *ᵥ WithLp.ofLp Ω) = (e : ℂ))
    (hd : ‖filterIntegral 1 δ H A - filterIntegral 1 δ K A‖ ≤ ε) :
    ‖toEuclideanLin (probe δ J e K A) Ω‖ ≤ ε / positiveNormalization 1 δ J := by
  have hz : toEuclideanLin (residual δ e H A) Ω = 0 := by
    have h := centeredFilter_mulVec_eq_zero le_rfl hδ le_rfl hH hu
      (mulVec_eq_of_groundSpace_eq_span hl)
      (IsGapped.posSemidef_sub_smul_one hH hu hg hl) A
    rw [centeredFilter, he] at h
    exact (WithLp.ofLp_injective 2) h
  rw [norm_probe, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (positiveNormalization_pos ..).le)
  rw [← sub_zero (toEuclideanLin _ _), ← hz, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_toEuclideanLin_apply_le _ _).trans ?_
  rwa [hu, mul_one, residual, residual, sub_sub_sub_cancel_right, norm_sub_rev]

end TNLean.PEPS.TorusConstraints
