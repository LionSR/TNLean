/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.Spectral.Filter.Gaussian.MatrixIntegral
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.ManyBody.Dynamics.WeightedCommutator

/-!
# Transferring a commutator to one local test

When the twist `D` is away from the test `U`, the commutator of
the two-Hamiltonian evolution against `U` costs only the propagation
of `U` under the original Hamiltonian. In particular, the size of
the buffer operator need not enter.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K H U D : Matrix ι ι ℂ}

theorem twist_commutator (hH : H.IsHermitian) (hK : K = D * H * Dᴴ)
    (hD : D ∈ unitaryGroup ι ℂ) (hd : Commute U D) (W : Matrix ι ι ℂ) (t : ℝ) :
    let A := hermitianUnitaryPath K t * W * hermitianUnitaryPath H (-t)
    ‖A * U - U * A‖ =
      ‖heisenbergEvolution H (-t) U * (Dᴴ * W) - Dᴴ * W * heisenbergEvolution H (-t) U‖ := by
  intro A
  have h : K * D = D * H := by
    rw [hK, mul_assoc _ Dᴴ, show Dᴴ * D = 1 from mem_unitaryGroup_iff'.mp hD, mul_one]
  have ha : A = D * heisenbergEvolution H t (Dᴴ * W) := by
    unfold A heisenbergEvolution
    rw [← mul_assoc D, ← mul_assoc D, ← hermitianUnitaryPath_mul_of_intertwine h,
      mul_assoc _ D, ← mul_assoc D Dᴴ, show D * Dᴴ = 1 from mem_unitaryGroup_iff.mp hD, one_mul]
  rw [ha, ← mul_assoc U, hd.eq, mul_assoc D _ U, mul_assoc D U, ← mul_sub,
    CStarRing.norm_mem_unitary_mul _ hD, norm_commutator_heisenbergEvolution_neg hH]

open GaussianFilter MeasureTheory ProbabilityTheory
open scoped NNReal

theorem filter_commutator (hK : K.IsHermitian) (hH : H.IsHermitian)
    (η : ℝ≥0) (T : ℝ) (W : Matrix ι ι ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ t : ℝ, |t| ≤ T →
      let A := hermitianUnitaryPath K t * W * hermitianUnitaryPath H (-t)
      ‖A * U - U * A‖ ≤ b) :
    let M := gaussianIntertwinerTruncated η T K H W
    ‖M * U - U * M‖ ≤ b := by
  have h := integrable_intertwinerIntegrand_restrict η T hK hH W
  dsimp only [gaussianIntertwinerTruncated]
  rw [← integral_mul_const_of_integrable h, ← integral_const_mul_of_integrable h,
    ← integral_sub (h.mul_const U) (h.const_mul U)]
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (fun t ht ↦ hc t (abs_le.mpr ht))).trans (mul_le_of_le_one_right hb measureReal_le_one)

end TNLean.PEPS.Approximation.Tips
