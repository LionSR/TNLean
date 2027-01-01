/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.MarginalComparison
public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.ManyBody.Thermal.MutualInformation
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Conditioning outside a test region

Apply a local contraction and keep its unnormalized output.
The change of a centered expectation is exactly a connected
correlation of the original state. This avoids dividing by a
success probability until the very last step.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

open TorusCover ManyBody.GlobalMarkov

theorem correlation (hy : ‖y‖ = 1) (hd : Disjoint J U)
    (ho : O ∈ supportedOperators X J) (hm : M ∈ supportedOperators X U)
    (h₁ : ‖O‖ ≤ 1) (h₂ : ‖M‖ ≤ 1) :
    ‖amplitude y y (O * M) - amplitude y y O * amplitude y y M‖ ≤
      Real.sqrt (2 * regionMutualInformation y J U) := by
  have he := norm_correlation_sq_le_stateMutualInformation
    (posSemidef_vecMulVec_self_star y.ofLp) (trace_vecMulVec_star_self hy) hd ho hm
  rw [trace_vecMulVec_star_mul, trace_vecMulVec_star_mul, trace_vecMulVec_star_mul] at he
  have hp := regionMutualInformation_nonneg X y hy J U hd
  refine Real.le_sqrt_of_sq_le (he.trans ?_)
  change 2 * ‖O‖ ^ 2 * ‖M‖ ^ 2 * regionMutualInformation y J U ≤ _
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h₂)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h₁))) hp

/-- Conditioning a pure state with a contraction away from the test
changes its centered expectation by at most the Pinsker error. -/
theorem condition (hy : ‖y‖ = 1) (hd : Disjoint J U)
    (ho : O ∈ supportedOperators X J) (hm : M ∈ supportedOperators X U)
    (h₁ : ‖O‖ ≤ 1) (h₂ : ‖M‖ ≤ 1) :
    let w := toEuclideanLin M y
    ‖amplitude w w (centered y O)‖ ≤ Real.sqrt (2 * regionMutualInformation y J U) := by
  have hm' : Mᴴ ∈ supportedOperators X U := star_mem hm
  have hn : ‖Mᴴ * M‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self, ← sq]
    exact pow_le_one₀ (norm_nonneg _) h₂
  have he := correlation hy hd ho (mul_mem hm' hm) h₁ hn
  have hc := commute_of_mem_supportedOperators_of_disjoint hm' ho hd.symm
  have hs (N : Matrix (Config X) (Config X) ℂ) :
      amplitude (toEuclideanLin M y) (toEuclideanLin M y) N = amplitude y y (Mᴴ * N * M) := by
    rw [amplitude_apply, amplitude_apply, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply]
  dsimp only
  rw [hs, centered, Matrix.mul_sub, Matrix.sub_mul, hc.eq, Matrix.mul_assoc O,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, map_sub, map_smul, smul_eq_mul]
  exact he

end TNLean.PEPS.TorusSweep
