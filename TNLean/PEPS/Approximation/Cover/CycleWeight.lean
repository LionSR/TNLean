/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.CutOverlap
public import QICLean.Analysis.Order.DensityMatrix
import QICLean.Algebra.Matrix.MatrixCyclicTracePower

/-!
# From fidelity to a cyclic join

Suppose a product input has large overlap after applying a preparation
map. Pull the target back through the map. Cycling the first register
among `k` copies gives the trace of the `k`th power of its reduction.
The product overlap bounds that trace from below without dividing by
the dimension of either side.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {φ w : EuclideanSpace ℂ (Config X)} {S : Finset V} {k : ℕ} [NeZero k]

/-- Cyclic contraction in the coordinates of the cut. -/
noncomputable def cycleOverlap (k : ℕ) [NeZero k] (S : Finset V)
    (w : EuclideanSpace ℂ (Config X)) :=
  ∑ a : Fin k → RegionConfig X S, ∑ b : Fin k → ComplConfig X S,
    ∏ j : Fin k, cutMatrix S w (a j) (b j) *
      star (cutMatrix S w (a (j + 1)) (b j))

theorem cycleOverlap_eq (k : ℕ) [NeZero k] (S : Finset V)
    (w : EuclideanSpace ℂ (Config X)) :
    cycleOverlap k S w = trace (regionState w S ^ k) := by
  rw [regionState_eq_cutMatrix_mul_conjTranspose, trace_pow_eq_sum_cyclic_product]
  simp only [cycleOverlap, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.prod_sum]

omit [∀ i, DecidableEq (X i)] in
/-- Large overlap with a product vector suffices for a positive
cyclic overlap on every number of copies, even for unnormalized w. -/
theorem cycleOverlap_lower (k : ℕ) [NeZero k] (hφ : ‖φ‖ = 1)
    (hprod : cutRank S φ.ofLp ≤ 1) :
    (‖⟪w, φ⟫_ℂ‖ ^ 2) ^ k ≤ (cycleOverlap k S w).re := by
  classical
  have hop : ‖⟪w, φ⟫_ℂ‖ ^ 2 ≤ ‖regionState w S‖ := by
    have h := sq_norm_inner_le_cutRank_mul S w φ
    rw [hφ, one_pow, mul_one] at h
    have h₀ : (cutRank S φ.ofLp : ℝ) ≤ 1 := by exact_mod_cast hprod
    refine (h.trans (mul_le_of_le_one_left (sq_nonneg _) h₀)).trans_eq ?_
    rw [regionState_eq_cutMatrix_mul_conjTranspose, ← l2_opNorm_conjTranspose
      (cutMatrix S w.ofLp), sq, ← l2_opNorm_conjTranspose_mul_self,
      conjTranspose_conjTranspose]
  have hp : (regionState w S).PosSemidef := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose]
    exact posSemidef_self_mul_conjTranspose _
  refine (pow_le_pow_left₀ (sq_nonneg _) hop k).trans ?_
  rw [cycleOverlap_eq, ← CFC.norm_pow ℝ _ _ (NeZero.ne k) hp.isHermitian.isSelfAdjoint]
  exact (hp.pow k).l2_opNorm_le_trace_re

/-- The map can include auxiliary systems at both input and output.
An overlap `exp(-D)` gives the lower bound `exp(-kD)`. -/
theorem cycleOverlap_of_preparation {Y : Type*} [Fintype Y] [DecidableEq Y]
    (k : ℕ) [NeZero k] (U : Matrix Y (Config X) ℂ)
    {ψ : EuclideanSpace ℂ Y} (hφ : ‖φ‖ = 1) (hprod : cutRank S φ.ofLp ≤ 1)
    {D : ℝ} (h : Real.exp (-D) ≤ ‖⟪ψ, toEuclideanLin U φ⟫_ℂ‖ ^ 2) :
    Real.exp (-(k : ℝ) * D) ≤ (cycleOverlap k S (toEuclideanLin Uᴴ ψ)).re := by
  rw [neg_mul, ← mul_neg, Real.exp_natCast_mul]
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint] at h
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h k).trans (cycleOverlap_lower k hφ hprod)

end TNLean.PEPS.TorusCover
