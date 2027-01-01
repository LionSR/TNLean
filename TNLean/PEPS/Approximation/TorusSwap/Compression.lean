/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Copies
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Physical observables compress to their expectation

Keep the environment. The sector projection is the identity there,
so scalar compression requires that the observable really acts on the
physical sites. The result applies to arbitrary joint observables.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams
open Function ManyBody.GlobalMarkov

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {u : Ket V q} {z : Ket W q} {f : V ↪ W} {A B C S T : Finset V}

theorem readout_fix (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (he : readout f z = vecMulVec u.ofLp (star u.ofLp)) :
    toEuclideanLin (test f u) z = z := by
  have hs := readout_test f z (vecMulVec u.ofLp (star u.ofLp))
  rw [he, trace_vecMulVec_star_mul] at hs
  have hu' : toEuclideanLin (vecMulVec u.ofLp (star u.ofLp)) u = u := by
    apply WithLp.ofLp_injective
    change vecMulVec u.ofLp (star u.ofLp) *ᵥ u.ofLp = _
    rw [vecMulVec_mulVec, EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hu,
      MulOpposite.op_one, one_smul]
  change ⟪u, toEuclideanLin (vecMulVec u.ofLp (star u.ofLp)) u⟫_ℂ =
    ⟪z, toEuclideanLin (test f u) z⟫_ℂ at hs
  rw [hu', inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow] at hs
  change (1 : ℂ) =
    ⟪z, toEuclideanLin (test f u) z⟫_ℂ at hs
  have hp : ‖toEuclideanLin (test f u) z‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, test_star,
      ← toEuclideanLin_mul_apply, test_sq _ hu, ← hs, RCLike.one_re]
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), ← hs, RCLike.one_re, hz, hp]
  norm_num

omit [DecidableEq V] in
theorem compress {O : Density W q} (hz : ‖z‖ = 1)
    (hf : toEuclideanLin (test f u) z = z)
    (hO : O ∈ supportedOperators (Qudits W q) (Finset.univ.map f)) :
    toEuclideanLin (test f u) (toEuclideanLin O z) = ⟪z, toEuclideanLin O z⟫_ℂ • z := by
  classical
  obtain ⟨M, rfl⟩ := exists_eq_placeAlong_of_mem_supportedOperators f hO
  have he := readout_test f z M
  rw [test_readout hz hf, trace_vecMulVec_star_mul] at he
  rw [← he]
  have hx := congrArg (fun A ↦ toEuclideanLin A z) (test_sandwich f u M)
  simp only [toEuclideanLin_mul_apply, hf, map_smul, LinearMap.smul_apply] at hx
  exact hx

omit [DecidableEq V] in
/-- The two successive projections remove all physical information
other than the expectation, even for observables coupling the copies. -/
theorem joint_compress (hz : ‖z‖ = 1) (hf : toEuclideanLin (test f u) z = z)
    {O : Density (Fin 2 × W) q}
    (hO : O ∈ supportedOperators (Qudits (Fin 2 × W) q) (across (Fin 2) (S.map f))) :
    let x := copies (Fin 2) z
    toEuclideanLin (test (f.trans (slot (1 : Fin 2))) u)
      (toEuclideanLin (test (f.trans (slot (0 : Fin 2))) u) (toEuclideanLin O x)) =
      ⟪x, toEuclideanLin O x⟫_ℂ • x := by
  intro x
  rw [← toEuclideanLin_mul_apply, joint]
  refine compress (copies_norm _ hz) ?_ ?_
  · rw [← joint, toEuclideanLin_mul_apply, slot_fix _ hf, slot_fix _ hf]
  · rw [← map_both] at hO
    exact supportedOperators_mono (Finset.map_subset_map.mpr (Finset.subset_univ _)) hO

end TNLean.PEPS.TorusSwap
