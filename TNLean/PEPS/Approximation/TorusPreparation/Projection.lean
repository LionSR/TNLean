/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Dilation
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Selecting the physical target without discarding the environment

Project onto the target on the labelled spins and normalize.
The resulting global vector has exactly the target density there.
Its squared overlap with the circuit output is the success probability.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

variable {u : EuclideanSpace ℂ (V → Fin q)} {a : ℝ}

/-- Projection on the physical spins with identity on all other sites. -/
noncomputable def test (f : V ↪ W) (u : EuclideanSpace ℂ (V → Fin q)) :=
  placeAlong (X := Qudits W q) f (vecMulVec u.ofLp (star u.ofLp))

omit [DecidableEq V] in
theorem test_star (f : V ↪ W) (u : EuclideanSpace ℂ (V → Fin q)) :
    (test f u)ᴴ = test f u := by
  rw [test, ← placeAlong_conjTranspose, conjTranspose_vecMulVec, star_star]

theorem test_sandwich (f : V ↪ W) (u : EuclideanSpace ℂ (V → Fin q))
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) :
    test f u * placeAlong (X := Qudits W q) f M * test f u =
      ⟪u, toEuclideanLin M u⟫_ℂ • test f u := by
  rw [test, ← placeAlong_mul, ← placeAlong_mul, ← placeAlong_smul, Matrix.mul_assoc,
    mul_vecMulVec, vecMulVec_mul_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rw [vecMulVec_smul]
  rfl

theorem test_sq (f : V ↪ W) (hu : ‖u‖ = 1) : test f u * test f u = test f u := by
  simpa [inner_self_eq_norm_sq_to_K, hu] using test_sandwich f u 1

theorem test_score (f : V ↪ W) (x : EuclideanSpace ℂ (W → Fin q)) (hu : ‖u‖ = 1) :
    ⟪u, toEuclideanLin (readout f x) u⟫_ℂ = ↑(‖toEuclideanLin (test f u) x‖ ^ 2 : ℝ) := by
  have he : trace (vecMulVec u.ofLp (star u.ofLp) * readout f x) =
      ⟪u, toEuclideanLin (readout f x) u⟫_ℂ := trace_vecMulVec_star_mul _ _
  rw [← he, trace_mul_comm, readout_test, Complex.ofReal_pow,
    ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
  change ⟪x, toEuclideanLin (test f u) x⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, test_star, ← toEuclideanLin_mul_apply, test_sq f hu]

omit [DecidableEq V] in
theorem test_readout (hx : ‖x‖ = 1) (he : toEuclideanLin (test f u) x = x) :
    readout f x = vecMulVec u.ofLp (star u.ofLp) := by
  classical
  refine ext_iff_trace_mul_right.mpr fun M ↦ ?_
  rw [readout_test, ← he]
  refine Eq.trans ?_ (trace_vecMulVec_star_mul u M).symm
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, test_star,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, test_sandwich,
    map_smul, LinearMap.smul_apply, he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [hx]
  rfl

/-- Select a unit vector with the exact target marginal. The
overlap is recorded by the projected vector identity as well,
since a later comparison can retain that projection as a spectator. -/
theorem select_target (hu : ‖u‖ = 1) (ha : 0 < a)
    (h : a ≤ (⟪u, toEuclideanLin (readout f x) u⟫_ℂ).re) :
    ∃ z : EuclideanSpace ℂ (W → Fin q), ‖z‖ = 1 ∧
      readout f z = vecMulVec u.ofLp (star u.ofLp) ∧ a ≤ ‖⟪z, x⟫_ℂ‖ ^ 2 ∧
      toEuclideanLin (test f u) x = (‖⟪z, x⟫_ℂ‖ : ℂ) • z := by
  let p := toEuclideanLin (test f u) x
  rw [test_score f x hu, Complex.ofReal_re] at h
  have hp : 0 < ‖p‖ := by
    change a ≤ ‖p‖ ^ 2 at h
    nlinarith [norm_nonneg p]
  let z := (↑‖p‖ : ℂ)⁻¹ • p
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_cancel₀ hp.ne']
  have he : toEuclideanLin (test f u) z = z := by
    unfold z p
    rw [map_smul, ← toEuclideanLin_mul_apply, test_sq f hu]
  have hy : p = (↑‖p‖ : ℂ) • z := by
    unfold z
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hp.ne' : (↑‖p‖ : ℂ) ≠ 0), one_smul]
  have hs : ⟪z, x⟫_ℂ = ↑‖p‖ := by
    have h₁ : ⟪z, x⟫_ℂ = ⟪z, p⟫_ℂ := by
      unfold p
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        test_star, he]
    rw [h₁]
    conv_lhs => rw [hy]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [hz]
  have hn : ‖⟪z, x⟫_ℂ‖ = ‖p‖ := by
    rw [hs, Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine ⟨z, hz, test_readout hz he, ?_, ?_⟩
  · rwa [hn]
  · rw [hn]
    exact hy

end TNLean.PEPS.TorusPreparation
