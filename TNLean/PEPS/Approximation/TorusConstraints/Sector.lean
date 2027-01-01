/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Transfer
public import TNLean.PEPS.Approximation.TorusPreparation.Projection
import QICLean.Analysis.Exponential.AlmostInvariantProjection

/-!
# Ground projections with spectator registers

Only the physical tensor factor is projected. Even a highly
degenerate extended sector reads the same on all physical tests.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

open Function TorusSeams TorusCover TorusSweep

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {g : TorusVertex m n ↪ W} {z : Ket W q} {b t : ℕ}
  {hk : 0 < k} {hn : side k d ≤ n} {hm : side k d ≤ m} {μ η : ℝ}

variable {f : V ↪ W} {u : Ket V q}

theorem physical_projection (f : V ↪ W) (hu : ‖u‖ = 1) :
    IsStarProjection (TorusPreparation.test f u) :=
  ⟨TorusPreparation.test_sq f hu, TorusPreparation.test_star f u⟩

/-- Every physical state admits a unit extension in the projected sector. -/
theorem exists_extension [NeZero q] (f : V ↪ W) (hu : ‖u‖ = 1) :
    ∃ z : Ket W q, ‖z‖ = 1 ∧ readout f z = vecMulVec u.ofLp (star u.ofLp) := by
  let P := TorusPreparation.test f u
  have hn : P ≠ 0 := by
    intro hp
    have h₀ : vecMulVec u.ofLp (star u.ofLp) = 0 := by
      apply placeAlong_injective (X := Qudits W q) f
      rw [placeAlong_zero]
      exact hp
    have he := congrArg trace h₀
    simp at he
    simp [he] at hu
  obtain ⟨x, hx⟩ : ∃ x : Ket W q, toEuclideanLin P x ≠ 0 := by
    by_contra! h
    apply hn
    apply toEuclideanLin.injective
    ext1 y
    rw [h, map_zero, LinearMap.zero_apply]
  let y := toEuclideanLin P x
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hz : ‖(‖y‖ : ℂ)⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hy]
  refine ⟨_, hz, TorusPreparation.test_readout hz ?_⟩
  rw [map_smul]
  exact congrArg ((‖y‖ : ℂ)⁻¹ • ·) (by
    unfold y P
    rw [← toEuclideanLin_mul_apply, TorusPreparation.test_sq f hu])

omit [DecidableEq V] in
theorem represents {U : Finset W} (hr : readout f z = vecMulVec u.ofLp (star u.ofLp))
    (hs : U ⊆ Finset.univ.map f) : RepresentsOn U (TorusPreparation.test f u) z 0 := by
  classical
  intro O hO _
  obtain ⟨M, rfl⟩ := exists_eq_placeAlong_of_mem_supportedOperators f
    (supportedOperators_mono hs hO)
  have hv := readout_test f z M
  rw [hr, trace_vecMulVec_star_mul] at hv
  rw [TorusPreparation.test_sandwich f u, amplitude_apply, ← hv]
  exact le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr rfl))

/-- The labelled marginal on any subwindow is the original marginal. -/
theorem marginal_extension {B : Type} [Fintype B]
    (hr : readout f z = vecMulVec u.ofLp (star u.ofLp)) (a : B ↪ V) :
    marginal (a.trans f) z = marginal a u := by
  classical
  refine Matrix.ext_iff_trace_mul_right.mpr fun M ↦ ?_
  have hv := readout_test f z (placeAlong (X := Qudits V q) a M)
  rw [hr, trace_vecMulVec_star_mul, placeAlong_placeAlong] at hv
  rw [trace_marginal_mul, trace_marginal_mul]
  exact hv.symm

end TNLean.PEPS.TorusConstraints
