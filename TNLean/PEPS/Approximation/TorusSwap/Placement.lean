/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Physical
public import TNLean.PEPS.Approximation.TorusSwap.Reflection
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Placing one set of local tests inside a larger register

The energy of any physical-sector vector is its weight times
the original energy. The commutation graph can only lose edges.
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

variable {X : Density (Fin 2 × W) q} {Y U : Finset V}

open TorusSweep
open scoped MatrixOrder ComplexOrder

variable {ι : Type} {H : ι → Density V q} {L R : Finset ι}
  {η ρ α : ℝ} {d t : ℕ} {D : Finset V}

/-- The same tests read on one physical subset of a larger register. -/
noncomputable def read (f : V ↪ W) (H : ι → Density V q) (i : ι) :=
  placeAlong (X := Qudits W q) f (H i)

omit [DecidableEq V] in
theorem read_effects (h₀ : ∀ i, 0 ≤ H i) (h₁ : ∀ i, H i ≤ 1) (f : V ↪ W) :
    Effects (actions (read f H)) := by
  apply effects_of_matrices
  · intro i
    simpa only [read, placeAlong_zero] using
      placeAlong_le_placeAlong (X := Qudits W q) f (h₀ i)
  · intro i
    simpa only [read, placeAlong_one] using
      placeAlong_le_placeAlong (X := Qudits W q) f (h₁ i)

theorem read_commutes {i j : ι} (h : Commute (actions H i) (actions H j)) (f : V ↪ W) :
    Commute (actions (read f H) i) (actions (read f H) j) := by
  have he : H i * H j = H j * H i := by
    apply (toEuclideanCLM (𝕜 := ℂ)).injective
    rw [map_mul, map_mul]
    exact h.eq
  have hc : Commute (read f H i) (read f H j) := by
    rw [commute_iff_eq, read, read, ← placeAlong_mul, ← placeAlong_mul, he]
  exact hc.map (toEuclideanCLM (𝕜 := ℂ))

theorem read_degree (hd : Degree (actions H) d) (f : V ↪ W) :
    Degree (actions (read f H)) d := by
  intro i
  obtain ⟨s, hs, hc⟩ := hd i
  exact ⟨s, hs, fun j hne hj ↦ read_commutes (hc j hne hj) f⟩

theorem sector_value (f : V ↪ W) (hu : ‖u‖ = 1) (x : Ket W q) (M : Density V q) :
    let y := toEuclideanLin (test f u) x
    amplitude y y (placeAlong (X := Qudits W q) f M) = amplitude u u M * (‖y‖ : ℂ) ^ 2 := by
  intro y
  have hp : ⟪x, y⟫_ℂ = (‖y‖ : ℂ) ^ 2 := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    unfold y
    symm
    rw [← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, test_star, ← toEuclideanLin_mul_apply,
      test_sq _ hu]
  unfold y
  rw [amplitude_apply, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, test_star,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, test_sandwich,
    map_smul, LinearMap.smul_apply, inner_smul_right, hp]
  rfl

/-- The full sector is quiet as soon as the physical ket is. -/
theorem read_quiet [Fintype ι] (f : V ↪ W) (hu : ‖u‖ = 1) (hη : 0 ≤ η)
    (he : budget (actions H) Finset.univ u ≤ η) :
    Quiet (actions (read f H)) (toEuclideanCLM (𝕜 := ℂ) (test f u)) η := by
  intro x hx
  have hp := (TorusConstraints.physical_projection f hu).map (toEuclideanCLM (𝕜 := ℂ))
  have hn : ‖toEuclideanLin (test f u) x‖ ≤ 1 :=
    (ContinuousLinearMap.IsStarProjection.norm_apply_le hp x).trans hx
  rw [budget_amplitude] at he
  change budget (actions (read f H)) Finset.univ (toEuclideanLin (test f u) x) ≤ _
  rw [budget_amplitude]
  unfold read
  rw [← placeAlong_sum, sector_value f hu, ← Complex.ofReal_pow, mul_comm,
    Complex.re_ofReal_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (mul_le_of_le_one_right hη (pow_le_one₀ (norm_nonneg _) hn))

end TNLean.PEPS.TorusSwap
