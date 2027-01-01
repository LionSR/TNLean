/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Compression
public import TNLean.PEPS.Approximation.TorusSwap.Flat
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Pulling the doubled marginal back to the spins

The sites in the register description are labelled by physical
spins. A swap of these sites acts as the corresponding swap of
the original spins, on every observable on both copies together.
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

omit [DecidableEq V] in
theorem joint_fix (hf : toEuclideanLin (test f u) z = z) :
    toEuclideanLin (test (both f) (copies (Fin 2) u)) (copies (Fin 2) z) =
      copies (Fin 2) z := by
  rw [← joint, toEuclideanLin_mul_apply, slot_fix _ hf, slot_fix _ hf]

theorem physical_value (hz : ‖z‖ = 1) (hf : toEuclideanLin (test f u) z = z)
    (O : Density V q) : amplitude z z (placeAlong (X := Qudits W q) f O) = amplitude u u O := by
  have he := readout_test f z O
  rw [test_readout hz hf, trace_vecMulVec_star_mul] at he
  exact he.symm

/-- Conjugation of a physical observable commutes with placement in
a larger register. -/
theorem rotate_physical (f : V ↪ W) (Y : Finset V) (O : Density (Fin 2 × V) q) :
    let F := rotate q 2 (Y.map f)
    F * placeAlong (X := Qudits (Fin 2 × W) q) (both f) O * Fᴴ =
      placeAlong (X := Qudits (Fin 2 × W) q) (both f)
        (rotate q 2 Y * O * (rotate q 2 Y)ᴴ) := by
  intro F
  let π := Equiv.addRight (1 : Fin 2)
  have ha : (both f).trans (partialPerm π (Y.map f)).toEmbedding =
      (partialPerm π Y).toEmbedding.trans (both f) := by
    ext ⟨i, x⟩
    all_goals
      by_cases hx : x ∈ Y
      · simp [partialPerm, hx]
      · simp [partialPerm, hx]
  unfold F rotate
  rw [sitePermOp_mul_placeAlong_mul_conjTranspose, ha, ← placeAlong_placeAlong]
  congr 1
  rw [← placeAlong_refl (X := Qudits (Fin 2 × V) q) O,
    sitePermOp_mul_placeAlong_mul_conjTranspose, placeAlong_placeAlong]

theorem lifted_support {O : Density (Fin 2 × V) q}
    (hO : O ∈ supportedOperators (Qudits (Fin 2 × V) q) (across (Fin 2) U)) (f : V ↪ W) :
    placeAlong (X := Qudits (Fin 2 × W) q) (both f) O ∈
      supportedOperators (Qudits (Fin 2 × W) q) (across (Fin 2) (U.map f)) := by
  rw [← map_both]
  exact placeAlong_mem_supportedOperators_map _ hO

theorem conjugate_value (x : Ket V q) (M O : Density V q) :
    amplitude (toEuclideanLin M x) (toEuclideanLin M x) O =
      amplitude x x (Mᴴ * O * M) := by
  rw [amplitude_apply, amplitude_apply, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply]

/-- Convert agreement on the registers to agreement on the two
original copies, with the same error. -/
theorem FlatOn.agrees (h : FlatOn X (Y.map f) (U.map f)) (hs : Xᴴ = X)
    (hz : ‖z‖ = 1) (hf : toEuclideanLin (test f u) z = z) {δ : ℝ}
    (he : AgreesOn (across (Fin 2) (U.map f)) (X := Qudits (Fin 2 × W) q)
      (copies (Fin 2) z) (toEuclideanLin X (copies (Fin 2) z)) δ) :
    AgreesOn (across (Fin 2) U) (X := Qudits (Fin 2 × V) q) (copies (Fin 2) u)
      (toEuclideanLin (rotate q 2 Y) (copies (Fin 2) u)) δ := by
  intro M hM hm
  have ha := he _ (lifted_support hM f) ((norm_placeAlong_le _ _).trans hm)
  have hv := physical_value (copies_norm (Fin 2) hz) (joint_fix hf)
  have hc := h _ (lifted_support hM f)
  rw [hs] at hc
  rw [hv, conjugate_value, hs, hc, rotate_physical, hv, rotate_two] at ha
  rwa [conjugate_value, rotate_two]

end TNLean.PEPS.TorusSwap
