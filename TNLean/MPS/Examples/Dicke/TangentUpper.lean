/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.Clock
public import TNLean.MPS.Tensor.TangentSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Algebra.Matrix.MatrixReindex
import TNLean.MPS.Tensor.Words.Basic

/-!
# Periodic representations of MPS tangent vectors

An auxiliary W tensor selects exactly one insertion of the tangent direction.
The bond cost multiplies by the bond dimension of the background, independently of
the local physical dimension. No injectivity assumption is needed.
-/

@[expose] public section

noncomputable section

open MPTensor
open scoped Kronecker

namespace MPSTensor

variable {d D R N : ℕ}

/-- Couple an auxiliary binary tensor to the choice between a background tensor and
an insertion. A W state on the auxiliary ring picks the sum over single insertions. -/
def insertionTensor (W : MPSTensor 2 R) (A B : MPSTensor d D) : MPSTensor d (R * D) :=
  fun i ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv (W 0 ⊗ₖ A i + W 1 ⊗ₖ B i)

private lemma trace_insertion (W : MPSTensor 2 R) (A B : MPSTensor d D) (w : List (Fin d))
    (M : Matrix (Fin R) (Fin R) ℂ) (X : Matrix (Fin D) (Fin D) ℂ) (a b : ℂ)
    (h : ∀ u : List (Fin 2), u.length = w.length →
      (M * Kraus.evalWord W u).trace =
        if u.count 1 = 0 then a else if u.count 1 = 1 then b else 0) :
    (M ⊗ₖ X * Kraus.evalWord (fun i ↦ W 0 ⊗ₖ A i + W 1 ⊗ₖ B i) w).trace =
      a * (X * Kraus.evalWord A w).trace + b * (X * wordDerivative A B w).trace := by
  induction w generalizing M X a b with
  | nil =>
    have ht : M.trace = a := by simpa using h [] rfl
    simp [wordDerivative, Matrix.trace_kronecker, ht]
  | cons i w ih =>
    have hz (u : List (Fin 2)) (hu : u.length = w.length) :
        (M * W 0 * Kraus.evalWord W u).trace =
          if u.count 1 = 0 then a else if u.count 1 = 1 then b else 0 := by
      simpa [List.count_cons, mul_assoc] using h (0 :: u) (by simp [hu])
    have ho (u : List (Fin 2)) (hu : u.length = w.length) :
        (M * W 1 * Kraus.evalWord W u).trace =
          if u.count 1 = 0 then b else if u.count 1 = 1 then 0 else 0 := by
      simpa [mul_assoc] using h (1 :: u) (by simp [hu])
    rw [Kraus.evalWord_cons, ← mul_assoc, mul_add, add_mul, Matrix.trace_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ih _ _ a b hz, ih _ _ b 0 ho, wordDerivative, Kraus.evalWord_cons, mul_add X,
      Matrix.trace_add, mul_assoc, mul_assoc, mul_assoc]
    ring

/-- A single-tensor, periodic representation of the homogeneous tangent vector at
the original length. The auxiliary tensor need work only at this one length. -/
theorem mpv_insertionTensor {W : MPSTensor 2 R} (h : IsPeriodicWState W N)
    (A B : MPSTensor d D) (σ : Cfg d N) :
    mpv (insertionTensor W A B) σ = tangentMap A N B σ := by
  unfold insertionTensor
  rw [mpv_eq, coeff_eq, evalWord_reindex, Matrix.trace_reindex, tangentMap_apply]
  have ht := trace_insertion W A B (List.ofFn σ) 1 1 0 1 (by
    intro u hu
    rw [List.length_ofFn] at hu
    subst N
    have hw := h u.get
    rw [mpv_eq, coeff_eq, wIndicator_apply, List.ofFn_get] at hw
    rw [one_mul, hw]
    split_ifs <;> first | rfl | omega)
  simpa only [Matrix.one_kronecker_one, one_mul, zero_mul, zero_add] using ht

/-- Every tangent vector of bond-\(D\) periodic MPS has an exact homogeneous periodic
representation with bond dimension at most \(6D\lfloor\sqrt N\rfloor\). -/
theorem exists_mpv_eq_tangentMap (A B : MPSTensor d D) (hN : 0 < N) :
    ∃ R ≤ 6 * N.sqrt * D, ∃ T : MPSTensor d R, ∀ σ : Cfg d N, mpv T σ = tangentMap A N B σ := by
  obtain ⟨R, hR, c, hc⟩ := exists_isPeriodicWState_lt_six_mul_sqrt hN
  exact ⟨R * D, Nat.mul_le_mul_right _ hR.le, insertionTensor c.tensor A B,
    mpv_insertionTensor hc A B⟩


private lemma derivative_boundary (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ)
    (f : List (Fin d) → ℂ) (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (he : ∀ w : List (Fin d), w.length = N → (C * Kraus.evalWord A w).trace = f w)
    (w x : List (Fin d)) (hw : x.length + w.length = N) :
    (Kraus.evalWord A x * wordDerivative A (fun i ↦ C * A i) w).trace =
      (w.length : ℂ) * f (x ++ w) := by
  induction w generalizing x with
  | nil => simp [wordDerivative]
  | cons i w ih =>
    have h₁ := he ((i :: w) ++ x) (by rw [List.length_append, Nat.add_comm, hw])
    rw [Kraus.evalWord_append, Kraus.evalWord_cons, hc] at h₁
    have h₂ := ih (x ++ [i]) (by simp at hw ⊢; omega)
    simp only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, mul_one,
      List.append_assoc, List.singleton_append] at h₂
    rw [wordDerivative, mul_add, Matrix.trace_add, Matrix.trace_mul_comm (Kraus.evalWord A x),
      mul_assoc C, mul_assoc C, h₁, ← mul_assoc _ (A i), h₂, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Remove a free boundary from uniform matrices using a single W state.
The boundary contraction has to be cyclic only at the prescribed length.
Values of the cyclic function at other lengths play no role. -/
theorem exists_mpv_eq_cyclic_boundary {W : MPSTensor 2 R} (hW : IsPeriodicWState W N)
    (hN : 0 < N) (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ)
    (f : List (Fin d) → ℂ) (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (he : ∀ w : List (Fin d), w.length = N → (C * Kraus.evalWord A w).trace = f w) :
    ∃ T : MPSTensor d (R * D), ∀ σ : Cfg d N, mpv T σ = f (List.ofFn σ) := by
  let B : MPSTensor d D := fun i ↦ C * A i
  refine ⟨insertionTensor W A ((N : ℂ)⁻¹ • B), fun σ ↦ ?_⟩
  have ht := derivative_boundary A C f hc he (List.ofFn σ) [] (by simp)
  rw [Kraus.evalWord_nil, one_mul, List.nil_append, List.length_ofFn] at ht
  rw [mpv_insertionTensor hW, map_smul, Pi.smul_apply, smul_eq_mul, tangentMap_apply, ht,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

end MPSTensor
