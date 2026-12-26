/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.DoubleLayerContraction
import QICLean.Algebra.Matrix.RankOneSandwich
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Simple contractions with supplied fixed witnesses

This file transports the existential witnesses of an MPU-simple tensor to the
separately supplied rank-one projector from a normalized transfer power.

The result follows the insertion argument of arXiv:1703.09188: the
existential simple witnesses first show that every pair of double-layer letters
is unchanged by inserting a positive power of the normalized diagonal.  Only
then is that power replaced by the supplied rank-one matrix.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The normalized physical diagonal is the average of the diagonal letters.
Source: arXiv:1703.09188, equation `Erightleft`, lines 269--281. -/
theorem normalizedDiagonal_eq_smul_sum_diagonal
    (W : MPTensor (α × α) (Fin D)) :
    normalizedDiagonal W = ((Fintype.card α : ℂ)⁻¹) • ∑ q : α, W (q, q) := by
  simp only [normalizedDiagonal, contractPhysical, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Simplicity permits inserting the normalized diagonal between any two
double-layer letters. Source: arXiv:1703.09188, equations `simple1` and
`simple2`, lines 356--374 and 429--438. -/
theorem IsMPUSimple.letter_mul_normalizedDiagonal_mul_letter
    [Nonempty α] {W : MPTensor (α × α) (Fin D)} (hW : IsMPUSimple W)
    (i j k l : α) :
    doubleLayerTensor W (i, j) * normalizedDiagonal (doubleLayerTensor W) *
        doubleLayerTensor W (k, l) =
      doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) := by
  obtain ⟨a, b, h₁, h₂⟩ := hW
  let R := Matrix.vecMulVec b a
  have hsandwich (q : α) :
      R * doubleLayerTensor W (q, q) * R = R := by
    have h := Matrix.vecMulVec_mul_mul_vecMulVec_eq_trace_smul
      b a (doubleLayerTensor W (q, q))
    have htrace : Matrix.trace (doubleLayerTensor W (q, q) * R) = 1 := by
      change Matrix.trace (doubleLayerTensor W (q, q) * Matrix.vecMulVec b a) = 1
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      simpa using h₁ q q
    simpa only [R, htrace, one_smul] using h
  rw [normalizedDiagonal_eq_smul_sum_diagonal]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hterm (q : α) :
      doubleLayerTensor W (i, j) * doubleLayerTensor W (q, q) *
          doubleLayerTensor W (k, l) =
        doubleLayerTensor W (i, j) * R * doubleLayerTensor W (k, l) := by
    calc
      _ = (doubleLayerTensor W (i, j) * R * doubleLayerTensor W (q, q)) *
          doubleLayerTensor W (k, l) := by rw [← h₂ i j q q]
      _ = doubleLayerTensor W (i, j) * R *
          (doubleLayerTensor W (q, q) * R * doubleLayerTensor W (k, l)) := by
            rw [← h₂ q q k l]; simp [Matrix.mul_assoc]
      _ = doubleLayerTensor W (i, j) * (R * doubleLayerTensor W (q, q) * R) *
          doubleLayerTensor W (k, l) := by simp [Matrix.mul_assoc]
      _ = doubleLayerTensor W (i, j) * R * doubleLayerTensor W (k, l) := by rw [hsandwich]
  simp_rw [hterm]
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α))
  rw [Finset.sum_const, Finset.card_univ]
  ext x y
  simp only [Matrix.smul_apply]
  change (Fintype.card α : ℂ)⁻¹ * ((Fintype.card α : ℕ) •
    (doubleLayerTensor W (i, j) * R * doubleLayerTensor W (k, l)) x y) = _
  rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact congrArg (fun M ↦ M x y) (h₂ i j k l).symm

/-- Inserting the normalized diagonal between every pair of letters permits
inserting any positive power, hence any supplied rank-one value of that power.
The argument is purely algebraic; simplicity is one way to obtain the insertion
identity, but is not an assumption here.

Source: arXiv:1703.09188, equations `simple2` and `Erightleft`, lines 356--374
and 429--438. -/
theorem simple2_of_normalizedDiagonal_insertion
    {W : MPTensor (α × α) (Fin D)}
    (hinsert : ∀ i j k l : α,
      doubleLayerTensor W (i, j) * normalizedDiagonal (doubleLayerTensor W) *
        doubleLayerTensor W (k, l) =
          doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l))
    (ρ Φ : Fin (D * D) → ℂ) (J : ℕ) (hJ : 0 < J)
    (hpower : normalizedDiagonal (doubleLayerTensor W) ^ J =
      Matrix.vecMulVec ρ Φ) :
    ∀ i j k l : α,
      doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) =
        doubleLayerTensor W (i, j) * Matrix.vecMulVec ρ Φ *
          doubleLayerTensor W (k, l) := by
  intro i j k l
  let E := normalizedDiagonal (doubleLayerTensor W)
  have hE : E = ((Fintype.card α : ℂ)⁻¹) • ∑ q : α, doubleLayerTensor W (q, q) :=
    normalizedDiagonal_eq_smul_sum_diagonal (doubleLayerTensor W)
  have hleftIdem : doubleLayerTensor W (i, j) * E * E =
      doubleLayerTensor W (i, j) * E := by
    calc
      doubleLayerTensor W (i, j) * E * E =
          doubleLayerTensor W (i, j) * E *
            (((Fintype.card α : ℂ)⁻¹) • ∑ q : α, doubleLayerTensor W (q, q)) := by rw [hE]
      _ = ((Fintype.card α : ℂ)⁻¹) • ∑ q : α,
            doubleLayerTensor W (i, j) * E * doubleLayerTensor W (q, q) := by
              rw [Matrix.mul_smul, Finset.mul_sum]
      _ = ((Fintype.card α : ℂ)⁻¹) • ∑ q : α,
            doubleLayerTensor W (i, j) * doubleLayerTensor W (q, q) := by
              congr 1
              apply Finset.sum_congr rfl
              intro q _
              exact hinsert i j q q
      _ = doubleLayerTensor W (i, j) * E := by
              rw [hE, Matrix.mul_smul, Finset.mul_sum]
  have hleftPow : ∀ N : ℕ, 0 < N →
      doubleLayerTensor W (i, j) * E ^ N = doubleLayerTensor W (i, j) * E := by
    intro N hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, hleftIdem]
  calc
    doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) =
        doubleLayerTensor W (i, j) * E ^ J * doubleLayerTensor W (k, l) := by
          rw [hleftPow J hJ, hinsert i j k l]
    _ = doubleLayerTensor W (i, j) * Matrix.vecMulVec ρ Φ *
        doubleLayerTensor W (k, l) := by rw [hpower]

/-- If a simple tensor has a positive normalized-diagonal power equal to a
supplied rank-one matrix, then `simple2` holds with exactly those supplied
witnesses.

The proof inserts the normalized diagonal between two letters using the
existing existential `simple1` and `simple2` witnesses, iterates that insertion,
and only then substitutes the supplied transfer power.  No uniqueness of
rank-one witnesses is used.

Source: arXiv:1703.09188, equations `simple1`, `simple2`, and `Erightleft`,
lines 274--280, 356--374, and 429--438. -/
theorem IsMPUSimple.simple2_of_normalizedDiagonal_pow_eq_vecMulVec
    [Nonempty α] {W : MPTensor (α × α) (Fin D)} (hW : IsMPUSimple W)
    (ρ Φ : Fin (D * D) → ℂ) (J : ℕ) (hJ : 0 < J)
    (hpower : normalizedDiagonal (doubleLayerTensor W) ^ J =
      Matrix.vecMulVec ρ Φ) :
    ∀ i j k l : α,
      doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) =
        doubleLayerTensor W (i, j) * Matrix.vecMulVec ρ Φ *
          doubleLayerTensor W (k, l) :=
  simple2_of_normalizedDiagonal_insertion
    hW.letter_mul_normalizedDiagonal_mul_letter ρ Φ J hJ hpower

/-- The two-letter simplicity identity holds for the recorded canonical right
boundary `ρ` and identity left boundary, in that order in `Matrix.vecMulVec`.

Source: arXiv:1703.09188, equations `Erightleft` and `simple2`, lines 274--280
and 356--374. This is the canonical boundary alignment used in arXiv:2502.20257,
Corollary `cor:mpu` and Proposition `prop:MPUsplus`, lines 1013--1050 and
1164--1254. -/
theorem IsMPUCanonicalFormII.simple2_recorded_fixed_pair
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    ∀ i j k l : α,
      doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
        doubleLayerTensor U (i, j) * Matrix.vecMulVec
          (fun x : Fin (D * D) ↦ hU.ρ.vec (finProdFinEquiv.symm x))
          (fun x : Fin (D * D) ↦
            (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)) *
          doubleLayerTensor U (k, l) := by
  have := hU.nonempty_phys
  exact hsimple.simple2_of_normalizedDiagonal_pow_eq_vecMulVec
    _ _ (max (D * D - 1) 1) (by omega) hU.normalizedDiagonal_pow_eq_vecMulVec

/-- A normalized rank-one power with normalized fixed pair fixes its
right vector and its left covector. These are the two boundaries of the
stabilized diagonal tail.

Source: arXiv:1703.09188, equation `Erightleft` and Theorem III.8,
equations (31)--(32), lines 274--280 and 563--600. -/
theorem normalizedDiagonal_pow_fixed_pair_of_eq_vecMulVec
    (W : MPTensor (α × α) (Fin D)) (ρ Φ : Fin (D * D) → ℂ) (J : ℕ)
    (hpair : Φ ⬝ᵥ ρ = 1)
    (hpower : normalizedDiagonal (doubleLayerTensor W) ^ J =
      Matrix.vecMulVec ρ Φ) :
    normalizedDiagonal (doubleLayerTensor W) ^ J *ᵥ ρ = ρ ∧
      Matrix.vecMul Φ (normalizedDiagonal (doubleLayerTensor W) ^ J) = Φ := by
  constructor
  · rw [hpower, Matrix.vecMulVec_mulVec, hpair]
    simp
  · rw [hpower, Matrix.vecMul_vecMulVec, hpair]
    simp

/-- Replacing an aligned rank-one insertion by its supplied
normalized-diagonal power gives the exact normalized diagonal-word tail between
two retained double-layer letters.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--600). -/
theorem doubleLayerTensor_rankOne_mul_eq_normalizedDiagonal_tail
    (W : MPTensor (α × α) (Fin D)) (ρ Φ : Fin (D * D) → ℂ) (J : ℕ)
    (hpower : normalizedDiagonal (doubleLayerTensor W) ^ J =
      Matrix.vecMulVec ρ Φ)
    (i j k l : α) :
    doubleLayerTensor W (i, j) * Matrix.vecMulVec ρ Φ *
        doubleLayerTensor W (k, l) =
      ((Fintype.card α : ℂ)⁻¹) ^ J •
        ∑ τ : Fin J → α,
          doubleLayerTensor W (i, j) *
            evalWord (doubleLayerTensor W) (List.ofFn τ) (List.ofFn τ) *
              doubleLayerTensor W (k, l) := by
  rw [← hpower, normalizedDiagonal_pow_eq_sum_evalWord]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]

/-- Aligned supplied `simple2` and the supplied normalized-diagonal power
identify the ordinary two-letter double-layer product with the exact normalized
diagonal-word tail. Both hypotheses are used in the same network: `simple2`
introduces the rank-one matrix, and the power equation expands it as the tail.

Source: arXiv:1703.09188, Theorem III.8, equations (31)--(32), Section III.B
(lines 563--600). -/
theorem doubleLayerTensor_mul_eq_normalizedDiagonal_tail_of_simple2
    (W : MPTensor (α × α) (Fin D)) (ρ Φ : Fin (D * D) → ℂ) (J : ℕ)
    (hpower : normalizedDiagonal (doubleLayerTensor W) ^ J =
      Matrix.vecMulVec ρ Φ)
    (hsimple2 : ∀ i j k l : α,
      doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) =
        doubleLayerTensor W (i, j) * Matrix.vecMulVec ρ Φ *
          doubleLayerTensor W (k, l))
    (i j k l : α) :
    doubleLayerTensor W (i, j) * doubleLayerTensor W (k, l) =
      ((Fintype.card α : ℂ)⁻¹) ^ J •
        ∑ τ : Fin J → α,
          doubleLayerTensor W (i, j) *
            evalWord (doubleLayerTensor W) (List.ofFn τ) (List.ofFn τ) *
              doubleLayerTensor W (k, l) := by
  rw [hsimple2]
  exact doubleLayerTensor_rankOne_mul_eq_normalizedDiagonal_tail
    W ρ Φ J hpower i j k l

end MPOTensor
