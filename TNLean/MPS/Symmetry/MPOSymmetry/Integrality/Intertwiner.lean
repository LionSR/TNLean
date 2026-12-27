/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Optimization.SemidefiniteProgram
public import QICLean.Kraus.Word
public import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Intertwiners from fixed points

Let `U_p` and `u_p` be two families of matrices, let `Y ≥ 0` satisfy `∑_p U_p† Y U_p = δ Y` and
`X > 0` satisfy `∑_p u_p X u_p† = δ X`. If a rectangular matrix `T` satisfies the mixed equation
`∑_p U_p T X u_p† = δ T X`, then

`∑_p tr ((U_p T - T u_p) X (U_p T - T u_p)† Y) = 0`,

so that `Y U_p T = Y T u_p` for every `p`. Fixed points of the mixed map are intertwiners, up to the
kernel of `Y`.

## Main results

* `Matrix.PosSemidef.mul_mul_eq_of_sum_eq`: the intertwining relation.
* `Matrix.PosSemidef.mul_evalWord_mul_eq`: the relation for words.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix.PosSemidef

variable {ι : Type*} [Fintype ι] {D D' : ℕ} {δ : ℂ} {U : ι → Matrix (Fin D) (Fin D) ℂ}
  {u : ι → Matrix (Fin D') (Fin D') ℂ} {Y : Matrix (Fin D) (Fin D) ℂ}

/-- If `Y ≥ 0`, `X > 0` and `∑_p tr (M_p X M_p† Y) = 0`, then `Y M_p = 0` for all `p`. -/
theorem mul_eq_zero_of_sum_trace_eq_zero (hY : Y.PosSemidef) {X : Matrix (Fin D') (Fin D') ℂ}
    (hX : X.PosDef) (M : ι → Matrix (Fin D) (Fin D') ℂ)
    (h : ∑ p, (M p * X * (M p)ᴴ * Y).trace = 0) (p : ι) : Y * M p = 0 := by
  have hpsd : ∀ p, (M p * X * (M p)ᴴ).PosSemidef := fun p =>
    hX.posSemidef.mul_mul_conjTranspose_same (M p)
  have h1 := (hpsd p).mul_eq_zero_of_trace_mul_eq_zero hY
    ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => (hpsd p).trace_mul_nonneg hY).1 h p
      (Finset.mem_univ p))
  set N := Y * M p with hN
  have h2 : N * X * Nᴴ = 0 := by
    rw [hN, Matrix.conjTranspose_mul, hY.isHermitian.eq]
    calc _ = Y * (M p * X * (M p)ᴴ * Y) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero]
  have h3 : ∀ x, Nᴴ *ᵥ x = 0 := fun x => by
    by_contra hne
    refine (hX.dotProduct_mulVec_pos hne).ne' ?_
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, h2, Matrix.vecMul_zero,
      zero_dotProduct]
  have h4 : Nᴴ = 0 := by
    ext i j
    simpa using congrFun (h3 (Pi.single j 1)) i
  simpa using congrArg Matrix.conjTranspose h4

/-- **Intertwiners from fixed points.** If `∑ U† Y U = δ Y`, `∑ u X u† = δ X` with `X > 0`, and
`∑ U T X u† = δ T X`, then `Y U_p T = Y T u_p` for all `p`, and `T† Y T` is fixed by the adjoint
map of `u`. -/
theorem mul_mul_eq_of_sum_eq (hY : Y.PosSemidef) (hδ : star δ = δ)
    (hUY : ∑ p, (U p)ᴴ * Y * U p = δ • Y) {X : Matrix (Fin D') (Fin D') ℂ} (hX : X.PosDef)
    (huX : ∑ p, u p * X * (u p)ᴴ = δ • X) {T : Matrix (Fin D) (Fin D') ℂ}
    (hT : ∑ p, U p * (T * X) * (u p)ᴴ = δ • (T * X)) :
    (∀ p, Y * (U p * T) = Y * (T * u p)) ∧
      ∑ p, (u p)ᴴ * (Tᴴ * Y * T) * u p = δ • (Tᴴ * Y * T) := by
  have hT' : ∑ p, u p * (X * Tᴴ) * (U p)ᴴ = δ • (X * Tᴴ) := by
    have h := congrArg Matrix.conjTranspose hT
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hδ,
      hX.isHermitian.eq, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have h : ∀ p, Y * (U p * T) = Y * (T * u p) := fun p => by
    rw [← sub_eq_zero, ← Matrix.mul_sub]
    refine hY.mul_eq_zero_of_sum_trace_eq_zero hX (fun p => U p * T - T * u p) ?_ p
    have hexp : ∀ p, ((U p * T - T * u p) * X * (U p * T - T * u p)ᴴ * Y).trace =
        (T * X * Tᴴ * ((U p)ᴴ * Y * U p)).trace - (U p * (T * X) * (u p)ᴴ * (Tᴴ * Y)).trace -
          (T * (u p * (X * Tᴴ) * (U p)ᴴ) * Y).trace +
            (T * (u p * X * (u p)ᴴ) * (Tᴴ * Y)).trace := fun p => by
      have h1 : (T * X * Tᴴ * ((U p)ᴴ * Y * U p)).trace =
          (U p * (T * X * Tᴴ * ((U p)ᴴ * Y))).trace := by
        rw [Matrix.trace_mul_comm (U p)]; simp only [Matrix.mul_assoc]
      rw [h1, ← Matrix.trace_sub, ← Matrix.trace_sub, ← Matrix.trace_add]
      congr 1
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [Finset.sum_congr rfl fun p _ => hexp p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    simp only [← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [hUY, huX, hT, hT']
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc]
    abel
  refine ⟨h, ?_⟩
  have h' : ∀ p, (T * u p)ᴴ * Y = (U p * T)ᴴ * Y := fun p => by
    have := congrArg Matrix.conjTranspose (h p)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul Y, hY.isHermitian.eq] at this
    exact this.symm
  calc ∑ p, (u p)ᴴ * (Tᴴ * Y * T) * u p = ∑ p, (T * u p)ᴴ * (Y * (T * u p)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ p, Tᴴ * ((U p)ᴴ * Y * U p) * T := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Matrix.mul_assoc, h', Matrix.mul_assoc, ← h, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hUY, Matrix.mul_smul, Matrix.smul_mul]

/-- A vector killed by the sum of the positive forms is killed in each summand. -/
theorem mul_mul_eq_zero_of_sum_mul_eq_zero (hY : Y.PosSemidef)
    {M : Matrix (Fin D) (Fin D') ℂ} (hM : (∑ p, (U p)ᴴ * Y * U p) * M = 0)
    (p : ι) : Y * (U p * M) = 0 := by
  refine hY.mul_eq_zero_of_sum_trace_eq_zero (X := 1) Matrix.PosDef.one (fun p => U p * M) ?_ p
  have h : ∀ p, (U p * M * (1 : Matrix (Fin D') (Fin D') ℂ) * (U p * M)ᴴ * Y).trace =
      (M * (Mᴴ * ((U p)ᴴ * Y * U p))).trace := fun p => by
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc (U p * M),
      Matrix.mul_assoc (U p), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.mul_sum, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hM, Matrix.mul_zero, Matrix.trace_zero]

/-- The kernel of a fixed point is invariant. -/
theorem mul_mul_eq_zero (hY : Y.PosSemidef) (hUY : ∑ p, (U p)ᴴ * Y * U p = δ • Y)
    {M : Matrix (Fin D) (Fin D') ℂ} (hM : Y * M = 0) (p : ι) : Y * (U p * M) = 0 := by
  exact hY.mul_mul_eq_zero_of_sum_mul_eq_zero (U := U) (M := M)
    (by rw [hUY, Matrix.smul_mul, hM, smul_zero]) p

/-- The words of intertwined families. -/
theorem mul_evalWord_mul_eq (hY : Y.PosSemidef) (hUY : ∑ p, (U p)ᴴ * Y * U p = δ • Y)
    {T : Matrix (Fin D) (Fin D') ℂ} (hT : ∀ p, Y * (U p * T) = Y * (T * u p)) (w : List ι) :
    Y * Kraus.evalWord U w * T = Y * T * Kraus.evalWord u w := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  induction w with
  | nil => simp
  | cons p w ih =>
    have h := hY.mul_mul_eq_zero hUY (M := Kraus.evalWord U w * T - T * Kraus.evalWord u w)
      (by rw [Matrix.mul_sub, ih, sub_self]) p
    rw [Matrix.mul_sub, Matrix.mul_sub, sub_eq_zero] at h
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Matrix.mul_assoc, h]
    simp only [← Matrix.mul_assoc] at hT ⊢
    rw [hT]

end Matrix.PosSemidef
