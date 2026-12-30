/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.RenewalPeriod
public import TNLean.MPS.Transfer.Primitivity.IndexGauge
import QICLean.Kraus.IrreducibleAction
import QICLean.Algebra.Matrix.RankOneFactorization
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Reduction of a nilpotent and a rank-one matrix to return coordinates

The rows `vᵀ X^(D-1-i)` intertwine `(X, uvᵀ)` with the nilpotent shift
and a reset whose entries are traces. As soon as either family is
normal this is a change of basis, by the invariant kernel or range.

Project classification for arXiv:1903.09439, `FinalversionOP.tex`,
lines 925–929 and 944–948.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

open MPTensor

variable {A B : MPSTensor 2 D} {X : Matrix (Fin D) (Fin D) ℂ}

omit [NeZero D] in
private theorem intertwiner_unit (h : Kraus.IsNormal A ∨ Kraus.IsNormal B)
    (hx : X ≠ 0) (he : ∀ i, X * A i = B i * X) : IsUnit X := by
  rcases h with ha | hb
  · have hinv : Matrix.IsInvariantSubmodule A (LinearMap.ker X.mulVecLin) := by
      intro i v hv
      change X *ᵥ v = 0 at hv
      change X *ᵥ A i *ᵥ v = 0
      rw [mulVec_mulVec, he, ← mulVec_mulVec, hv, mulVec_zero]
    have hi := Kraus.isIrreducibleAction_of_isIrreducibleFamily A
      (isIrreducibleFamily_of_isNormal A ha)
    rcases hi _ hinv with h0 | h1
    · exact mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp h0)
    · exact (hx (mulVecLin_injective ((LinearMap.ker_eq_top.mp h1).trans
        mulVecLin_zero.symm))).elim
  · have hinv : Matrix.IsInvariantSubmodule B (LinearMap.range X.mulVecLin) := by
      rintro i _ ⟨v, rfl⟩
      refine ⟨A i *ᵥ v, ?_⟩
      change X *ᵥ A i *ᵥ v = B i *ᵥ X *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, he]
    have hi := Kraus.isIrreducibleAction_of_isIrreducibleFamily B
      (isIrreducibleFamily_of_isNormal B hb)
    rcases hi _ hinv with h0 | h1
    · exact (hx (mulVecLin_injective ((LinearMap.range_eq_bot.mp h0).trans
        mulVecLin_zero.symm))).elim
    · exact mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h1)

omit [NeZero D] in
private def rows (X : Matrix (Fin D) (Fin D) ℂ) (v : Fin D → ℂ) :=
  Matrix.of fun i j : Fin D ↦ (v ᵥ* X ^ (D - 1 - i.val)) j

omit [NeZero D] in
private theorem step_rows (hn : IsNilpotent X) (v : Fin D → ℂ) :
    rows X v * X = step D * rows X v := by
  have hchar := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  have hx := X.aeval_self_charpoly
  rw [hchar, Polynomial.aeval_X_pow, Fintype.card_fin] at hx
  ext i j
  change ((v ᵥ* X ^ (D - 1 - i.val)) ᵥ* X) j = _
  rw [vecMul_vecMul, ← pow_succ, Matrix.mul_apply]
  by_cases hi : i.val = 0
  · rw [show D - 1 - i.val + 1 = D by omega, hx, vecMul_zero]
    simp [step, hi]
  let l : Fin D := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single l]
  · simp [rows, step, l, show i.val - 1 + 1 = i.val by omega,
      show D - 1 - (i.val - 1) = D - 1 - i.val + 1 by omega]
  · intro x _ hl
    simp [step, show i.val ≠ x.val + 1 from fun he ↦ hl (Fin.ext (by dsimp [l]; omega))]
  · simp

omit [NeZero D] in
/-- Output amplitudes of the equivalent renewal tensor. Their indices
run backwards so coordinate zero corresponds to a length-`D` return. -/
def traceProfile (A : MPSTensor 2 D) (i : Fin D) : ℂ :=
  ((A 0) ^ (D - 1 - i.val) * A 1).trace

private theorem rows_last (v : Fin D → ℂ) : (rows X v).row (last D) = v := by
  ext
  simp [rows]

private theorem reset_rows {w v : Fin D → ℂ} (he : A 1 = vecMulVec w v) :
    rows (A 0) v * A 1 = reset (traceProfile A) * rows (A 0) v := by
  rw [he, mul_vecMulVec, reset, vecMulVec_mul, single_one_vecMul, rows_last]
  congr 1
  ext i
  rw [traceProfile, he, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  rfl

/-- A nilpotent and a rank-one matrix are gauge equivalent to the
return model whenever either family is normal. -/
theorem gaugeEquiv_traceProfile (hn : IsNilpotent (A 0)) (hr : (A 1).rank = 1)
    (h : Kraus.IsNormal A ∨ Kraus.IsNormal (tensor (traceProfile A))) :
    GaugeEquiv A (tensor (traceProfile A)) := by
  obtain ⟨w, v, -, hv, he⟩ := (A 1).exists_eq_vecMulVec_of_rank_eq_one hr
  let X := rows (A 0) v
  have hx : X ≠ 0 := by
    intro h0
    have hlast : X.row (last D) = v := rows_last v
    exact hv (by rw [← hlast, h0]; rfl)
  have ht (i : Fin 2) : X * A i = tensor (traceProfile A) i * X := by
    fin_cases i
    · exact step_rows hn v
    · exact reset_rows he
  let U : GL (Fin D) ℂ := (intertwiner_unit h hx ht).unit
  refine ⟨U, fun i ↦ ?_⟩
  have hu : U.val * A i = tensor (traceProfile A) i * U.val := ht i
  rw [hu, Matrix.mul_assoc]
  simp

end MPSTensor.Renewal
