/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Defs
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import QICLean.Kraus.Transfer

/-!
# Pure-state recovery inside the MPO formalism

This file studies the diagonal embedding of a pure MPS tensor into the MPO
formalism and compares doubled-index transfer-map idempotence with the usual
pure-state `IsTransferIdempotent` condition.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open MPOTensor

variable {d D : ℕ}

/-- Embed a pure MPS tensor as a diagonal MPO with trivial bra structure:
`M^{ij} = δ_{ij} A^i`. -/
def toMPOTensor (A : MPSTensor d D) : MPOTensor d D :=
  fun (i, j) => if i = j then A i else 0

@[simp] lemma toMPOTensor_apply_same (A : MPSTensor d D) (i : Fin d) :
    A.toMPOTensor (i, i) = A i := by
  simp [toMPOTensor]

@[simp] lemma toMPOTensor_apply_ne (A : MPSTensor d D) {i j : Fin d}
    (hij : i ≠ j) :
    A.toMPOTensor (i, j) = 0 := by
  simp [toMPOTensor, hij]

/-- Word evaluation for the diagonal embedding vanishes unless the ket and
bra words agree, and then recovers the original MPS word evaluation. -/
theorem evalWord_toMPOTensor (A : MPSTensor d D) : ∀ l k : List (Fin d),
    MPOTensor.evalWord A.toMPOTensor l k = if l = k then Kraus.evalWord A l else 0 := by
  intro l
  induction l with
  | nil => intro k; cases k <;> simp [MPOTensor.evalWord, Kraus.evalWord]
  | cons i is ih =>
      intro k
      cases k with
      | nil => simp [MPOTensor.evalWord]
      | cons j js =>
          by_cases hij : i = j
          · subst j
            simp only [MPOTensor.evalWord_cons, toMPOTensor_apply_same, ih]
            by_cases his : is = js
            · subst js
              simp [Kraus.evalWord]
            · simp [his]
          · simp [MPOTensor.evalWord, toMPOTensor, hij]

/-- The MPO of the diagonal pure-state embedding is the diagonal matrix whose
entries are the periodic MPV coefficients. -/
theorem mpo_toMPOTensor (A : MPSTensor d D) (N : ℕ) :
    mpo A.toMPOTensor N = Matrix.diagonal (mpv A) := by
  classical
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [mpo, mpoMatrixEntry, mpv, coeff, evalWord_toMPOTensor]
  · simp [mpo, mpoMatrixEntry, evalWord_toMPOTensor, h]

/-- The rank of a diagonally embedded pure tensor is the number of nonzero MPV
coefficients. -/
theorem rank_mpo_toMPOTensor (A : MPSTensor d D) (N : ℕ) :
    (mpo A.toMPOTensor N).rank = Fintype.card {σ : Fin N → Fin d // mpv A σ ≠ 0} := by
  classical
  rw [mpo_toMPOTensor, Matrix.rank_diagonal]

/-- The transfer map of the diagonal pure-state embedding is exactly the
original MPS transfer map. -/
@[simp] theorem toMPOTensor_transferMap (A : MPSTensor d D) :
    Kraus.mapLM A.toMPOTensor = Kraus.mapLM A := by
  ext X
  rw [Kraus.transferMap_apply, Fintype.sum_prod_type, Kraus.transferMap_apply]
  simp [toMPOTensor]

/-- For a pure MPS viewed as a diagonal MPO, transfer-map idempotence is
exactly the original pure-state transfer-map idempotence. -/
theorem isTransferIdempotent_toMPOTensor_iff (A : MPSTensor d D) :
    IsTransferIdempotent A.toMPOTensor ↔ IsTransferIdempotent A := by
  rw [IsTransferIdempotent, IsTransferIdempotent, toMPOTensor_transferMap]

end MPSTensor
