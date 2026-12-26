/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.MPDO.RFP.RFPViaTSGlobal
import TNLean.MPS.Operator.Product.ActionTensor
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Matrix elements between periodic block vectors

Repeating a ring of bond eigenvectors reconnects the cut bond at each
seam. Each repeated vector is a periodic matrix product vector over the
alphabet of full blocks. Applying a blocked operator tensor to the ket
and contracting the bra gives the trace of a power of one mixed transfer
matrix, with a single overall normalization.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 5.
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

variable {d D b L : ℕ} {M : MPOTensor d D}

/-- Arrange the physical word into consecutive blocks, allowing an
explicit equality between the two descriptions of its total length. -/
noncomputable def repeatedConfig (d : ℕ) {k L N : ℕ} (h : k * L = N) :
    (Fin k → Fin L → Fin d) ≃ (Fin N → Fin d) :=
  (Kraus.blockConfigEquiv (Fin d) k L).trans (Equiv.arrowCongr (finCongr h) (Equiv.refl _))

/-- The state matrix element in two periodic families of bra and ket
vectors is a normalized power sum. The same matrix works for every
positive number of repetitions and every indexing of the columns. -/
theorem IsRFPViaTS.exists_transfer_for_repeated_entry (h : IsRFPViaTS M)
    (A B : MPTensor (Fin L → Fin d) (Fin b)) :
    ∃ W : Matrix (Fin (Module.finrank ℂ (Matrix (Fin (D * b)) (Fin b) ℂ)))
        (Fin (Module.finrank ℂ (Matrix (Fin (D * b)) (Fin b) ℂ))) ℂ,
      ∀ {k N : ℕ} (he : k * L = N) (_ : 0 < N) {ι : Type*}
        (V : Matrix (Fin N → Fin d) ι ℂ) (i j : ι),
        (∀ u, V (repeatedConfig d he u) i = MPTensor.mpv A u) →
        (∀ u, V (repeatedConfig d he u) j = MPTensor.mpv B u) →
        (Vᴴ * normalizedMPO M N * V) i j = (mpo M 1).trace⁻¹ * (W ^ k).trace := by
  let T := actTensor (M.blockOp L) B
  let e := Module.finBasis ℂ (Matrix (Fin (D * b)) (Fin b) ℂ)
  refine ⟨LinearMap.toMatrixAlgEquiv e (Kraus.mixedMapLM T A), ?_⟩
  intro k N he hN ι V i j hi hj
  subst N
  have htr : LinearMap.trace ℂ _ ((Kraus.mixedMapLM T A) ^ k) =
      (LinearMap.toMatrixAlgEquiv e ((Kraus.mixedMapLM T A) ^ k)).trace :=
    LinearMap.trace_eq_matrix_trace ℂ e ((Kraus.mixedMapLM T A) ^ k)
  rw [← map_pow, ← htr,
    MPSTensor.trace_mixedMapLM_pow_eq_mpvOverlap, normalizedMPO, h.trace_mpo_eq hN,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
    Matrix.mul_apply, MPTensor.mpvOverlap]
  congr 1
  rw [← Equiv.sum_comp (repeatedConfig d (rfl : k * L = k * L))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.conjTranspose_apply, hi, mul_comm, Matrix.mul_apply, mpv_actTensor, mpo_blockOp]
  congr 1
  rw [← Equiv.sum_comp (repeatedConfig d (rfl : k * L = k * L))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hj]
  rfl

end MPOTensor
