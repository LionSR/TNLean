/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormCircuit
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalGateCertificate

/-!
# Local gate certificate for transposition, without canonical form

Specializes `TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalGateCertificate`
to `isConj = false` (`ᵀ`, `‖c‖ = 1`), covering arXiv:1703.09188,
`prop:local-char-transposition` and `UUtransposetrick`, lines 1258--1288.
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

variable {ℓ r N : ℕ}

/-- Local phase equation `A = c (x ⊗ xᵀ) Bᵀ` (`|c| = 1`) yields transpose gate gauges `X, Y`.
Source: CPSV17, `prop:local-char-transposition`, lines 1277--1282. -/
theorem transpose_gate_gauges_of_local_phase
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Type*} (A : Matrix (ι × ι) P ℂ)
    (B : Matrix P (ι × ι) ℂ) (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup ι ℂ)
    (hlocal : A = c • ((x : Matrix ι ι ℂ) ⊗ₖ (x : Matrix ι ι ℂ)ᵀ) * Bᵀ) :
    ∃ X Y : Matrix.unitaryGroup ι ℂ,
      Bᵀ = ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A ∧
      Aᵀ = B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ) :=
  antiInv_gate_gauges_of_local_phase false A B c hc x hlocal

/-- **The transpose of a standard-form circuit.** Source: arXiv:1703.09188,
`prop:local-char-transposition`, lines 1277--1282. -/
theorem twoSiteCircuit_transpose {α : Type*} [NeZero N]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    (twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u)ᵀ =
      (twoSiteShiftedLayer (N := N) uᵀ * twoSiteUnshiftedLayer (N := N) vᵀ).submatrix
        (twoSiteShiftedPairEquiv (β := α) (γ := α))
        (twoSiteShiftedPairEquiv (β := α) (γ := α)) :=
  twoSiteCircuit_antiInv false u v

/-- **Local certificate for transposition.** Source: arXiv:1703.09188,
`prop:local-char-transposition` and `UUtransposetrick`, lines 1266--1282. -/
theorem TwoSiteStandardFormData.mpo_blockOp_two_eq_transpose_of_local_phase
    {α : Type*} [Fintype α] [DecidableEq α] {D q : ℕ}
    {V : MPTensor (α × α) (Fin D)} {A : Matrix (Fin q × Fin q) (α × α) ℂ}
    {B : Matrix (α × α) (Fin q × Fin q) ℂ} (S : TwoSiteStandardFormData (V.blockOp 2) A B)
    (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup (Fin q) ℂ)
    (hlocal : A = c • ((x : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (x : Matrix (Fin q) (Fin q) ℂ)ᵀ) * Bᵀ)
    (N : ℕ) [NeZero N] : mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᵀ :=
  S.mpo_blockOp_two_eq_antiInv_of_local_phase false c hc x hlocal N

/-- Transpose symmetry of the two-site block on `m` sites is transpose symmetry on `2m` sites. -/
theorem mpo_even_eq_transpose_of_blockOp_two {α : Type*} {D : ℕ}
    {V : MPTensor (α × α) (Fin D)} {m : ℕ} (h : mpo (V.blockOp 2) m = (mpo (V.blockOp 2) m)ᵀ) :
    mpo V (m + m) = (mpo V (m + m))ᵀ :=
  mpo_even_eq_antiInv_of_blockOp_two false h

end MPOTensor
