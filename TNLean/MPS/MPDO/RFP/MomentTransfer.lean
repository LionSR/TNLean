/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ModularMoments
public import TNLean.MPS.MPDO.RFP.ReferencePowers
import TNLean.MPS.MPDO.CommutingForm.BondProductMPO
import TNLean.MPS.Operator.Product.OperatorProduct
import TNLean.MPS.Operator.DensityOperator.ZCL

/-!
# Transfer matrix of a modular moment

Two copies of the original tensor alternate with periodic tensors for a
power of the commuting product and its support inverse. The transfer
matrix thus has dimension `d⁴ D²` at every exponent. The ordinary periodic
trace, with no insertion, is essential here.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 5.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

private theorem pow_intertwine {A : Matrix α α ℂ} {G : Matrix ι ι ℂ}
    {V : Matrix α ι ℂ} (h : A * V = V * G) (q : ℕ) :
    A ^ q * V = V * G ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private theorem moment_in_coordinates {A C : Matrix α α ℂ} {G : Matrix ι ι ℂ}
    {V : Matrix α ι ℂ} (hv : Vᴴ * V = 1) (ha : A * V = V * G) (hc : C * V = V * G⁻¹)
    (X : Matrix ι ι ℂ) (q : ℕ) :
    trace (A ^ q * (V * X * Vᴴ) * C ^ q * (V * X * Vᴴ)) = modularMoment G X q := by
  have he {P : Matrix α α ℂ} {Q : Matrix ι ι ℂ} (h : P * V = V * Q) :
      P ^ q * (V * X * Vᴴ) = V * (Q ^ q * X) * Vᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pow_intertwine h, Matrix.mul_assoc V]
  rw [Matrix.mul_assoc _ (C ^ q), he ha, he hc,
    Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ,
    hv, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Vᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul,
    modularMoment]

/-- A single matrix represents the moments of fixed order at every
length. Its dimension is independent of the order and of the choice of
coordinates on the reference support. -/
theorem CommutingBond.exists_moment_transfer {d D : ℕ} (B : CommutingBond d)
    {M : MPOTensor d D} (h : IsRFPViaTS M) (ht : (mpo M 1).trace ≠ 0) (q : ℕ) :
    ∃ T : Matrix (Fin (d * d * D * (d * d) * D)) (Fin (d * d * D * (d * d) * D)) ℂ,
      ∀ {N : ℕ} (hN : 2 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι]
        {G X : Matrix ι ι ℂ} {V : Matrix (Fin N → Fin d) ι ℂ},
        G.PosDef → Vᴴ * V = 1 → B.product hN * V = V * G →
        V * X * Vᴴ = normalizedMPO M N →
        trace (T ^ N) = (mpo M 1).trace ^ 2 * modularMoment G X q := by
  obtain ⟨P, hp⟩ := (B.power q).exists_mpo_product
  obtain ⟨R, hr⟩ := (B.supportInverse.power q).exists_mpo_product
  refine ⟨physTraceTransfer (mulTensor (mulTensor (mulTensor P M) R) M), ?_⟩
  intro N hN ι _ _ G X V hg hv he hx
  have hm : mpo M N = (mpo M 1).trace • (V * X * Vᴴ) := by
    rw [hx, normalizedMPO, h.trace_mpo_eq (by omega : 0 < N), smul_smul,
      mul_inv_cancel₀ ht, one_smul]
  rw [← trace_mpo_eq_trace_physTraceTransfer_pow, mpo_mulTensor, mpo_mulTensor, mpo_mulTensor,
    hp N hN, hr N hN, B.power_product, B.supportInverse.power_product, hm,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    moment_in_coordinates hv he (B.supportInverse_product_mul hN hg he)]

end MPOTensor
