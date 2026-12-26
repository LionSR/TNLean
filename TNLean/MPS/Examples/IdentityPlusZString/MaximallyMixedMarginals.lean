/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.IdentityPlusZString.BinaryConfigurationSign
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone

/-!
# Marginals of combinations of the identity and the Pauli Z string

Let a tensor with two physical levels generate the operators
$a_N I^{\otimes N}+b_N\sigma_z^{\otimes N}$ with $a_N\ne0$. The partial trace over any nonempty
set of sites removes the second term, so every proper block of the normalized chain is maximally
mixed. The entropy of a proper block of `L` sites is then $L\log 2$, and the mutual information
does not depend on the block length.

Two tensors of the matrix product density operator literature have this form: the tensor of
CPSV16, arXiv:1606.00608, Example 4.12, and Kato's tensor, arXiv:2410.22696, at $p=1/2$.

## Main results

* `MPOTensor.reducedBlockState_eq_smul_one_of_mpo_eq_diagonal`: every proper block is maximally
  mixed.
* `MPOTensor.isSAL_of_mpo_eq_diagonal`: such a tensor saturates the area law.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {D : ℕ}

/-- If the operator of a chain of length `N` is $a I^{\otimes N}+b\sigma_z^{\otimes N}$ with
$a\ne0$, then the reduced state of every block of `L < N` sites is $2^{-L}I^{\otimes L}$. -/
theorem reducedBlockState_eq_smul_one_of_mpo_eq_diagonal (K : MPOTensor 2 D) {N L : ℕ}
    (hLN : L < N) {a b : ℂ} (ha : a ≠ 0)
    (hK : mpo K N = Matrix.diagonal fun σ => a + b * configurationSign σ) :
    reducedBlockState K N L hLN.le =
      ((2 : ℂ)⁻¹ ^ L) • (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) := by
  have hNL : N = L + (N - L) := by omega
  have htrace : (mpo K N).trace = 2 ^ N * a := by
    rw [hK, Matrix.trace_diagonal, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_configurationSign_eq_zero (by omega)]
    simp
  ext u v
  rw [reducedBlockState_eq_sum K hLN.le u v, normalizedMPO, htrace, hK]
  by_cases huv : u = v
  · subst v
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, configurationSign_append_cast hNL,
      smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_configurationSign_eq_zero (Nat.sub_pos_of_lt hLN)]
    have hpow : (2 : ℂ) ^ N = 2 ^ L * 2 ^ (N - L) := by rw [← pow_add, ← hNL]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_zero, add_zero, hpow, inv_pow]
    field_simp
  · rw [Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Matrix.smul_apply, Matrix.diagonal_apply_ne, smul_zero]
    intro h
    refine huv (funext fun i => ?_)
    simpa [Fin.append_left] using congrFun h (Fin.cast hNL.symm (Fin.castAdd (N - L) i))

/-- A tensor generating density operators $a_N I^{\otimes N}+b_N\sigma_z^{\otimes N}$ with
$a_N\ne0$ saturates the area law: a proper block of `L` sites has entropy $L\log 2$, so the
mutual information does not depend on `L`. -/
theorem isSAL_of_mpo_eq_diagonal {K : MPOTensor 2 D} (hMPDO : IsMPDO K) {a b : ℕ → ℂ}
    (ha : ∀ N, a N ≠ 0)
    (hK : ∀ N, mpo K N = Matrix.diagonal fun σ => a N + b N * configurationSign σ) :
    IsSAL K := by
  refine ⟨hMPDO, fun N hN => ?_, fun N L hL hLN => ?_⟩
  · rw [hK, Matrix.trace_diagonal, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_configurationSign_eq_zero hN]
    simp [ha N]
  · have hentropy : ∀ (l : ℕ) (hlN : l < N) (hM : (mpo K N).PosSemidef),
        blockEntropy K N l hlN.le hM = l * Real.log 2 := fun l hlN hM =>
      blockEntropy_eq_of_reducedBlockState_eq_smul_one K hlN.le hM
        (reducedBlockState_eq_smul_one_of_mpo_eq_diagonal K hlN (ha N) (hK N))
    have hM := hMPDO N (by omega)
    simp only [mutualInfoChain_eq]
    rw [hentropy L (by omega) hM, hentropy (N - L) (by omega) hM,
      hentropy (L + 1) (by omega) hM, hentropy (N - (L + 1)) (by omega) hM,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

end MPOTensor
