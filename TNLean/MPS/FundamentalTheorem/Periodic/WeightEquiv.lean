/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import TNLean.Algebra.FiniteSpectrum
import QICLean.Algebra.Polynomial.ScalarPowerSumIdentity
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Copy weights of matched sectors

If the coefficients of two sectors satisfy `P.coeff N j = ζ ^ N * Q.coeff N k` from some length on,
the two sectors have the same copies up to a bijection, and the weights agree up to the factor
`ζ⁻¹` (`matched_sector_weight_equiv`). The coefficients are power sums of nonzero weights, so the
eventual identity extends to every exponent and the finite power-sum lemma recovers the multiset
of weights.

`matched_sector_weight_pow_equiv_of_period_multiple` is the version for lengths in the multiples of
a period, used for periodic tensors.

## References

* arXiv:1606.00608, Appendix MPV: power-sum lemma, lines 1155--1163, and equal case, lines
  1184--1188.
* arXiv:1708.00029, Theorem `thm:bdequal`, lines 681--684, and Lemma `lem:momentsN0`, lines
  537--569.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} {P Q : SectorDecomposition α}

/-- **Copies and weights of a matched sector** (arXiv:1606.00608, Appendix MPV, lines 1155--1163
and 1184--1188).

If `P.coeff N j = ζ ^ N * Q.coeff N k` for every `N` past some threshold, with `ζ ≠ 0`, then a
bijection `τ` of the copies satisfies `ν_{k,q} = ζ⁻¹ μ_{j,τ q}`. -/
theorem matched_sector_weight_equiv (j : Fin P.basisCount) (k : Fin Q.basisCount)
    {ζ : ℂ} (hζ : ζ ≠ 0) {N₀ : ℕ} (hCoeff : ∀ N > N₀, P.coeff N j = ζ ^ N * Q.coeff N k) :
    ∃ τ : Fin (Q.copies k) ≃ Fin (P.copies j),
      ∀ q, Q.weight k q = ζ⁻¹ * P.weight j (τ q) := by
  have hQ := fun q => mul_ne_zero hζ (Q.weight_ne_zero k q)
  have hPow := SectorWeightData.power_sums_eq_of_eventually_eq_hetero (P.weight j)
    (fun q => ζ * Q.weight k q) (P.weight_ne_zero j) hQ (M := N₀ + 1) fun N hN => by
      simpa [SectorDecomposition.coeff, SectorWeightData.coeff, mul_pow, Finset.mul_sum] using
        hCoeff N hN
  obtain ⟨τ, hτ⟩ := Fintype.exists_equiv_of_map_univ_eq
    (Matrix.sum_pow_eq_implies_card_eq_and_multiset_eq_of_le_max_card _ _ _ _
      (P.weight_ne_zero j) hQ fun N _ _ => hPow N).2.symm
  exact ⟨τ, fun q => by rw [hτ, inv_mul_cancel_left₀ hζ]⟩

/-- **Copies and weights of a matched periodic sector** (arXiv:1708.00029, Theorem `thm:bdequal`,
lines 681--684).

Blocks of period `m` generate the zero vector at lengths outside the multiples of `m`, so their
coefficients are compared at these multiples only. The weights are then recovered up to the
`m`-th power, `ν_{k,q}^m = (ζ⁻¹ μ_{j,τ q})^m`. -/
theorem matched_sector_weight_pow_equiv_of_period_multiple
    (j : Fin P.basisCount) (k : Fin Q.basisCount) (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) {n₀ : ℕ}
    (hCoeff : ∀ n > n₀, P.coeff (m * n) j = ζ ^ (m * n) * Q.coeff (m * n) k) :
    ∃ τ : Fin (Q.copies k) ≃ Fin (P.copies j),
      ∀ q, Q.weight k q ^ m = (ζ⁻¹ * P.weight j (τ q)) ^ m := by
  obtain ⟨τ, hτ⟩ := matched_sector_weight_equiv (P := P.powWeights m) (Q := Q.powWeights m)
    j k (pow_ne_zero m hζ) (N₀ := n₀) fun n hn => by
      simpa [SectorDecomposition.coeff_powWeights, pow_mul] using hCoeff n hn
  exact ⟨τ, fun q => by rw [mul_pow, inv_pow]; exact hτ q⟩

end MPSTensor
