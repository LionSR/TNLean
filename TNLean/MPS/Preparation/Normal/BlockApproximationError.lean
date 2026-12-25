/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
public import TNLean.MPS.Transfer.Correlation.Correlations
public import QICLean.Channel.TransferMatrix.Basic
import QICLean.Analysis.Norm.IdempotentTracePerturbation
import TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximationError
import TNLean.MPS.CanonicalForm.FixedPointApproximation.SecondOrderOverlap
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Second-order mixed-transfer overlap for unequal block lengths

The ordered product of the mixed transfer matrices of positive polar factors has quadratic
trace error when there are at least two factors. Each factor is compressed by the same
fixed-point idempotent; positivity makes its compression coefficient real and nonnegative,
and unit-vector geometry bounds the coefficient's deficit to second order.

This is a project refinement of arXiv:2307.01696, Supplemental Material, proof of Lemma 1 and
extension to non-normal tensors, Lemma 1'(i), eq. `fid_err_gen_normal`. A single factor requires
the normalized squared-distance estimate, rather than an absolute trace estimate.

## The approximation error for blocks of unequal lengths

Let `A` be normal and left canonical, with a positive definite normalized fixed point as in
arXiv:2307.01696, eq. (5). Cut the ring into `M ≥ 1` blocks of lengths at least `q`, with
injective blocked tensors. The approximating state `(⊗ₖ V_k) ⊗ₖ |ω⟩` has normalized overlap
error at most `C M exp(-2γq/ξ)` for every `0 < γ < 1`.

This quadratic rate is a project improvement of the source's first-order bound in
Supplemental Material, Lemma 1'(i), `eq:fid_err_gen_normal`. For at least two blocks, the overlap
is the trace of an ordered product of mixed transfer matrices, and the compressed
perturbation of each factor cancels to first order. For a single block, the normalized
squared-distance estimate is used instead. The older absolute complex trace estimate remains
valid for all positive numbers of blocks at its first-order rate.

### Main declarations

* `MPSTensor.exists_norm_trace_prod_transferMatrix_sub_one_le` — the overlap estimate (S29) of
  arXiv:2103.13367 for blocks of unequal lengths.
* `MPSTensor.exists_blockApproximationError_le_mul` — the approximation error.
* `MPSTensor.exists_blockApproximationError_le_exp` — a common positive exponential rate.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

/-- A finite family of block lengths, all at least `q`, extends to a sequence of lengths at least
`q`, so that ordered products over the family are ordered products over a range. -/
private theorem exists_length_extension {M q : ℕ} {ℓ : Fin M → ℕ} (hq : ∀ k, q ≤ ℓ k) :
    ∃ L : ℕ → ℕ, (∀ j, q ≤ L j) ∧ ∀ {β : Type} (T : ℕ → β),
      (List.ofFn fun k => T (ℓ k)) = (List.range M).map fun j => T (L j) := by
  refine ⟨fun j => if h : j < M then ℓ ⟨j, h⟩ else q, fun j => ?_, fun T => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hq _, le_rfl]
  · refine List.ext_getElem (by simp) fun i h1 _ => ?_
    have hi : i < M := by simpa using h1
    simp [hi]

open scoped Matrix.Norms.L2Operator in
/-- The trace error for an ordered product of `M ≥ 2` mixed polar transfer matrices is of
second order. For block lengths `ℓ k ≥ q`, it is bounded by `C y exp(C y)` when `C y < 1`,
where `y = M exp(-2γq/ξ)` and `0 < γ < 1`.

This project refinement of arXiv:2307.01696, Supplemental Material, Lemma 1'(i),
`eq:fid_err_gen_normal`, uses the proved positivity and quadratic deficit of each compression
coefficient. No commutation between the mixed transfer matrices is required. -/
theorem exists_norm_trace_prod_transferMatrix_sub_one_le_sq (A : MPSTensor d D)
    (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosDef) (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hlam₁ : ‖lam₂‖ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (ℓ : Fin M → ℕ) (q : ℕ), 2 ≤ M → (∀ k, q ≤ ℓ k) →
      C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q) < 1 →
      ‖Matrix.trace (List.ofFn fun k => transferMatrix (Kraus.mixedMapLM
          (polarPosTensor (Kraus.block A (ℓ k))) (fixedPointTensor σ))).prod - 1‖ ≤
        C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q) *
          Real.exp (C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q)) := by
  have := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨Kt, hKt, hT⟩ := exists_norm_map_polarPosTensor_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
    (transferMatrixLM ∘ₗ mixedMapLMLeft (fixedPointTensor σ))
  obtain ⟨Kι, hKι, hι⟩ := exists_norm_map_polarPosTensor_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
    (sqrtWeightLM (n := D * D) σ)
  set x := Real.exp (-γ / correlationLength lam₂)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := exp_neg_div_correlationLength_le_one hγ0.le hlam₁
  set τ := transferMatrix (Kraus.mixedMapLM (fixedPointTensor σ) (fixedPointTensor σ))
  have hτ : IsIdempotentElem τ :=
    isIdempotentElem_transferMatrix_fixedPointTensor hσ.posSemidef htr
  have hτtr : τ.trace = 1 := by
    have h := trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap
      (fixedPointTensor σ) (fixedPointTensor σ) 1
    rwa [pow_one, mpvOverlap_fixedPointTensor_self hσ.posSemidef htr] at h
  set trL := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ)
  obtain ⟨C₀, hC₀, hG⟩ := IsIdempotentElem.exists_norm_trace_prod_sub_one_le_sq hτ
    (tr := Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ)
    (fun a b => Matrix.trace_mul_comm a b) hτtr (norm_nonneg trL) trL.le_opNorm
  set K := Kt + Kι
  have hK : 0 ≤ K := add_nonneg hKt hKι
  refine ⟨C₀ * K ^ 2 + 1, by positivity, fun M ℓ q hM2 hq hsmall => ?_⟩
  set δ := K * x ^ q
  set y := (M : ℝ) * (x ^ 2) ^ q
  obtain ⟨L, hqL, hprod⟩ := exists_length_extension hq
  have hδ : ∀ {K'}, 0 ≤ K' → K' ≤ K → ∀ j, K' * x ^ L j ≤ δ := fun h0 h j =>
    mul_le_mul h (pow_le_pow_of_le_one hx0 hx1 (hqL j)) (pow_nonneg hx0 _) (h0.trans h)
  set T : ℕ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun j =>
    transferMatrix (Kraus.mixedMapLM (polarPosTensor (Kraus.block A (L j))) (fixedPointTensor σ))
  set α : ℕ → ℂ := fun j =>
    (Kraus.mixedMapLM (polarPosTensor (Kraus.block A (L j))) (fixedPointTensor σ) σ).trace
  have hcomp : ∀ j, τ * T j * τ = α j • τ := fun j =>
    transferMatrix_fixedPointTensor_mul_mul hσ.posSemidef _ _
  have hTd : ∀ j, ‖T j - τ‖ ≤ δ := fun j =>
    (hT _).trans (hδ hKt (le_add_of_nonneg_right hKι) j)
  have hιd : ∀ j, ‖sqrtWeightLM σ (polarPosTensor (Kraus.block A (L j))) -
      sqrtWeightLM σ (fixedPointTensor σ)‖ ≤ δ := fun j =>
    (hι _).trans (hδ hKι (le_add_of_nonneg_left hKt) j)
  have hαpos : ∀ j, 0 ≤ α j := fun j =>
    mixedMapLM_polarPosTensor_fixedPointTensor_trace_nonneg _ hσ.posSemidef
  have hgeom : ∀ j, (α j).re ≤ 1 ∧ 1 - (α j).re =
      ‖sqrtWeightLM σ (polarPosTensor (Kraus.block A (L j))) -
        sqrtWeightLM σ (fixedPointTensor σ)‖ ^ 2 / 2 := fun j =>
    mixedMapLM_polarPosTensor_fixedPointTensor_trace_geometry _ hσ.posSemidef htr (by
      rw [Kraus.transferMap_block, pow_apply_eq_iterate, Function.iterate_fixed hfix]
      exact htr)
  have hαre : ∀ j, α j = ((α j).re : ℂ) := fun j =>
    Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (hαpos j)).2])
  have hα1 : ∀ j, ‖α j‖ ≤ 1 := fun j => by
    rw [hαre, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.nonneg_iff.1 (hαpos j)).1]
    exact (hgeom j).1
  have hαsq : ∀ j, ‖1 - α j‖ ≤ δ ^ 2 := fun j => by
    rw [hαre, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hgeom j).1), (hgeom j).2]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hιd j) 2
    linarith only [h2, sq_nonneg δ]
  have hle : C₀ * (M * δ ^ 2) ≤ (C₀ * K ^ 2 + 1) * y := by
    have hy : (M : ℝ) * δ ^ 2 = K ^ 2 * y := by
      simp only [δ, y]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
      ring
    have hy0 : 0 ≤ y := by positivity
    rw [hy]
    linarith only [hy0]
  rw [hprod fun n => transferMatrix (Kraus.mixedMapLM (polarPosTensor (Kraus.block A n))
    (fixedPointTensor σ))]
  exact (hG T α δ M hM2 hcomp hTd hα1 hαsq (hle.trans_lt hsmall)).trans (by gcongr)

end MPSTensor

end

section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

open scoped Matrix.Norms.L2Operator in
/-- **Overlap of the positive parts with the fixed point, blocks of unequal lengths.** In the
setting of `exists_norm_mpvOverlap_polarPosTensor_sub_one_le`, and with `|λ₂| ≤ 1`, there is
`C > 0` such that for every family of block lengths `ℓ : Fin M → ℕ`, `M ≥ 1`, all at least `q`,
the trace of the ordered product of the mixed transfer matrices `τ_k` of the positive parts
`P_{ℓ k}` against `P_∞` satisfies `|Tr(τ_0 ⋯ τ_{M-1}) - 1| ≤ C y e^{C y}` with
`y = M e^{-γ q/ξ}`.

arXiv:2103.13367, Supplemental Material, "Proof of Theorem MPS_classification", eqs.
`final_eq` to `finished`, applied to a product of different mixed transfer matrices, each within
`O(e^{-γ q/ξ})` of the idempotent `τ_BB`; the estimate itself is
`exists_norm_trace_prod_range_transferMatrix_sub_one_le`. The hypothesis `|λ₂| ≤ 1` makes
`e^{-γ ℓ/ξ} ≤ e^{-γ q/ξ}` for `ℓ ≥ q`. -/
theorem exists_norm_trace_prod_transferMatrix_sub_one_le (A : MPSTensor d D)
    (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosDef) (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hlam₁ : ‖lam₂‖ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (ℓ : Fin M → ℕ) (q : ℕ), (∀ k, q ≤ ℓ k) →
      ‖Matrix.trace (List.ofFn fun k => transferMatrix (Kraus.mixedMapLM
          (polarPosTensor (Kraus.block A (ℓ k))) (fixedPointTensor σ))).prod - 1‖ ≤
        C * (M * Real.exp (-γ * q / correlationLength lam₂)) *
          Real.exp (C * (M * Real.exp (-γ * q / correlationLength lam₂))) := by
  have := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨K, C, hK, hC, hδL, h⟩ :=
    exists_norm_trace_prod_range_transferMatrix_sub_one_le A hN hA hσ htr hfix hlam hγ0 hγ
  refine ⟨C, hC, fun M _ ℓ q hq => ?_⟩
  obtain ⟨L, hqL, hprod⟩ := exists_length_extension hq
  rw [hprod fun n => transferMatrix (Kraus.mixedMapLM (polarPosTensor (Kraus.block A n))
    (fixedPointTensor σ))]
  exact h q M _ fun j => (hδL _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (Real.exp_pos _).le (exp_neg_div_correlationLength_le_one hγ0.le hlam₁) (hqL j)) hK)

/-- The unequal-block preparation error satisfies `C M exp(-2γq/ξ)` for every `0 < γ < 1`.
The tensor is normal and left canonical, with a positive definite normalized fixed point;
each block has length at least `q` and its blocked tensor is injective.

This is a project improvement of arXiv:2307.01696, Supplemental Material, Lemma 1'(i),
`eq:fid_err_gen_normal`. For `M ≥ 2`, the ordered mixed-transfer product is estimated to
second order and the target normalization uses `N ≥ 2q`. For one block, the squared-distance
estimate supplies the same rate after normalization. The first-order absolute trace bound
remains a separate statement and is not asserted to have this rate for a single factor. -/
theorem exists_blockApproximationError_le_mul (A : MPSTensor d D) (hN : Kraus.IsNormal A)
    (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hlam₁ : ‖lam₂‖ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} (hN : ∑ k, ℓ k = N)
      (q : ℕ), (∀ k, q ≤ ℓ k) → (∀ k, Kraus.IsInjective (Kraus.block A (ℓ k))) →
        1 - ‖⟪blockIsometryState A (fixedPointPair σ) hN, normalizedMPVState A N⟫_ℂ‖ ≤
          C * (M * Real.exp (-(2 * γ) * q / correlationLength lam₂)) := by
  have := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨C₁, hC₁, hover⟩ :=
    exists_norm_trace_prod_transferMatrix_sub_one_le_sq A hN hA hσ htr hfix hlam hlam₁ hγ0 hγ
  obtain ⟨K₁, hK₁, hone⟩ :=
    exists_norm_mpvState_sq_sub_norm_mpvOverlap_sq_le A hN hA hσ htr hfix hlam hγ0 hγ
  obtain ⟨K₅, hK₅, hc⟩ := exists_abs_norm_mpvState_sq_sub_one_le A hN hA hσ htr hfix hlam
    (γ := γ) hγ0 hγ
  set x := Real.exp (-γ / correlationLength lam₂)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := exp_neg_div_correlationLength_le_one hγ0.le hlam₁
  set C := 4 * K₅ ^ 2 + K₅ + 2 * K₁ + C₁ * Real.exp 1 with hC
  have hCe : C₁ ≤ C₁ * Real.exp 1 := le_mul_of_one_le_right hC₁.le (Real.one_le_exp zero_le_one)
  refine ⟨C, by positivity, fun M _ ℓ N hN q hq hinj => ?_⟩
  have hxq : Real.exp (-(2 * γ) * q / correlationLength lam₂) = (x ^ 2) ^ q := by
    rw [Real.exp_neg_mul_div_eq_pow, exp_neg_two_mul_div_correlationLength]
  rw [hxq]
  set u := (M : ℝ) * (x ^ 2) ^ q
  have hu0 : 0 ≤ u := by positivity
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  set ψ := blockIsometryState A (fixedPointPair σ) hN
  have hψ : ‖ψ‖ = 1 := norm_blockIsometryState A
    (by rw [fixedPointPair_norm_sq hσ.posSemidef, htr]) hN hinj
  have hz := inner_blockIsometryState_mpvState A σ hN hinj
  have hε1 : 1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ 1 := by
    linarith only [norm_nonneg ⟪ψ, normalizedMPVState A N⟫_ℂ]
  rcases le_or_gt 1 (C * u) with hbig | hsmall
  · exact hε1.trans hbig
  have h1 : 0 ≤ K₅ ^ 2 * u := by positivity
  have h2 : 0 ≤ K₅ * u := by positivity
  have h3 : 0 ≤ K₁ * u := by positivity
  have h4 : 0 ≤ C₁ * u := by positivity
  have h5 : C₁ * u ≤ C₁ * Real.exp 1 * u := mul_le_mul_of_nonneg_right hCe hu0
  have hCu : C * u = 4 * (K₅ ^ 2 * u) + K₅ * u + 2 * (K₁ * u) + C₁ * Real.exp 1 * u := by
    rw [hC]; ring
  have hMN : M * q ≤ N := by
    calc M * q = ∑ _ : Fin M, q := by simp
      _ ≤ ∑ k, ℓ k := Finset.sum_le_sum fun k _ => hq k
      _ = N := hN
  have hqN : q ≤ N := by
    exact (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero (NeZero.ne M))).trans hMN
  rcases Nat.lt_or_ge M 2 with hM2 | hM2
  · obtain rfl : M = 1 := by have := NeZero.ne M; omega
    have hℓ : ℓ 0 = N := by simpa only [Fin.sum_univ_one] using hN
    have hxN : (x ^ 2) ^ N ≤ u := by
      simpa only [u, Nat.cast_one, one_mul] using
        pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hx0 hx1) hqN
    have hv : 1 / 2 ≤ ‖mpvState A N‖ ^ 2 := by
      have h6 : (K₅ * x ^ N) ^ 2 ≤ K₅ ^ 2 * u := by
        rw [mul_pow, ← pow_mul, mul_comm N, pow_mul]
        exact mul_le_mul_of_nonneg_left hxN (sq_nonneg _)
      nlinarith only [(abs_le.1 (hc N)).1, h6, h2, h3, h4, h5, hCu, hsmall]
    have hz1 : ⟪ψ, mpvState A N⟫_ℂ =
        mpvOverlap (polarPosTensor (Kraus.block A N)) (fixedPointTensor σ) 1 := by
      rw [hz, ← trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap]
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, pow_one]
      rw [hℓ]
    have hvu : ‖mpvState A N‖ = ‖mpvState (polarPosTensor (Kraus.block A N)) 1‖ := by
      rw [norm_mpvState_polarPosTensor_block, mul_one]
    have hW : ‖mpvState A N‖ ^ 2 - ‖⟪ψ, mpvState A N⟫_ℂ‖ ^ 2 ≤ K₁ * u := by
      rw [hz1, hvu]
      exact (hone N).trans (mul_le_mul_of_nonneg_left hxN hK₁)
    have h6 := one_sub_norm_inner_smul_inv_norm_le_two_mul hψ.le hv hW
    exact h6.trans (by linarith only [h1, h2, h4, h5, hCu])
  · have hC₁u : C₁ * u < 1 := by linarith only [h1, h2, h3, h5, hCu, hsmall]
    have hs : |1 - ‖⟪ψ, mpvState A N⟫_ℂ‖| ≤ C₁ * Real.exp 1 * u := by
      have h6 := (abs_norm_sub_norm_le _ _).trans (hover M ℓ q hM2 hq hC₁u)
      rw [norm_one, ← hz, abs_sub_comm] at h6
      refine h6.trans ?_
      rw [mul_right_comm C₁]
      gcongr
    have hcy : |‖mpvState A N‖ ^ 2 - 1| ≤ K₅ * u := by
      refine (hc N).trans (mul_le_mul_of_nonneg_left ?_ hK₅)
      calc x ^ N ≤ x ^ (2 * q) :=
            pow_le_pow_of_le_one hx0 hx1 ((Nat.mul_le_mul_right q hM2).trans hMN)
        _ = (x ^ 2) ^ q := pow_mul x 2 q
        _ ≤ u := le_mul_of_one_le_left (by positivity) hM
    exact (one_sub_norm_inner_smul_inv_norm_le hψ.le hs hcy).trans
      (by linarith only [h1, h3, hCu])

/-- A real spectral bound in `(0, 1)` gives a positive exponential rate for
every unequal-block preparation. This specializes the preceding quadratic
estimate at `γ = 1/2`; the same constants work for all partitions. -/
theorem exists_blockApproximationError_le_exp (A : MPSTensor d D) (hN : Kraus.IsNormal A)
    (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {t : ℝ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖(t : ℂ)‖)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r = -Real.log t ∧
      ∀ (M : ℕ) [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} (hN : ∑ k, ℓ k = N)
        (q : ℕ), (∀ k, q ≤ ℓ k) → (∀ k, Kraus.IsInjective (Kraus.block A (ℓ k))) →
          1 - ‖⟪blockIsometryState A (fixedPointPair σ) hN, normalizedMPVState A N⟫_ℂ‖ ≤
            C * (M * Real.exp (-(r * q))) := by
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨C, hC, herr⟩ := exists_blockApproximationError_le_mul A hN hA hσ htr hfix hlam
    (by rw [hnorm]; exact ht1.le) (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, -Real.log t, hC, neg_pos.mpr (Real.log_neg ht0 ht1), rfl,
    fun M _ ℓ N hN q hq hinj => ?_⟩
  have hexp : Real.exp (-(2 * (1 / 2)) * q / correlationLength (t : ℂ)) =
      Real.exp (-((-Real.log t) * q)) := by
    congr 1
    rw [mul_div_right_comm, neg_div_correlationLength, hnorm]
    ring
  simpa only [hexp] using herr M ℓ hN q hq hinj

end MPSTensor

end
