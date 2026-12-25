/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.Channel.Choi.Rectangular
import TNLean.MPS.Tensor.Chain.BlockTensor
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import QICLean.Channel.KrausMap.ChoiResidual
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.FunctionalCalculus.SqrtLipschitz
import QICLean.Channel.Choi.JamiolkowskiSpectrum
import QICLean.Kraus.Transfer

/-!
# Uniform contraction along an inhomogeneous chain

A common lower bound on the Choi matrices of the actual site maps gives a uniform exponential
contraction for their ordered products. The sites may themselves be fixed-length contiguous
blocks. Separate spectral gaps of the individual maps are not used: they do not control
products of different maps.

The contraction step reuses the quantum Doeblin theorem from QICLean. Its tensor interpretation
uses the exact transfer map of the blocked chain, not a power of any one site map.

## Main result

* `MPSChainTensor.traceNorm_transferMap_eval_sub_le_of_choi_domination`: a uniform
  `n`-step trace-distance contraction derived from actual Choi domination.
* `Matrix.smul_kronecker_one_le_of_le`: a Choi lower bound of strength `η` is one of every
  smaller strength.

## References

* Wolf, *Quantum Channels & Operations*, Theorem 8.17 (quantum Doeblin).
* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".

## Residual Choi bounds for actual inhomogeneous blocks

The minorizing density and its strength may vary between actual blocks. Removing the
trace-prepare part leaves a completely positive residual with a known trace scale. On
traceless inputs the ordered original and residual products coincide. Consequently the
whole blocked Gram matrix is close to the reset Gram matrix of any transported input
density, without a common fixed point or a lower eigenvalue bound.

This is a quantitative sufficient-condition argument for arXiv:2307.01696, paragraph
"Inhomogeneous short-range correlated MPS", using the normalized Choi convention in Wolf,
*Quantum Channels & Operations*, Theorem 8.17. The source's qualitative definition does
not imply these minorization hypotheses; see `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

### References

* Wolf, *Quantum Channels & Operations*, Proposition 2.1, Theorem 8.17, and Eq. (8.86).
* arXiv:2307.01696, eq. (8) and paragraph "Inhomogeneous short-range correlated MPS".

## Uniform positive-part rates from Choi domination

The normalized Choi matrix of the transfer map is the transpose of the blocked physical
Gram matrix divided by the bond dimension. A uniform Choi lower bound on the actual
inhomogeneous site maps, together with a common faithful fixed state, yields a Gram error
at most `2D (1 - ε)^(N/s)` on a chain partitioned into actual contiguous blocks of at most
`s` sites. The square-root Lipschitz estimate at the faithful limiting Gram matrix gives
the same exponential rate for the positive polar factor. The quotient `N/s` is rounded down.

The sites may be fixed-length contiguous blocks, but the domination hypothesis must then
hold for the transfer maps of those actual blocks. Individual microscopic spectral gaps
are not a replacement for this hypothesis.

### Main results

* `gram_eq_smul_choi_transpose`: the exact bond-dimension normalization and index order.
* `exists_norm_polarPos_chainBlockTensor_sub_le_of_choi_domination`: uniform Gram and polar
  bounds from actual contiguous-block domination and a common faithful fixed state.

### References

* arXiv:2307.01696, eq. (8) and paragraph "Inhomogeneous short-range correlated MPS".
* Wolf, *Quantum Channels & Operations*, Theorem 8.17 (quantum Doeblin).
* arXiv:2103.13367, Supplemental Material, equations (19), (21), and (26).
-/

@[expose] public section

section

open scoped ComplexOrder MatrixOrder Kronecker

/-- A Choi lower bound `(η / n) (τ ⊗ 1)` of strength `η` implies the one of every smaller
strength `η'`. Used to halve the minorization strength in the Doeblin rates. -/
theorem Matrix.smul_kronecker_one_le_of_le {a n : ℕ} {τ : Matrix (Fin a) (Fin a) ℂ}
    (hτ : τ.PosSemidef) {η' η : ℝ} (h : η' ≤ η) :
    ((η' : ℂ) / n) • (τ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ≤
      ((η : ℂ) / n) • (τ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  apply (hτ.kronecker Matrix.PosSemidef.one).smul
  rw [show (η : ℂ) / n - (η' : ℂ) / n = (((η - η') / n : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (div_nonneg (sub_nonneg.2 h) n.cast_nonneg)

end

section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace MPSChainTensor

variable {d D n : ℕ}

/-- The blocked chain has a trace-preserving transfer map when every site map does. -/
theorem trace_transferMap_eval (A : MPSChainTensor (Fin d) (Fin D) n)
    (hA : ∀ i, IsTracePreservingMap (Kraus.mapLM (A i)))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (Kraus.mapLM (eval A) X).trace = X.trace := by
  induction n with
  | zero => simp [transferMap_eval]
  | succ n ih =>
    rw [transferMap_eval, List.ofFn_succ, List.prod_cons]
    change (Kraus.mapLM (A 0)
      (((List.ofFn fun i => Kraus.mapLM (A i.succ)).prod) X)).trace = _
    rw [hA 0, ← transferMap_eval]
    exact ih _ (fun i => hA i.succ)

/-- **Uniform Doeblin contraction on a chain.** If every site's normalized Choi matrix
uniformly dominates `ε/D` times `σ ⊗ I`, where `σ` is a density matrix and `0 ≤ ε ≤ 1`,
then the transfer map of the whole `n`-site block contracts the trace distance of density
matrices by at least the factor `(1 - ε)^n`. No translation invariance is assumed.

When each site is a fixed-length contiguous block, the condition is imposed on those actual
blocks, not on powers of the individual microscopic site maps. -/
theorem traceNorm_transferMap_eval_sub_le_of_choi_domination
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (A : MPSChainTensor (Fin d) (Fin D) n)
    (hA : ∀ i, IsTracePreservingMap (Kraus.mapLM (A i)))
    (hchoi : ∀ i, ChoiRectangular.choiMatrix (Kraus.mapLM (A i)) ≥
      ((ε : ℂ) / D) • (σ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)))
    {ρ₁ ρ₂ : Matrix (Fin D) (Fin D) ℂ} (h₁ : ρ₁.PosSemidef)
    (h₂ : ρ₂.PosSemidef) (h₁tr : ρ₁.trace = 1) (h₂tr : ρ₂.trace = 1) :
    traceNorm (Kraus.mapLM (eval A) ρ₁ -
      Kraus.mapLM (eval A) ρ₂) ≤
      (1 - ε) ^ n * traceNorm (ρ₁ - ρ₂) := by
  induction n with
  | zero => simp [transferMap_eval]
  | succ n ih =>
    let B : MPSChainTensor (Fin d) (Fin D) n := fun i => A i.succ
    have hB : ∀ i, IsTracePreservingMap (Kraus.mapLM (B i)) := fun i => hA i.succ
    have hhead : Kraus.mapLM (eval A) =
        Kraus.mapLM (A 0) * Kraus.mapLM (eval B) := by
      rw [transferMap_eval, transferMap_eval, List.ofFn_succ, List.prod_cons]
    rw [hhead]
    change traceNorm (Kraus.mapLM (A 0) (Kraus.mapLM (eval B) ρ₁) -
      Kraus.mapLM (A 0) (Kraus.mapLM (eval B) ρ₂)) ≤ _
    have hstep := traceNorm_map_sub_map_le_of_choi_domination (hA 0)
      (fun X hX => IsPositiveMap.map_isHermitian
        (fun Y hY => Kraus.transferMap_pos (A 0) hY) hX)
      hσ.isHermitian htr hε (hchoi 0)
      (Kraus.transferMap_pos (eval B) h₁)
      (Kraus.transferMap_pos (eval B) h₂)
      ((trace_transferMap_eval B hB ρ₁).trans h₁tr)
      ((trace_transferMap_eval B hB ρ₂).trans h₂tr)
    have htail := ih B hB (fun i => hchoi i.succ)
    calc _ ≤ (1 - ε) * traceNorm (Kraus.mapLM (eval B) ρ₁ -
        Kraus.mapLM (eval B) ρ₂) := hstep
      _ ≤ (1 - ε) * ((1 - ε) ^ n * traceNorm (ρ₁ - ρ₂)) :=
        mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hε1)
      _ = _ := by rw [pow_succ]; ring

end MPSChainTensor

end

section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace MPSPreparation

/-- The physical Gram matrix is the bond dimension times the transpose of the normalized
Choi matrix of the transfer map, with both indexed by the ordered pair of bond indices. -/
theorem gram_eq_smul_choi_transpose {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D)) :
    (physicalMatrix A)ᴴ * physicalMatrix A =
      (D : ℂ) • (ChoiRectangular.choiMatrix (Kraus.mapLM A)).transpose := by
  ext a b
  rw [conjTranspose_physicalMatrix_mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
    ChoiRectangular.choiMatrix_apply, MaximallyEntangled.omegaSlice_eq_single,
    MaximallyEntangled.omegaCoeff_eq_inv]
  rw [show Matrix.single b.2 a.2 (1 / (D : ℂ)) =
      (1 / (D : ℂ)) • Matrix.single b.2 a.2 1 by simp,
    map_smul, Matrix.smul_apply]
  simp only [smul_eq_mul]
  field_simp [NeZero.ne D]

/-- An ordered product of trace-preserving maps `E_i` whose residuals `E_i - e_i Tr(·) τ_i` are
completely positive differs from a completely positive map scaling the trace by `∏ (1 - e_i)` by
a single trace-and-prepare map. -/
private theorem exists_isCPMap_prod_eq_add_trace_smul {D : ℕ} : ∀ {M : ℕ}
    (E : Fin M → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (e : Fin M → ℝ)
    (τ : Fin M → Matrix (Fin D) (Fin D) ℂ), (∀ i, IsTracePreservingMap (E i)) →
    (∀ i, (τ i).trace = 1) →
    (∀ i, IsCPMap (E i - (e i : ℂ) • Matrix.tracePrepareMap (α := Fin D) (τ i))) →
    ∃ (Q : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (ω : Matrix (Fin D) (Fin D) ℂ), IsCPMap Q ∧
      (∀ X, (Q X).trace = ((∏ i, (1 - e i) : ℝ) : ℂ) * X.trace) ∧
      ∀ X, (List.ofFn E).prod X = Q X + X.trace • ω
  | 0, _, _, _, _, _, _ => ⟨1, 0, isCPMap_id, by simp, by simp⟩
  | M + 1, E, e, τ, hE, hτ, hcp => by
    obtain ⟨Q, ω, hQ, hQtr, hQω⟩ := exists_isCPMap_prod_eq_add_trace_smul
      (fun i => E i.succ) (fun i => e i.succ) (fun i => τ i.succ)
      (fun i => hE i.succ) (fun i => hτ i.succ) (fun i => hcp i.succ)
    refine ⟨_, E 0 ω + ((e 0 : ℂ) * (∏ i : Fin M, (1 - e i.succ) : ℝ)) • τ 0,
      (hcp 0).comp hQ, fun X => ?_, fun X => ?_⟩
    · rw [LinearMap.comp_apply, Matrix.trace_sub_smul_tracePrepareMap _ (hE 0) _ (hτ 0), hQtr,
        Fin.prod_univ_succ]
      push_cast
      ring
    · rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, hQω, map_add, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.tracePrepareMap_apply, hQtr, smul_add, smul_smul]
      rw [mul_comm X.trace, mul_assoc]
      abel

/-- **Gram bound from a completely positive residual.** If a completely positive map `Q`
scales traces by `t` and agrees with the chain transfer map on traceless matrices, the Gram
matrix of the chain lies within `2 D t` of the transported reference. -/
theorem norm_gram_sub_transport_le_of_residual {d D N : ℕ}
    (A : MPSChainTensor (Fin d) (Fin D) N) (Q : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (t : ℝ) (hQcp : IsCPMap Q) (hQtr : ∀ X, (Q X).trace = (t : ℂ) * X.trace)
    (hQzero : ∀ X, X.trace = 0 → Q X = Kraus.mapLM (MPSChainTensor.eval A) X)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    ‖(physicalMatrix (MPSChainTensor.eval A))ᴴ *
        physicalMatrix (MPSChainTensor.eval A) -
      (Kraus.mapLM (MPSChainTensor.eval A) ρ)ᵀ ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 2 * D * t := by
  classical
  have := Matrix.neZero_of_trace_eq_one hρtr
  let P := Matrix.tracePrepareMap (α := Fin D) (Q ρ)
  have hmaps : Kraus.mapLM (MPSChainTensor.eval A) -
      Matrix.tracePrepareMap (α := Fin D) (Kraus.mapLM (MPSChainTensor.eval A) ρ) =
        Q - P := by
    ext X : 1
    have h := hQzero (X - X.trace • ρ) (by rw [Matrix.trace_sub, Matrix.trace_smul, hρtr]; simp)
    simp only [map_sub, map_smul] at h
    simp only [LinearMap.sub_apply, Matrix.tracePrepareMap_apply, P]
    exact h.symm
  have hnorm (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
      (hT : (ChoiRectangular.choiMatrix T).PosSemidef)
      (htT : ∀ X, (T X).trace = (t : ℂ) * X.trace) :
      ‖(ChoiRectangular.choiMatrix T).transpose‖ ≤ t := by
    have ht := Matrix.trace_traceAdjointMap_mul T 1 1
    simp only [Matrix.mul_one, Matrix.one_mul] at ht
    have htc : (ChoiRectangular.choiMatrix T).trace = (t : ℂ) := by
      rw [ChoiRectangular.trace_choiMatrix, ht, htT, Matrix.trace_one, Fintype.card_fin]
      field_simp [NeZero.ne D]
    simpa only [Matrix.trace_transpose, htc, Complex.ofReal_re] using
      hT.transpose.l2_opNorm_le_trace_re
  have hQnorm := hnorm Q ((ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef Q).1 hQcp) hQtr
  have hPnorm := hnorm P (by
    dsimp only [P]
    rw [Matrix.choiMatrix_tracePrepareMap]
    exact ((hQcp.isPositiveMap ρ hρ).kronecker Matrix.PosSemidef.one).smul (by positivity))
    fun X => by simp only [P, Matrix.tracePrepareMap_apply, Matrix.trace_smul, hQtr, hρtr,
      smul_eq_mul, mul_one, mul_comm X.trace]
  have hlim (ω : Matrix (Fin D) (Fin D) ℂ) :
      (D : ℂ) • (ChoiRectangular.choiMatrix (Matrix.tracePrepareMap (α := Fin D) ω)).transpose =
        ωᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Matrix.choiMatrix_tracePrepareMap, Matrix.transpose_smul,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, smul_smul]
    simp [NeZero.ne D]
  have hgram : (physicalMatrix (MPSChainTensor.eval A))ᴴ *
      physicalMatrix (MPSChainTensor.eval A) -
      (Kraus.mapLM (MPSChainTensor.eval A) ρ)ᵀ ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ) =
      (D : ℂ) • ((ChoiRectangular.choiMatrix Q).transpose -
        (ChoiRectangular.choiMatrix P).transpose) := by
    rw [gram_eq_smul_choi_transpose, ← hlim, ← smul_sub, ← Matrix.transpose_sub]
    change (D : ℂ) • (ChoiRectangular.choiMatrixLinearMap _ -
      ChoiRectangular.choiMatrixLinearMap _).transpose = _
    rw [← map_sub, hmaps, map_sub, Matrix.transpose_sub]
    rfl
  rw [hgram, norm_smul, Complex.norm_natCast]
  have hb := norm_sub_le (ChoiRectangular.choiMatrix Q).transpose
    (ChoiRectangular.choiMatrix P).transpose
  nlinarith [Nat.cast_nonneg (α := ℝ) D]

/-- Actual blockwise Choi minorization gives a Gram bound relative to the transported
input density. The factors `1-ε_j` multiply. Only trace one is required of the minorizing matrices
for this algebraic bound; in particular density references may be singular and need not be
stationary or equal to one another. All Choi matrices are normalized by `1/D`. -/
theorem norm_gram_block_sub_transport_le_of_choi_domination
    {d D N M : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N)
    (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N)
    (ε : Fin M → ℝ)
    (τ : Fin M → Matrix (Fin D) (Fin D) ℂ)
    (hτtr : ∀ j, (τ j).trace = 1)
    (htp : ∀ j, IsTracePreservingMap (Kraus.mapLM (chainBlockTensor A hN j)))
    (hchoi : ∀ j, ChoiRectangular.choiMatrix (Kraus.mapLM (chainBlockTensor A hN j)) ≥
      ((ε j : ℂ) / D) • (τ j ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    ‖(physicalMatrix (MPSChainTensor.eval A))ᴴ *
        physicalMatrix (MPSChainTensor.eval A) -
      (Kraus.mapLM (MPSChainTensor.eval A) ρ)ᵀ ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 2 * D * ∏ j, (1 - ε j) := by
  let E : Fin M → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    fun j => Kraus.mapLM (chainBlockTensor A hN j)
  have hwhole : Kraus.mapLM (MPSChainTensor.eval A) = (List.ofFn E).prod := by
    rw [MPSChainTensor.transferMap_eval]
    change (List.ofFn fun i => Kraus.mapLM (A i)).prod =
      (List.ofFn fun j => Kraus.mapLM (chainBlockTensor A hN j)).prod
    simp only [chainBlockTensor, MPSChainTensor.transferMap_eval]
    exact prod_ofFn_blockSite ℓ hN (fun i => Kraus.mapLM (A i))
  obtain ⟨Q, ω, hQcp, hQtr, hQω⟩ := exists_isCPMap_prod_eq_add_trace_smul E ε τ htp hτtr
    fun i => Matrix.isCPMap_sub_smul_tracePrepareMap_of_choi_domination
      (E i) (τ i) (ε i) (hchoi i)
  refine norm_gram_sub_transport_le_of_residual A Q _ hQcp hQtr (fun X hX => ?_) ρ hρ hρtr
  rw [hwhole, hQω, hX, zero_smul, add_zero]

end MPSPreparation

end

section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace MPSPreparation

/-- **Uniform Gram and positive-part rates for an inhomogeneous chain.** Fix a faithful
state `σ` of trace one. There is `K`, depending only on `D` and `σ`, such that for any chain
partitioned into contiguous blocks of lengths at most `s > 0`, if those actual block maps
preserve trace, fix `σ`, and have normalized Choi matrices at least `(ε/D) (σ ⊗ I)`, the Gram
error is at most `2D (1 - ε)^(N/s)` and the positive-part error is at most
`K (1 - ε)^(N/s)`, for `0 ≤ ε ≤ 1`. Here `N/s` is integer division.

The hypotheses concern actual ordered block maps; they are quantitative assumptions,
not consequences of separate spectral gaps of the individual microscopic tensors. -/
theorem exists_norm_polarPos_chainBlockTensor_sub_le_of_choi_domination
    {D : ℕ} {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d N M : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N)
      (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N) (s : ℕ), 0 < s →
      (∀ k, ℓ k ≤ s) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ k, IsTracePreservingMap (Kraus.mapLM (chainBlockTensor A hN k))) →
      (∀ k, Kraus.mapLM (chainBlockTensor A hN k) σ = σ) →
      (∀ k, ChoiRectangular.choiMatrix (Kraus.mapLM (chainBlockTensor A hN k)) ≥
        ((ε : ℂ) / D) • (σ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))) →
      ‖(physicalMatrix (MPSChainTensor.eval A))ᴴ *
          physicalMatrix (MPSChainTensor.eval A) - σᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤
        2 * D * (1 - ε) ^ (N / s) ∧
      ‖Matrix.polarPos (physicalMatrix (MPSChainTensor.eval A)) -
          (CFC.sqrt σ)ᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ K * (1 - ε) ^ (N / s) := by
  classical
  have := Matrix.neZero_of_trace_eq_one htr
  have hpd : (σᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)).PosDef :=
    (Matrix.PosDef.transpose_iff.2 hσ).kronecker Matrix.PosDef.one
  obtain ⟨L, hL, hlip⟩ := hpd.isStrictlyPositive.exists_norm_sqrt_sub_sqrt_le
  refine ⟨L * (2 * D), by positivity,
    fun {d N M} A ℓ hN s hs hℓ ε hε hε1 hA hfix hchoi => ?_⟩
  let E : Fin M → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    fun j => Kraus.mapLM (chainBlockTensor A hN j)
  have hwhole : Kraus.mapLM (MPSChainTensor.eval A) = (List.ofFn E).prod := by
    rw [MPSChainTensor.transferMap_eval]
    change (List.ofFn fun i => Kraus.mapLM (A i)).prod =
      (List.ofFn fun j => Kraus.mapLM (chainBlockTensor A hN j)).prod
    simp only [chainBlockTensor, MPSChainTensor.transferMap_eval]
    exact prod_ofFn_blockSite ℓ hN (fun i => Kraus.mapLM (A i))
  have hfixed : Kraus.mapLM (MPSChainTensor.eval A) σ = σ := by
    rw [hwhole]
    have hp : ∀ Ts : List (Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)),
        (∀ T ∈ Ts, T σ = σ) → Ts.prod σ = σ := by
      intro Ts
      induction Ts with
      | nil => intro h; rfl
      | cons T Ts ih =>
        intro h
        change T (Ts.prod σ) = σ
        rw [ih fun S hS => h S (by simp [hS])]
        exact h T (by simp)
    exact hp _ fun T hT => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT
      exact hfix j
  let r : ℝ := 1 - ε
  have hbound := norm_gram_block_sub_transport_le_of_choi_domination A ℓ hN
    (fun _ => ε) (fun _ => σ) (fun _ => htr) hA hchoi σ hσ.posSemidef htr
  rw [hfixed, Fin.prod_const] at hbound
  have hNs : N ≤ M * s := by
    rw [← hN]
    calc ∑ k, ℓ k ≤ ∑ _ : Fin M, s := Finset.sum_le_sum (fun k _ => hℓ k)
      _ = M * s := by simp
  have hcount : N / s ≤ M := by
    calc N / s ≤ (M * s) / s := Nat.div_le_div_right hNs
      _ = M := Nat.mul_div_left M hs
  have hpow : r ^ M ≤ r ^ (N / s) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hε1) (sub_le_self 1 hε) hcount
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  refine ⟨hfinal, ?_⟩
  have hsqrt := hlip _
    (Matrix.posSemidef_conjTranspose_mul_self
      (physicalMatrix (MPSChainTensor.eval A))).nonneg
  rw [sqrt_transpose_kronecker_one hσ.posSemidef] at hsqrt
  exact hsqrt.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hfinal hL)

end MPSPreparation

end
