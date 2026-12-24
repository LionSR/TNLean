/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.CanonicalFixedPoint
public import TNLean.MPS.CanonicalForm.FixedPointApproximation.SecondOrderOverlap
public import TNLean.MPS.Preparation.BlockSum.OverlappingBlockGram
public import TNLean.MPS.Preparation.Polar.BondEmbedding
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap
import TNLean.MPS.Preparation.BlockSum.SectorCopyCoordinates
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Periodic vector and GHZ form of the limiting positive-part tensor

For a unit-weight, multiplicity-one direct sum `Aⁱ = ⊕ⱼ A_jⁱ` of normal left-canonical blocks
with faithful trace-one fixed points `σ_j`, the positive part `P_q` of the `q`-site blocked
physical matrix converges exponentially to `P_∞ = ∑ⱼ K_j ((√σ_j)ᵀ ⊗ 1) K_jᴴ`, where
`K_j = E_j ⊗ E_j` embeds the bond pairs of block `j` along `ι_j`
(`MPSTensor.exists_norm_polarPos_block_blockSum_sub_le`). The finite-`q` block form of
arXiv:2307.01696, eq. (S5), fails when distinct blocks overlap
(`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`), so the identification with the embedded
canonical pair sum holds at `P_∞`.

This file reads `P_∞` as `limitingPosTensor ι σ : MPTensor (Fin D × Fin D) (Fin D)` (matching
`ofPhysicalMatrixLM (blockSumPosLimit ι σ)` via `finProdFinEquiv`), computes its letters and
periodic vector on `M ≥ 1` sites, establishes its squared norm `b` and normalized `b^{-1/2}` GHZ
form `W^{⊗M} |χ_M(b^{-1/2})⟩`, and specializes the combined rate and GHZ statement to a
unit-weight, multiplicity-one `IsLeftCanonicalBNTPresentation`.

**Scope restriction (multiplicity one, unit weights):** weighted or repeated blocks require the
weight-dependent construction and corrected coefficients of
`TNLean.MPS.Preparation.BlockSum.CanonicalOneCopyState`. Documented in
`docs/paper-gaps/mswc24_ghz_form_local_orthogonality.tex`.

## Main declarations

* `MPSTensor.limitingPosTensor`, `MPSTensor.limitingPosTensor_apply`,
  `MPSTensor.limitingPosTensor_apply_embed`,
  `MPSTensor.exists_coords_of_limitingPosTensor_apply_ne_zero` — tensor definition, letter entries,
  and support.
* `MPSTensor.mpv_ofPhysicalMatrixLM_blockSumPosLimit`, `MPSTensor.mpv_limitingPosTensor`,
  `MPSTensor.mpv_limitingPosTensor_bondRegrouping_symm`,
  `MPSTensor.mpv_limitingPosTensor_eq_piKronecker_mulVec_ghzState` — periodic vector
  `∑ⱼ ⊗ₖ |ω_j⟩_{R_k L_{k+1}}` and unnormalized GHZ form.
* `MPSTensor.inner_embedPair_fixedPointPair`,
  `MPSTensor.isIsometry_pairIsometry_embedPair_fixedPointPair`,
  `MPSTensor.limitingPosTensor_norm_sq`, `MPSTensor.normalized_mpv_limitingPosTensor`,
  `MPSTensor.normalized_mpv_limitingPosTensor_norm_sq`,
  `MPSTensor.normalized_mpv_limitingPosTensor_eq_piKronecker_mulVec_ghzState` — pair isometry,
  norm `√b`, and normalized `b^{-1/2}` GHZ form.
* `MPSTensor.exists_norm_polarPos_block_blockSum_ghz`,
  `MPSTensor.SectorDecomposition.toTensor_eq_blockSum_one`,
  `MPSTensor.IsLeftCanonicalBNTPresentation.exists_norm_polarPos_block_toTensor_ghz` — combined
  polar convergence and canonical BNT specialization.

## References

* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*,
  arXiv:2307.01696, eq. (19) and Supplemental Material, eqs. (S2)–(S7).
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Matrix QuantumCircuit

namespace MPSTensor

variable {d D b : ℕ} {Dj : Fin b → ℕ}

/-! ### The limiting positive-part tensor and its letters -/

/-- The limiting positive part `P_∞ = ∑ⱼ K_j ((√σ_j)ᵀ ⊗ 1) K_jᴴ` read as a matrix product tensor
with physical alphabet `Fin D × Fin D` and virtual index `Fin D`, obtained from
`ofPhysicalMatrixLM (blockSumPosLimit ι σ)` via `finProdFinEquiv`.

arXiv:2307.01696, Supplemental Material, eq. (S5) in the `q → ∞` limit for unit weights and
multiplicity one, read as a tensor on the bond-pair physical space `ℂ^D ⊗ ℂ^D`. -/
noncomputable def limitingPosTensor (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) :
    MPTensor (Fin D × Fin D) (Fin D) :=
  fun p => ofPhysicalMatrixLM (blockSumPosLimit ι σ) (finProdFinEquiv p)

private theorem pairEmbedding_mul_transpose_kronecker_one_mul_conj {D' : ℕ}
    (ι : Fin D' → Fin D) (X : Matrix (Fin D') (Fin D') ℂ) :
    pairEmbedding ι * (Xᵀ ⊗ₖ (1 : Matrix (Fin D') (Fin D') ℂ)) * (pairEmbedding ι)ᴴ =
      (embeddedBlockState ι X)ᵀ ⊗ₖ (coordEmbedding ι * (coordEmbedding ι)ᴴ) := by
  rw [pairEmbedding, embeddedBlockState, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_mul,
    conjTranspose_coordEmbedding, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

private theorem conjTranspose_coordEmbedding_mul_single_mul_self {D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) (a c : Fin D') :
    (coordEmbedding ι)ᴴ * Matrix.single (ι a) (ι c) (1 : ℂ) * coordEmbedding ι =
      Matrix.single a c (1 : ℂ) := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (ι a)]
  · rw [Matrix.single_mul_apply_same, one_mul, conjTranspose_coordEmbedding, transpose_apply]
    simp only [coordEmbedding, of_apply, Matrix.single_apply, hι.eq_iff]
    by_cases hu : a = u <;> by_cases hv : c = v <;> simp [hu, hv]
  · intro x _ hx; rw [Matrix.single_mul_apply_of_ne (h := hx), mul_zero]
  · simp

private theorem conjTranspose_coordEmbedding_mul_single_mul_eq_zero {D' : ℕ} (ι : Fin D' → Fin D)
    {p_L p_R : Fin D} (hp : p_L ∉ Set.range ι ∨ p_R ∉ Set.range ι) :
    (coordEmbedding ι)ᴴ * Matrix.single p_L p_R (1 : ℂ) * coordEmbedding ι = 0 := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single p_L]
  · rw [Matrix.single_mul_apply_same, one_mul, conjTranspose_coordEmbedding, transpose_apply,
      Matrix.zero_apply]
    simp only [coordEmbedding, of_apply]
    rcases hp with hL | hR
    · simp [show p_L ≠ ι u from fun h => hL ⟨u, h.symm⟩]
    · simp [show p_R ≠ ι v from fun h => hR ⟨v, h.symm⟩]
  · intro x _ hx; rw [Matrix.single_mul_apply_of_ne (h := hx), mul_zero]
  · simp

private noncomputable def blockPosLimitSummand (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) (j : Fin b) :
    MPSTensor (D * D) (Dj j) :=
  fun i => CFC.sqrt (σ j) * ((coordEmbedding (ι j))ᴴ *
    Matrix.single (virtualPairEquiv D i).1 (virtualPairEquiv D i).2 (1 : ℂ) *
    coordEmbedding (ι j))

private theorem ofPhysicalMatrixLM_blockSumPosLimit_eq_blockSum
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) :
    ofPhysicalMatrixLM (blockSumPosLimit ι σ) =
      blockSum (blockPosLimitSummand ι σ) ι (fun _ => 1) := by
  funext i; ext a c
  change blockSumPosLimit ι σ (virtualPairEquiv D i) (a, c) = _
  rw [blockSumPosLimit, Matrix.sum_apply, blockSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairEmbedding_mul_transpose_kronecker_one_mul_conj, one_smul,
    transpose_kronecker_apply_eq_mul_single_mul]
  simp only [embeddedBlockState, blockPosLimitSummand, Matrix.mul_assoc]

/-- **Explicit letter formula.** The `(l, r)` entry of `limitingPosTensor ι σ (p_L, p_R)` is
`∑ⱼ (E_j √σ_j E_jᴴ)_{l, p_L} (E_j E_jᴴ)_{p_R, r}`: the left virtual leg `l` couples to the left
physical leg `p_L` through `√σ_j`, while the right physical leg `p_R` is wired to the right
virtual leg `r` inside block `j`. -/
theorem limitingPosTensor_apply (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) (p_L p_R l r : Fin D) :
    limitingPosTensor ι σ (p_L, p_R) l r =
      ∑ j, embeddedBlockState (ι j) (CFC.sqrt (σ j)) l p_L *
        (coordEmbedding (ι j) * (coordEmbedding (ι j))ᴴ) p_R r := by
  change blockSumPosLimit ι σ (finProdFinEquiv.symm (finProdFinEquiv (p_L, p_R))) (l, r) = _
  rw [Equiv.symm_apply_apply, blockSumPosLimit, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairEmbedding_mul_transpose_kronecker_one_mul_conj, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]

/-- **On-block letter evaluation.** For injective `ι_j` with disjoint ranges, the letter of
`limitingPosTensor ι σ` at `(ι_j a, ι_j c)` on virtual coordinates `(ι_j u, ι_j v)` of block `j`
is `(√σ_j)_{u a}` when `v = c` and `0` otherwise. -/
theorem limitingPosTensor_apply_embed {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    (j : Fin b) (u v a c : Fin (Dj j)) :
    limitingPosTensor ι σ (ι j a, ι j c) (ι j u) (ι j v) =
      if v = c then CFC.sqrt (σ j) u a else 0 := by
  rw [limitingPosTensor_apply, Finset.sum_eq_single j]
  · rw [embeddedBlockState, coordEmbedding_mul_mul_conjTranspose_apply_self (hι j)]
    have h1 := coordEmbedding_mul_mul_conjTranspose_apply_self (hι j)
      (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) c v
    rw [Matrix.mul_one] at h1
    rw [h1, Matrix.one_apply]
    by_cases h : v = c <;> simp [h, eq_comm]
  · intro j' _ hj'
    rw [embeddedBlockState, coordEmbedding_mul_mul_conjTranspose_apply_eq_zero]
    · simp
    · exact Or.inl fun ⟨x, hx⟩ => hdisj j' j hj' x u hx
  · simp

/-- **Support of the letters.** If `limitingPosTensor ι σ (p_L, p_R) l r ≠ 0`, then all four
indices lie in a single block `j`, with `r = p_R = ι_j c`. -/
theorem exists_coords_of_limitingPosTensor_apply_ne_zero
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {p_L p_R l r : Fin D} (h : limitingPosTensor ι σ (p_L, p_R) l r ≠ 0) :
    ∃ (j : Fin b) (u a c : Fin (Dj j)),
      l = ι j u ∧ p_L = ι j a ∧ p_R = ι j c ∧ r = ι j c := by
  rw [limitingPosTensor_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hlL : l ∈ Set.range (ι j) ∧ p_L ∈ Set.range (ι j) := by
    by_contra hnot
    exact left_ne_zero_of_mul hj
      (coordEmbedding_mul_mul_conjTranspose_apply_eq_zero _ _ (not_and_or.1 hnot))
  obtain ⟨u, hu⟩ := hlL.1
  obtain ⟨a, ha⟩ := hlL.2
  have h2 := right_ne_zero_of_mul hj
  rw [Matrix.mul_apply] at h2
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  rw [conjTranspose_coordEmbedding, transpose_apply] at hc
  simp only [coordEmbedding, of_apply] at hc
  refine ⟨j, u, a, c, hu.symm, ha.symm, ?_, ?_⟩ <;> (by_contra hne; simp [hne] at hc)

/-! ### Exact periodic-vector identification and GHZ form -/

section Identification

variable {ι : (j : Fin b) → Fin (Dj j) → Fin D}

private theorem mpv_blockPosLimitSummand (hι : ∀ j, Function.Injective (ι j))
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    (j : Fin b) {M : ℕ} (hM : M ≠ 0) (τ : Fin M → Fin (D * D)) :
    mpv (blockPosLimitSummand ι σ j) τ =
      pairProductState (embedPair (ι j) (fixedPointPair (σ j)))
        (fun k => finProdFinEquiv.symm (τ k)) := by
  have : NeZero M := ⟨hM⟩
  set c : Fin M → Fin D × Fin D := fun k => finProdFinEquiv.symm (τ k)
  by_cases hc : ∀ k : Fin M, (c k).1 ∈ Set.range (ι j) ∧ (c k).2 ∈ Set.range (ι j)
  · choose u hu using fun k => (hc k).1
    choose v hv using fun k => (hc k).2
    set c₀ : Fin M → Fin (Dj j) × Fin (Dj j) := fun k => (u k, v k)
    have hck : ∀ k, c k = (ι j (c₀ k).1, ι j (c₀ k).2) := fun k =>
      Prod.ext (hu k).symm (hv k).symm
    have hletter : ∀ k, blockPosLimitSummand ι σ j (τ k) =
        fixedPointTensor (σ j) (finProdFinEquiv (c₀ k)) := fun k => by
      change CFC.sqrt (σ j) *
        ((coordEmbedding (ι j))ᴴ * Matrix.single (c k).1 (c k).2 (1 : ℂ) * coordEmbedding (ι j)) = _
      rw [hck k, conjTranspose_coordEmbedding_mul_single_mul_self (hι j),
        fixedPointTensor_finProdFinEquiv]
    have heval : Kraus.evalWord (blockPosLimitSummand ι σ j) (List.ofFn τ) =
        Kraus.evalWord (fixedPointTensor (σ j)) (List.ofFn fun k => finProdFinEquiv (c₀ k)) := by
      rw [evalWord_ofFn_eq_prod, evalWord_ofFn_eq_prod]
      exact congrArg List.prod (congrArg List.ofFn (funext hletter))
    calc mpv (blockPosLimitSummand ι σ j) τ
        = mpv (fixedPointTensor (σ j)) (fun k => finProdFinEquiv (c₀ k)) := by
          simp only [mpv_eq, coeff_eq, heval]
      _ = pairProductState (fixedPointPair (σ j)) c₀ := by
          rw [mpv_fixedPointTensor]; simp only [Equiv.symm_apply_apply]
      _ = pairProductState (embedPair (ι j) (fixedPointPair (σ j))) c := by
          rw [← pairProductState_embedPair (hι j) (fixedPointPair (σ j)) c₀]
          exact congrArg _ (funext fun k => (hck k).symm)
  · push Not at hc
    obtain ⟨k, hk⟩ := hc
    have hk' : (c k).1 ∉ Set.range (ι j) ∨ (c k).2 ∉ Set.range (ι j) :=
      by_cases (p := (c k).1 ∈ Set.range (ι j)) (fun h1 => Or.inr (hk h1)) Or.inl
    have hzero : blockPosLimitSummand ι σ j (τ k) = 0 := by
      change CFC.sqrt (σ j) *
        ((coordEmbedding (ι j))ᴴ * Matrix.single (c k).1 (c k).2 (1 : ℂ) * coordEmbedding (ι j)) = 0
      rw [conjTranspose_coordEmbedding_mul_single_mul_eq_zero (ι j) hk', Matrix.mul_zero]
    have hL : mpv (blockPosLimitSummand ι σ j) τ = 0 := by
      rw [mpv_eq, coeff_eq, evalWord_ofFn_eq_prod, List.prod_eq_zero]
      · exact Matrix.trace_zero _ _
      · exact List.mem_ofFn.2 ⟨k, hzero⟩
    have hR : pairProductState (embedPair (ι j) (fixedPointPair (σ j))) c = 0 := by
      rw [pairProductState]
      rcases hk' with hL' | hR'
      · refine Finset.prod_eq_zero (Finset.mem_univ ((finRotate M).symm k)) ?_
        exact embedPair_eq_zero _ (Or.inr (by simpa only [Equiv.apply_symm_apply] using hL'))
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (embedPair_eq_zero _ (Or.inl hR'))
    rw [hL, hR]

variable (hι : ∀ j, Function.Injective (ι j))
  (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
include hι hdisj

/-- **Periodic vector of `ofPhysicalMatrixLM (blockSumPosLimit ι σ)`.** On any ring of `M ≥ 1`
sites, the unnormalized periodic vector in `Fin (D * D)` physical coordinates equals
`∑ⱼ ⊗ₖ |ω_j⟩_{R_k L_{k+1}}` (arXiv:2307.01696, eq. (19) and eqs. (S5)–(S7) at `q → ∞`;
`docs/paper-gaps/mswc24_ghz_form_local_orthogonality.tex`). -/
theorem mpv_ofPhysicalMatrixLM_blockSumPosLimit
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) (τ : Fin M → Fin (D * D)) :
    mpv (ofPhysicalMatrixLM (blockSumPosLimit ι σ)) τ =
      nonNormalFixedPointState (fun _ : Fin b => 1)
        (fun j => embedPair (ι j) (fixedPointPair (σ j)))
        (fun k => finProdFinEquiv.symm (τ k)) := by
  rw [ofPhysicalMatrixLM_blockSumPosLimit_eq_blockSum, mpv_blockSum hι hdisj _ hM,
    nonNormalFixedPointState]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, one_mul, one_mul, mpv_blockPosLimitSummand hι σ j hM τ]

/-- **Periodic vector of `limitingPosTensor ι σ`.** On any ring of `M ≥ 1` sites, the
unnormalized periodic vector on physical-pair configurations `c : Fin M → Fin D × Fin D` equals
`∑ⱼ ⊗ₖ |ω_j⟩_{R_k L_{k+1}}`. -/
theorem mpv_limitingPosTensor
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) (c : Fin M → Fin D × Fin D) :
    mpv (limitingPosTensor ι σ) c =
      nonNormalFixedPointState (fun _ : Fin b => 1)
        (fun j => embedPair (ι j) (fixedPointPair (σ j))) c := by
  change mpv (Kraus.reindexPhysical finProdFinEquiv
    (ofPhysicalMatrixLM (blockSumPosLimit ι σ))) c = _
  rw [mpv_reindexPhysical, mpv_ofPhysicalMatrixLM_blockSumPosLimit hι hdisj σ hM]
  simp only [Equiv.symm_apply_apply]

/-- In the cyclic bond coordinates `R_k L_{k+1}` of `bondRegrouping`, the unnormalized periodic
vector of `limitingPosTensor ι σ` on `M ≥ 1` sites is `∑ⱼ ∏ₖ ω_j(p k)`. -/
theorem mpv_limitingPosTensor_bondRegrouping_symm
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) (p : Fin M → Fin D × Fin D) :
    mpv (limitingPosTensor ι σ) ((bondRegrouping M D).symm p) =
      ∑ j : Fin b, ∏ k : Fin M, embedPair (ι j) (fixedPointPair (σ j)) (p k) := by
  rw [mpv_limitingPosTensor hι hdisj σ hM, nonNormalFixedPointState_bondRegrouping_symm]
  simp only [one_mul]

/-- In bond coordinates, the unnormalized periodic vector of `limitingPosTensor ι σ` on `M ≥ 1`
sites equals `W^{⊗M} ∑ⱼ |j⟩^{⊗M}` with `W = pairIsometry`. -/
theorem mpv_limitingPosTensor_eq_piKronecker_mulVec_ghzState
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) (p : Fin M → Fin D × Fin D) :
    mpv (limitingPosTensor ι σ) ((bondRegrouping M D).symm p) =
      ((Matrix.piKronecker fun _ : Fin M ↦
          pairIsometry (fun j => embedPair (ι j) (fixedPointPair (σ j)))) *ᵥ
        ghzState (fun _ : Fin b => (1 : ℂ))) p := by
  rw [mpv_limitingPosTensor hι hdisj σ hM, nonNormalFixedPointState_eq_piKronecker_mulVec_ghzState]

/-- The embedded fixed-point pairs `ω_j = (E_j ⊗ E_j) vec(√σ_j)` are orthonormal when each
`σ_j ≥ 0` has trace one (arXiv:2307.01696, after eq. (S7)). -/
theorem inner_embedPair_fixedPointPair
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1) (j j' : Fin b) :
    ∑ p, star (embedPair (ι j) (fixedPointPair (σ j)) p) *
        embedPair (ι j') (fixedPointPair (σ j')) p =
      if j = j' then 1 else 0 := by
  split_ifs with h
  · subst h; rw [inner_embedPair_self (hι j), fixedPointPair_norm_sq (hσ j), htr j]
  · exact inner_embedPair_eq_zero_of_disjoint (hdisj j j' h) _ _

/-- The pair map `W : |j⟩ ↦ |ω_j⟩` built from the embedded fixed-point pairs is an isometry
(arXiv:2307.01696, the paragraph after eq. (19)). -/
theorem isIsometry_pairIsometry_embedPair_fixedPointPair
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1) :
    (pairIsometry (fun j => embedPair (ι j) (fixedPointPair (σ j)))).IsIsometry :=
  isIsometry_pairIsometry (inner_embedPair_fixedPointPair hι hdisj hσ htr)

/-- **Squared norm of the unnormalized periodic vector.** For `σ_j ≥ 0` of trace one and
`M ≥ 1` sites, the periodic vector of `limitingPosTensor ι σ` has squared norm `b`. -/
theorem limitingPosTensor_norm_sq
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1)
    {M : ℕ} (hM : M ≠ 0) :
    ∑ c : Fin M → Fin D × Fin D,
      star (mpv (limitingPosTensor ι σ) c) * mpv (limitingPosTensor ι σ) c = (b : ℂ) := by
  simp_rw [mpv_limitingPosTensor hι hdisj σ hM]
  rw [nonNormalFixedPointState_norm_sq_eq_sum hM _ (inner_embedPair_fixedPointPair hι hdisj hσ htr)]
  simp

/-- Scaling the periodic vector of `limitingPosTensor ι σ` by `b^{-1/2}` yields the fixed-point
state with uniform amplitudes `α_j = b^{-1/2}`. -/
theorem normalized_mpv_limitingPosTensor
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) :
    ((Real.sqrt b : ℂ)⁻¹) • (mpv (limitingPosTensor ι σ) (N := M)) =
      nonNormalFixedPointState (fun _ : Fin b => (Real.sqrt b : ℂ)⁻¹)
        (fun j => embedPair (ι j) (fixedPointPair (σ j))) := by
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, mpv_limitingPosTensor hι hdisj σ hM,
    nonNormalFixedPointState, one_mul, Finset.mul_sum]

/-- **Unit normalization.** For `b ≥ 1`, `M ≥ 1`, and trace-one positive semidefinite `σ_j`,
`b^{-1/2}` times the periodic vector of `limitingPosTensor ι σ` is a unit vector. -/
theorem normalized_mpv_limitingPosTensor_norm_sq
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1)
    (hb : 0 < b) {M : ℕ} (hM : M ≠ 0) :
    ∑ c : Fin M → Fin D × Fin D,
      star ((((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) c) *
        (((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) c = 1 := by
  rw [normalized_mpv_limitingPosTensor hι hdisj σ hM,
    nonNormalFixedPointState_norm_sq_eq_sum hM _ (inner_embedPair_fixedPointPair hι hdisj hσ htr)]
  have hterm : star ((Real.sqrt b : ℂ)⁻¹) * (Real.sqrt b : ℂ)⁻¹ = (b : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← _root_.mul_inv_rev,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg b), Complex.ofReal_natCast]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hb.ne')

/-- **Normalized GHZ form of the limiting positive-part tensor.** In bond coordinates on `M ≥ 1`
sites, `b^{-1/2}` times the periodic vector of `limitingPosTensor ι σ` equals
`W^{⊗M} |χ_M(b^{-1/2})⟩` (arXiv:2307.01696, eq. (19) and the paragraph following it, for unit
weights and multiplicity one). -/
theorem normalized_mpv_limitingPosTensor_eq_piKronecker_mulVec_ghzState
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    {M : ℕ} (hM : M ≠ 0) (p : Fin M → Fin D × Fin D) :
    (((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) ((bondRegrouping M D).symm p) =
      ((Matrix.piKronecker fun _ : Fin M ↦
          pairIsometry (fun j => embedPair (ι j) (fixedPointPair (σ j)))) *ᵥ
        ghzState (fun _ : Fin b => (Real.sqrt b : ℂ)⁻¹)) p := by
  rw [normalized_mpv_limitingPosTensor hι hdisj σ hM,
    nonNormalFixedPointState_eq_piKronecker_mulVec_ghzState]

end Identification

/-! ### Convergence of the positive part and canonical BNT specialization -/

open scoped Matrix.Norms.L2Operator in
/-- **Limiting positive part and GHZ form for a unit-weight direct sum.** Combines exponential
convergence `‖P_q - P_∞‖ ≤ K e^{-γ q/ξ}` (`exists_norm_polarPos_block_blockSum_sub_le`) with the
pair isometry, exact periodic-vector identification, and normalized `b^{-1/2}` GHZ form
`W^{⊗M} |χ_M(b^{-1/2})⟩` on `M ≥ 1` sites
(`docs/paper-gaps/mswc24_ghz_form_local_orthogonality.tex`). -/
theorem exists_norm_polarPos_block_blockSum_ghz
    {Aj : (j : Fin b) → MPSTensor d (Dj j)} {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ} (hl : ‖lam₂‖ < 1)
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) (hb : 0 < b) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, q ≠ 0 →
      ‖Matrix.polarPos (physicalMatrix (Kraus.block (blockSum Aj ι fun _ => 1) q)) -
        blockSumPosLimit ι σ‖ ≤ K * Real.exp (-γ / correlationLength lam₂) ^ q) ∧
    (pairIsometry (fun j => embedPair (ι j) (fixedPointPair (σ j)))).IsIsometry ∧
    ∀ M : ℕ, M ≠ 0 →
      (∀ c : Fin M → Fin D × Fin D,
        mpv (limitingPosTensor ι σ) c =
          nonNormalFixedPointState (fun _ : Fin b => 1)
            (fun j => embedPair (ι j) (fixedPointPair (σ j))) c) ∧
      (∑ c : Fin M → Fin D × Fin D,
        star ((((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) c) *
          (((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) c = 1) ∧
      ∀ p : Fin M → Fin D × Fin D,
        (((Real.sqrt b : ℂ)⁻¹) • mpv (limitingPosTensor ι σ)) ((bondRegrouping M D).symm p) =
          ((Matrix.piKronecker fun _ : Fin M ↦
              pairIsometry (fun j => embedPair (ι j) (fixedPointPair (σ j)))) *ᵥ
            ghzState (fun _ : Fin b => (Real.sqrt b : ℂ)⁻¹)) p := by
  have hσs : ∀ j, (σ j).PosSemidef := fun j => (hσ j).posSemidef
  refine ⟨exists_norm_polarPos_block_blockSum_sub_le hι hdisj hN hA hσ htr hfix hl hlam hmix hγ0 hγ,
    isIsometry_pairIsometry_embedPair_fixedPointPair hι hdisj hσs htr, fun M hM =>
    ⟨mpv_limitingPosTensor hι hdisj σ hM,
      normalized_mpv_limitingPosTensor_norm_sq hι hdisj hσs htr hb hM,
      normalized_mpv_limitingPosTensor_eq_piKronecker_mulVec_ghzState hι hdisj σ hM⟩⟩

/-- A multiplicity-one, unit-weight sector decomposition is the unit-weight `blockSum` of its
basis blocks on its canonical copy coordinates (arXiv:2307.01696, eq. (S2) with `m_j = 1`,
`μ_{j,1} = 1`). -/
theorem SectorDecomposition.toTensor_eq_blockSum_one (P : SectorDecomposition (Fin d))
    (hmult : ∀ j, P.copies j = 1) (hw : ∀ j k, P.weight j k = 1)
    (κ : (j : Fin P.basisCount) → Fin (P.copies j)) :
    P.toTensor = blockSum P.basis (fun j => P.copyCoord j (κ j)) (fun _ => 1) := by
  rw [P.toTensor_eq_repeatedBlockSum]
  funext i
  simp only [repeatedBlockSum, blockSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (κ j)]
  · change P.weight j (κ j) • _ = _; rw [hw j (κ j)]
  · intro k _ hk; exact absurd (Fin.ext (by have := hmult j; omega)) hk
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **Canonical BNT specialization (multiplicity one, unit weights).** For a left-canonical BNT
presentation `P` with `m_j = 1` and `μ_{j,1} = 1`, without supplying stationary matrices or
mixed-transfer bounds: the blocked positive part `P_q` of `P.toTensor` converges exponentially to
`P_∞ = blockSumPosLimit (P.copyCoord · (κ ·)) h.basisFixedPoint`, the canonical pair map `W` is an
isometry, and on every ring of `M ≥ 1` sites `limitingPosTensor` generates the embedded canonical
pair sum whose `b^{-1/2}` normalization is the unit-norm GHZ state `W^{⊗M} |χ_M(b^{-1/2})⟩`.

Resolves `docs/paper-gaps/mswc24_ghz_form_local_orthogonality.tex` in the corrected limiting
unit-weight multiplicity-one scope (arXiv:2307.01696, eq. (19) and eqs. (S2)–(S7)). -/
theorem IsLeftCanonicalBNTPresentation.exists_norm_polarPos_block_toTensor_ghz
    {P : SectorDecomposition (Fin d)} (h : IsLeftCanonicalBNTPresentation P)
    (hmult : ∀ j, P.copies j = 1) (hw : ∀ j k, P.weight j k = 1)
    (κ : (j : Fin P.basisCount) → Fin (P.copies j))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, q ≠ 0 →
        ‖Matrix.polarPos (physicalMatrix (Kraus.block P.toTensor q)) -
          blockSumPosLimit (fun j => P.copyCoord j (κ j)) h.basisFixedPoint‖ ≤
          K * Real.exp (-γ / correlationLength (t : ℂ)) ^ q) ∧
      (pairIsometry (h.basisFixedPointPair κ)).IsIsometry ∧
      ∀ M : ℕ, M ≠ 0 →
        (∀ c : Fin M → Fin P.totalDim × Fin P.totalDim,
          mpv (limitingPosTensor (fun j => P.copyCoord j (κ j)) h.basisFixedPoint) c =
            nonNormalFixedPointState (fun _ : Fin P.basisCount => 1)
              (h.basisFixedPointPair κ) c) ∧
        (∑ c : Fin M → Fin P.totalDim × Fin P.totalDim,
          star ((((Real.sqrt P.basisCount : ℂ)⁻¹) •
            mpv (limitingPosTensor (fun j => P.copyCoord j (κ j)) h.basisFixedPoint)) c) *
            (((Real.sqrt P.basisCount : ℂ)⁻¹) •
              mpv (limitingPosTensor (fun j => P.copyCoord j (κ j)) h.basisFixedPoint)) c = 1) ∧
        ∀ p : Fin M → Fin P.totalDim × Fin P.totalDim,
          (((Real.sqrt P.basisCount : ℂ)⁻¹) •
            mpv (limitingPosTensor (fun j => P.copyCoord j (κ j)) h.basisFixedPoint))
              ((bondRegrouping M P.totalDim).symm p) =
            ((Matrix.piKronecker fun _ : Fin M ↦ pairIsometry (h.basisFixedPointPair κ)) *ᵥ
              ghzState (fun _ : Fin P.basisCount => (Real.sqrt P.basisCount : ℂ)⁻¹)) p := by
  have : NeZero P.basisCount := ⟨h.basisCount_pos.ne'⟩
  have hD : ∀ j, NeZero (P.basisDim j) := fun j => ⟨(h.basis_dim_pos j).ne'⟩
  have hmix_lt : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (P.basis j) (P.basis j')) μ' → ‖μ'‖ < 1 := by
    intro j j' hne μ' hμ'
    have := hD j
    have := hD j'
    refine mixedMap_eigenvalue_norm_lt_one_of_normal_inequivalent (P.basis j) (P.basis j')
      (h.basis_isNormal j) (h.basis_isNormal j') (h.basis_left_canonical j)
      (h.basis_left_canonical j') ?_ hμ'
    intro hdim
    simpa only [eqRec_eq_cast] using h.basis_distinct j j' hne hdim
  obtain ⟨t, ht0, ht1, hlam, hmix⟩ := MPSPreparation.exists_forall_eigenvalue_norm_le_of_mixed
    h.basis_isNormal h.basis_left_canonical hD hmix_lt
  have hnt : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact ht1
  have hres := exists_norm_polarPos_block_blockSum_ghz
    (ι := fun j => P.copyCoord j (κ j)) (Aj := P.basis) (σ := h.basisFixedPoint)
    (fun j => P.copyCoord_injective j (κ j))
    (fun j j' hne a a' => P.copyCoord_ne_of_ne hne (κ j) (κ j') a a')
    h.basis_isNormal h.basis_left_canonical
    (fun j => (h.basisFixedPoint_spec j).1) (fun j => (h.basisFixedPoint_spec j).2.1)
    (fun j => (h.basisFixedPoint_spec j).2.2.1) hnt hlam hmix hγ0 hγ h.basisCount_pos
  rw [← P.toTensor_eq_blockSum_one hmult hw κ] at hres
  exact ⟨t, ht0, ht1, hres⟩

end MPSTensor
