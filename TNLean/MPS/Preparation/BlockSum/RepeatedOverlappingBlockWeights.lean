/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.RelativePositivePart
public import TNLean.MPS.CanonicalForm.FixedPointApproximation.SecondOrderOverlap
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockError
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
import TNLean.MPS.Preparation.BlockSum.DiagonalPolar
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockGram

/-!
# Overlaps of the corrected state for repeated blocks with overlapping states

Malz, Styliaris, Wei, and Cirac (arXiv:2307.01696, Supplemental Material, Lemma 1'(ii)) bound the
error of the approximating state of eq. (S7) for a tensor
`Aⁱ = ⊕ⱼ diag(μ_{j,1}, …, μ_{j,m_j}) ⊗ A_jⁱ` that is not normal. For `m_j ≥ 2` the fixed-point
state of eq. (S7) is replaced by the corrected state `∑ⱼ αⱼ L_j^{⊗M} |Ω_j⟩`
(`TNLean.MPS.Preparation.BlockSum.RepeatedBlockSum`). This file proves the steps of the error
bound that are exact identities or norm bounds, for all nonzero complex weights:

* after `V^{⊗M}` the overlap of the corrected state with the target is `∑ⱼ conj(αⱼ) zⱼ` with
  `zⱼ = ⟨Ω_j|φ_M(L_jᴴ P)⟩` (`sum_star_copyApproxVector_mul_mpv`), and the approximating vector has
  norm at most one (`sum_norm_sq_copyApproxVector_le`), so normalizing it can only increase the
  overlap;
* the tensor read from `L_jᴴ P` is the direct sum over the copies `(j', k)` of the tensors read
  from the blocks `L_jᴴ P C⁻¹ L_{j'}` with the weights `μ_{j',k}^q`
  (`ofPhysicalMatrixLM_conjTranspose_copyIsometry_mul_polarPos`), so

  `zⱼ = ∑_{j'} β_{j'} w_{jj'}`,  `w_{jj'} = ⟨Ω_j|φ_M(L_jᴴ P C⁻¹ L_{j'})⟩`,  `βⱼ = ∑ₖ μ_{j,k}^N`

  (`mpvOverlap_conjTranspose_copyIsometry_mul_polarPos`).

The blocks `L_jᴴ P C⁻¹ L_{j'}` are close to `δ_{jj'} ((√σ_j)ᵀ ⊗ 1)` uniformly in the weights
(`exists_norm_relativeRow_sub_le`), so the error of the approximating state does not depend on the
size of the weights: this is
`MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum` in
`TNLean.MPS.Preparation.BlockSum.RepeatedSecondOrderBlockError`.

**Local fix (corrected fixed-point state):** The approximating state is the corrected state
`V^{⊗M} ∑ⱼ αⱼ L_j^{⊗M} |Ω_j⟩`, not the state of eq. (S7), which fails for `m_j ≥ 2`. Documented
in `docs/paper-gaps/mswc24_repeated_block_corrected_state.tex`.

## Main declarations

* `MPSTensor.sum_star_copyApproxVector_mul_mpv` — the unnormalized overlap after `V^{⊗M}`.
* `MPSTensor.sum_norm_sq_copyApproxVector_le` — the corrected approximating vector has norm at
  most one.
* `MPSTensor.CopyWeights.pow` — the weights `μ_{j,k}^q` of the copies on `q` sites.
* `MPSTensor.ofPhysicalMatrixLM_mul_conjTranspose_pairEmbedding` — the letters of a row placed
  on one copy.
* `MPSTensor.conjTranspose_copyIsometry_mul_polarPos_eq_sum` — the row `L_jᴴ P` as a sum over the
  copies.
* `MPSTensor.ofPhysicalMatrixLM_conjTranspose_copyIsometry_mul_polarPos` — the tensor read from
  `L_jᴴ P` is the direct sum over the copies of the tensors read from `L_jᴴ P C⁻¹ L_{j'}`.
* `MPSTensor.mpvOverlap_conjTranspose_copyIsometry_mul_polarPos` — `zⱼ = ∑_{j'} β_{j'} w_{jj'}`.

## References

* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*,
  arXiv:2307.01696, Supplemental Material, eqs. (S2)–(S12) and Lemma 1'(ii)
  (`eq:fid_err_gen_non_normal`).
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators NNReal ENNReal
open Matrix

namespace MPSTensor

variable {d D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ}

/-! ### The overlap of the corrected state -/

/-- Applying `Wᴴ^{⊗M}` on the physical legs of the positive part: the tensor read from `Wᴴ P` is
the positive part with `Wᴴ` applied to its physical leg. -/
private theorem ofPhysicalMatrixLM_mul_polarPos {α : Type*} [Fintype α] {D' : ℕ}
    (B : MPTensor α (Fin D))
    (W : Matrix (Fin D × Fin D) (Fin D' × Fin D') ℂ) :
    ofPhysicalMatrixLM (Wᴴ * Matrix.polarPos (physicalMatrix B)) =
      rotatePhysical (Wᴴ.submatrix (virtualPairEquiv D') (virtualPairEquiv D))
        (polarPosTensor B) := by
  refine physicalMatrix_injective ?_
  rw [physicalMatrix_rotatePhysical]
  change (Wᴴ * Matrix.polarPos (physicalMatrix B)).submatrix (virtualPairEquiv D') id =
    Wᴴ.submatrix (virtualPairEquiv D') (virtualPairEquiv D) *
      (Matrix.polarPos (physicalMatrix B)).submatrix (virtualPairEquiv D) id
  rw [Matrix.submatrix_mul_equiv]

/-- **The overlap of the corrected state after `V^{⊗M}`.** For any tensor `A`, matrices `L_j` and
`σ_j`, the unnormalized corrected approximating state `V^{⊗M} ∑ⱼ αⱼ L_j^{⊗M} |Ω_j⟩` has overlap
`∑ⱼ conj(αⱼ) ⟨φ_M(P_{σ_j})|φ_M(L_jᴴ P)⟩` with the periodic state of `A` on `N = qM` sites, where
`P` is the positive part of the `q`-site blocked tensor, `L_jᴴ P` is read as a tensor whose
physical leg is the pair of bond indices of block `j`, and `P_{σ_j}` is the fixed-point tensor of
`σ_j` (arXiv:2307.01696, Supplemental Material, eq. (S7), corrected as in
`TNLean.MPS.Preparation.BlockSum.RepeatedBlockSum`). -/
theorem sum_star_copyApproxVector_mul_mpv (A : MPSTensor d D) (q M : ℕ) [NeZero M]
    (α : Fin b → ℂ) (L : (j : Fin b) → Matrix (Fin D × Fin D) (Fin (Dj j) × Fin (Dj j)) ℂ)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) :
    ∑ τ, star (copyApproxVector A q M α L σ τ) * mpv A (Kraus.blockConfigEquiv (Fin d) M q τ) =
      ∑ j, star (α j) * mpvOverlap (ofPhysicalMatrixLM ((L j)ᴴ *
        Matrix.polarPos (physicalMatrix (Kraus.block A q)))) (fixedPointTensor (σ j)) M := by
  set Bq := Kraus.block A q
  set m : (Fin M → Fin D × Fin D) → ℂ := fun c =>
    mpv (polarPosTensor Bq) fun k => (virtualPairEquiv D).symm (c k)
  have hblock : ∀ j, ∑ c, star (((Matrix.piKronecker fun _ : Fin M ↦ (L j)) *ᵥ
      pairProductState (fixedPointPair (σ j))) c) * m c =
      mpvOverlap (ofPhysicalMatrixLM ((L j)ᴴ * Matrix.polarPos (physicalMatrix Bq)))
        (fixedPointTensor (σ j)) M := fun j => by
    have hdot : ∑ c, star (((Matrix.piKronecker fun _ : Fin M ↦ (L j)) *ᵥ
        pairProductState (fixedPointPair (σ j))) c) * m c =
        ∑ c', star (pairProductState (fixedPointPair (σ j)) c') *
          ((Matrix.piKronecker fun _ : Fin M ↦ (L j)ᴴ) *ᵥ m) c' := by
      change star ((Matrix.piKronecker fun _ : Fin M ↦ L j) *ᵥ
          pairProductState (fixedPointPair (σ j))) ⬝ᵥ m =
        star (pairProductState (fixedPointPair (σ j))) ⬝ᵥ
          ((Matrix.piKronecker fun _ : Fin M ↦ (L j)ᴴ) *ᵥ m)
      rw [star_mulVec, ← dotProduct_mulVec, Matrix.conjTranspose_piKronecker]
    rw [hdot, ofPhysicalMatrixLM_mul_polarPos, mpvOverlap]
    let e : (Fin M → Fin (Dj j * Dj j)) ≃ (Fin M → Fin (Dj j) × Fin (Dj j)) :=
      Equiv.piCongrRight fun _ => virtualPairEquiv (Dj j)
    let eD : (Fin M → Fin (D * D)) ≃ (Fin M → Fin D × Fin D) :=
      Equiv.piCongrRight fun _ => virtualPairEquiv D
    refine (Fintype.sum_equiv e.symm _ _ fun c => ?_)
    rw [mpv_fixedPointTensor, mpv_rotatePhysical, mul_comm]
    congr 1
    · simp only [mulVec, dotProduct, Matrix.piKronecker, of_apply, m]
      refine (Fintype.sum_equiv eD.symm _ _ fun c' => ?_)
      simp only [conjTranspose_apply, RCLike.star_def, virtualPairEquiv, Equiv.symm_symm, mpv_eq,
        coeff_eq, Equiv.piCongrRight_symm_apply, Pi.map_apply, submatrix_apply,
        Equiv.symm_apply_apply, mul_eq_mul_left_iff, e, eD]
      left
      rfl
    · simp [e, virtualPairEquiv]
  rw [copyApproxVector, sum_star_piKronecker_polarIso_mulVec_mul_mpv]
  change ∑ c, star (copyFixedPointState α L σ c) * m c = _
  simp only [copyFixedPointState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hblock j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The corrected approximating vector has norm at most one.** For isometries `L_j` with
orthogonal ranges, positive semidefinite `σ_j` of trace one, and `β ≠ 0`, the states
`L_j^{⊗M} |Ω_j⟩` are orthonormal, so `∑ⱼ αⱼ L_j^{⊗M} |Ω_j⟩` with `αⱼ = βⱼ / (∑ₗ |βₗ|²)^{1/2}` is a
unit vector, and `V^{⊗M}` does not increase norms (`Matrix.sum_norm_sq_piKronecker_mulVec_le`). -/
theorem sum_norm_sq_copyApproxVector_le (A : MPSTensor d D) (q M : ℕ) [NeZero M]
    {β : Fin b → ℂ} (hβ : β ≠ 0)
    {L : (j : Fin b) → Matrix (Fin D × Fin D) (Fin (Dj j) × Fin (Dj j)) ℂ}
    (hiso : ∀ j, (L j)ᴴ * L j = 1) (horth : ∀ j k, j ≠ k → (L j)ᴴ * L k = 0)
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosSemidef)
    (htr : ∀ j, (σ j).trace = 1) :
    ∑ τ, ‖copyApproxVector A q M (ghzAmplitude β) L σ τ‖ ^ 2 ≤ 1 := by
  classical
  set F : Fin b → (Fin M → Fin D × Fin D) → ℂ :=
    fun j => (Matrix.piKronecker fun _ : Fin M ↦ (L j)) *ᵥ pairProductState (fixedPointPair (σ j))
  have horthF : ∀ j k, ∑ c, star (F j c) * F k c = if j = k then 1 else 0 := fun j k => by
    simp only [F]
    rw [Matrix.sum_star_piKronecker_mulVec_mul]
    split_ifs with h
    · subst h
      rw [hiso, Matrix.piKronecker_one, one_mulVec,
        pairProductState_fixedPointPair_norm_sq (hσ j) (htr j)]
    · rw [horth j k h, (Matrix.piKronecker_eq_zero_iff _).2
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩, rfl⟩, zero_mulVec]
      simp
  have hstate : ((∑ c, ‖copyFixedPointState (M := M) (ghzAmplitude β) L σ c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [ofReal_sum_norm_sq]
    have h := sum_star_sum_mul_sum_of_orthogonal (ghzAmplitude β) (ghzAmplitude β) (fun _ => 1)
      F F horthF
    simp only [mul_one] at h
    rw [ghzAmplitude_norm_sq hβ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [copyFixedPointState, F, Finset.sum_apply]
  have hidem := Matrix.conjTranspose_polarIso_mul_polarIso (physicalMatrix (Kraus.block A q))
  have h := Matrix.sum_norm_sq_piKronecker_mulVec_le
    (W := fun _ : Fin M ↦ Matrix.polarIso (physicalMatrix (Kraus.block A q)))
    (fun _ ↦ by rw [hidem, Matrix.polarSupport_mul_polarSupport])
    (copyFixedPointState (ghzAmplitude β) L σ)
  exact h.trans (Complex.ofReal_injective (hstate.trans Complex.ofReal_one.symm)).le

variable {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}

/-! ### The tensor read from a row -/

/-- The weights `μ_{j,k}^q` of the copies of the blocks on `q` sites: the weights of the copies in
the `q`-site blocked tensor (arXiv:2307.01696, Supplemental Material, eq. (S2) blocked). -/
def CopyWeights.pow (μ : CopyWeights b m) (q : ℕ) : CopyWeights b m where
  weight j k := μ j k ^ q
  mult_pos := μ.mult_pos
  weight_ne_zero j k := pow_ne_zero q (μ.weight_ne_zero j k)

/-- The letters of the tensor read from `Y K_ιᴴ` are the letters of the tensor read from `Y`,
placed on the bond coordinates `ι`: `E_ι Yⁱ E_ιᴴ`. -/
theorem ofPhysicalMatrixLM_mul_conjTranspose_pairEmbedding {D₂ D' : ℕ} (ι' : Fin D' → Fin D)
    (Y : Matrix (Fin D₂ × Fin D₂) (Fin D' × Fin D') ℂ) (i : Fin (D₂ * D₂)) :
    ofPhysicalMatrixLM (Y * (pairEmbedding ι')ᴴ) i =
      coordEmbedding ι' * ofPhysicalMatrixLM Y i * (coordEmbedding ι')ᴴ := by
  ext x y
  change (Y * (pairEmbedding ι')ᴴ) (virtualPairEquiv D₂ i) (x, y) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_apply, pairEmbedding_apply, coordEmbedding, of_apply, Prod.mk.injEq]
  by_cases h1 : x = ι' a <;> by_cases h2 : y = ι' c
  all_goals simp [h1, h2]
  rfl

section Rows

variable (hι : ∀ j k, Function.Injective (ι j k))
  (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
include hι hdisj

/-- The positive part vanishes off the ranges of the copy isometries: `P ∑ⱼ L_j L_jᴴ = P`. -/
theorem polarPos_mul_sum_copyIsometry {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0) :
    Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q)) *
        ∑ j, copyIsometry ι μ q j * (copyIsometry ι μ q j)ᴴ =
      Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q)) := by
  have hiso := fun j => conjTranspose_copyIsometry_mul_self hι hdisj (μ.weight_fun_ne_zero j) q
  have horth := fun j k (h : j ≠ k) => conjTranspose_copyIsometry_mul_eq_zero hdisj μ q h
  have hB : physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q) *
      ∑ j, copyIsometry ι μ q j * (copyIsometry ι μ q j)ᴴ =
      physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q) := by
    rw [physicalMatrix_block_repeatedBlockSum_eq_copyIsometry hι hdisj hq, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc,
      conjTranspose_mul_sum_of_isometry hiso horth (fun k => (copyIsometry ι μ q k)ᴴ) j]
  rw [← Matrix.conjTranspose_polarIso_mul_self, Matrix.mul_assoc, hB]

/-- **The row of the positive part.** For `q ≥ 1`,
`L_jᴴ P = ∑_{j'} ∑ₖ μ_{j',k}^q (L_jᴴ P C⁻¹ L_{j'}) K_{j',k}ᴴ`. -/
theorem conjTranspose_copyIsometry_mul_polarPos_eq_sum {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0) (j : Fin b) :
    (copyIsometry ι μ q j)ᴴ *
        Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q)) =
      ∑ j', ∑ k, μ j' k ^ q • (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j' *
        (pairEmbedding (ι j' k))ᴴ) := by
  set P := Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q))
  have hterm : ∀ j', ∑ k, μ j' k ^ q • (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j' *
      (pairEmbedding (ι j' k))ᴴ) =
      (copyIsometry ι μ q j)ᴴ * P * (copyIsometry ι μ q j' * (copyIsometry ι μ q j')ᴴ) :=
    fun j' => by
      have hc0 : (copyNorm μ q j' : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (copyNorm_pos (μ.weight_fun_ne_zero j') q).ne'
      have hL : (copyNorm μ q j' : ℂ) • (copyIsometry ι μ q j')ᴴ =
          ∑ k, μ j' k ^ q • (pairEmbedding (ι j' k))ᴴ := by
        rw [conjTranspose_copyIsometry, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc0]
      calc ∑ k, μ j' k ^ q • (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j' *
            (pairEmbedding (ι j' k))ᴴ)
          = relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j' *
              ∑ k, μ j' k ^ q • (pairEmbedding (ι j' k))ᴴ := by
            rw [Matrix.mul_sum]; simp only [Matrix.mul_smul]
        _ = relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j' *
              ((copyNorm μ q j' : ℂ) • (copyIsometry ι μ q j')ᴴ) := by rw [hL]
        _ = _ := by
            rw [relativeRow_eq_smul hι hdisj, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              inv_mul_cancel₀ hc0, one_smul]
            simp only [Matrix.mul_assoc, P]
  simp_rw [hterm]
  rw [← Matrix.mul_sum, Matrix.mul_assoc, polarPos_mul_sum_copyIsometry hι hdisj μ hq]

/-- **The tensor read from a row is a direct sum over the copies.** For `q ≥ 1`, the tensor read
from `L_jᴴ P` is the direct sum, over the copies `(j', k)` with the weights `μ_{j',k}^q`, of the
tensors read from the blocks `L_jᴴ P C⁻¹ L_{j'}`. -/
theorem ofPhysicalMatrixLM_conjTranspose_copyIsometry_mul_polarPos
    {Aj : (j : Fin b) → MPSTensor d (Dj j)} (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0)
    (j : Fin b) :
    ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ *
        Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q))) =
      repeatedBlockSum (fun j' => ofPhysicalMatrixLM
        (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j')) ι (μ.pow q) := by
  funext i
  rw [conjTranspose_copyIsometry_mul_polarPos_eq_sum hι hdisj μ hq, repeatedBlockSum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    ofPhysicalMatrixLM_mul_conjTranspose_pairEmbedding]
  rfl

/-- **The overlap of a row is a combination of the blocks.** For `q ≥ 1` and `M ≥ 1`, the
overlap of the tensor read from `L_jᴴ P` with any tensor `F` on `M` sites is
`∑_{j'} β_{j'} ⟨φ_M(F)|φ_M(L_jᴴ P C⁻¹ L_{j'})⟩` with `β_{j'} = ∑ₖ μ_{j',k}^{qM}`
(arXiv:2307.01696, Supplemental Material, eq. (S4)). -/
theorem mpvOverlap_conjTranspose_copyIsometry_mul_polarPos
    {Aj : (j : Fin b) → MPSTensor d (Dj j)} (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0)
    (j : Fin b) {D' : ℕ} (F : MPSTensor (Dj j * Dj j) D') (M : ℕ) [NeZero M] :
    mpvOverlap (ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ *
        Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q)))) F M =
      ∑ j', bntWeight μ (M * q) j' * mpvOverlap (ofPhysicalMatrixLM
        (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j')) F M := by
  rw [ofPhysicalMatrixLM_conjTranspose_copyIsometry_mul_polarPos hι hdisj μ hq, mpvOverlap]
  simp_rw [mpv_repeatedBlockSum hι hdisj (μ.pow q) (NeZero.ne M), Finset.sum_mul, mpvOverlap,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun s _ => ?_
  have hw : bntWeight (μ.pow q) M j' = bntWeight μ (M * q) j' := by
    simp only [bntWeight, CopyWeights.pow, ← pow_mul, mul_comm q M]
  rw [hw, mul_assoc]

end Rows

end MPSTensor
