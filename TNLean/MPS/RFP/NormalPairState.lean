/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.Defs
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.FixedPointPairState
import TNLean.MPS.FundamentalTheorem.InjectivePhase
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.RFP.CPSVCanonicalForm
import TNLean.MPS.Tensor.Physical.BlockedPolar

/-!
# Normal renormalization fixed points are products of entangled pairs

A normal tensor satisfies `E² = E` if and only if its periodic states are, up to one isometry
acting on every site, products of nearest-neighbour entangled pairs.

## References

* arXiv:2011.12127, eq. `fixedMPS`, lines 922–928
* arXiv:1606.00608, Appendix B, lines 1271–1301
-/

public section

open scoped Matrix ComplexOrder MatrixOrder
open MPTensor

namespace MPSTensor

variable {d D : ℕ}

private theorem rotatePhysical_fixedPointTensor (σ : Matrix (Fin D) (Fin D) ℂ)
    (V : Matrix (Fin d) (Fin (D * D)) ℂ) (i : Fin d) :
    rotatePhysical V (fixedPointTensor σ) i =
      CFC.sqrt σ * Matrix.of fun l r ↦ V i (finProdFinEquiv (l, r)) := by
  rw [rotatePhysical_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Matrix.matrix_eq_sum_single (Matrix.of _)]
  simp only [fixedPointTensor_finProdFinEquiv, Finset.mul_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **Normal fixed points of the renormalization flow.** A normal tensor `A` satisfies `E² = E`
if and only if there are a positive definite matrix `σ` of trace one and an isometry `V` from
`ℂ^D ⊗ ℂ^D` to the physical space such that, on every ring, the state of `A` is the image under
`V ⊗ ⋯ ⊗ V` of the product of the pairs `|φ⟩ = ∑ (√σ)_{ab} |a⟩|b⟩` shared by neighbouring sites.
Source: arXiv:2011.12127, eq. `fixedMPS`, lines 922–928. -/
theorem _root_.MPTensor.IsNormalTensor.isTransferIdempotent_iff_exists_pairProductState
    {A : MPSTensor d D} (hA : IsNormalTensor A) :
    IsTransferIdempotent A ↔
      ∃ (σ : Matrix (Fin D) (Fin D) ℂ) (V : Matrix (Fin d) (Fin (D * D)) ℂ),
        σ.PosDef ∧ σ.trace = 1 ∧ Vᴴ * V = 1 ∧
        ∀ (N : ℕ) [NeZero N] (s : Fin N → Fin d),
          mpv A s = ∑ t : Fin N → Fin (D * D), (∏ n, V (s n) (t n)) *
            pairProductState (fixedPointPair σ) (fun k ↦ finProdFinEquiv.symm (t k)) := by
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have hstate : ∀ (σ : Matrix (Fin D) (Fin D) ℂ) (V : Matrix (Fin d) (Fin (D * D)) ℂ) (N : ℕ)
      [NeZero N] (s : Fin N → Fin d), mpv (rotatePhysical V (fixedPointTensor σ)) s =
        ∑ t : Fin N → Fin (D * D), (∏ n, V (s n) (t n)) *
          pairProductState (fixedPointPair σ) (fun k ↦ finProdFinEquiv.symm (t k)) :=
    fun σ V N _ s ↦ by simp only [mpv_rotatePhysical, mpv_fixedPointTensor]
  constructor
  · intro h
    obtain ⟨X, Λ, U, hX, hΛ, hsum, hU, hAU⟩ :=
      hA.isTransferIdempotent_iff_isIsometryCanonicalForm.1 h
    let V : Matrix (Fin d) (Fin (D * D)) ℂ := .of fun i j ↦
      U i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    refine ⟨Matrix.diagonal fun k ↦ (Λ k : ℂ), V,
      Matrix.PosDef.diagonal fun k ↦ by exact_mod_cast hΛ k, ?_, ?_, fun N _ s ↦ ?_⟩
    · rw [Matrix.trace_diagonal]; exact_mod_cast hsum
    · ext p q
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa only [V, Matrix.conjTranspose_apply, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
        using hU (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
    · have hsqrt : CFC.sqrt (Matrix.diagonal fun k ↦ (Λ k : ℂ)) =
          Matrix.diagonal fun k ↦ (Real.sqrt (Λ k) : ℂ) := by
        rw [CFC.sqrt_eq_iff _ _
          (Matrix.PosSemidef.diagonal fun k ↦ Complex.zero_le_real.2 (hΛ k).le).nonneg
          (Matrix.PosSemidef.diagonal fun k ↦ Complex.zero_le_real.2 (Real.sqrt_nonneg _)).nonneg,
          Matrix.diagonal_mul_diagonal]
        simp only [← Complex.ofReal_mul, Real.mul_self_sqrt (hΛ _).le]
      let Y : GL (Fin D) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero X hX
      have hg : GaugeEquiv
          (rotatePhysical V (fixedPointTensor (Matrix.diagonal fun k ↦ (Λ k : ℂ)))) A := by
        refine ⟨Y, fun i ↦ ?_⟩
        rw [hAU, rotatePhysical_fixedPointTensor, hsqrt, Matrix.coe_units_inv,
          Matrix.mul_assoc X]
        congr 3
        ext l r
        change _ = U i (finProdFinEquiv.symm (finProdFinEquiv (l, r))).1
          (finProdFinEquiv.symm (finProdFinEquiv (l, r))).2
        rw [Equiv.symm_apply_apply]
      rw [← hstate]
      exact (hg.sameMPV N s).symm
  · rintro ⟨σ, V, hσ, htr, hV, h⟩
    set B := rotatePhysical V (fixedPointTensor σ)
    have hB : IsTransferIdempotent B := by
      have h1 : Kraus.mapLM B = Kraus.mapLM (fixedPointTensor σ) :=
        transferMap_rotatePhysical_eq V _ (by rw [hV, rotatePhysical_one])
      have h2 := isTransferIdempotent_fixedPointTensor hσ.posSemidef htr
      unfold IsTransferIdempotent at h2 ⊢
      rwa [h1]
    have hg : GaugeEquiv A B := gaugeEquiv_of_isNormal_of_sameMPV₂Pos hA.isNormal
      fun N hN s ↦ by
        have : NeZero N := ⟨hN.ne'⟩
        rw [hstate, h]
    exact hg.isTransferIdempotent_iff.2 hB

end MPSTensor
