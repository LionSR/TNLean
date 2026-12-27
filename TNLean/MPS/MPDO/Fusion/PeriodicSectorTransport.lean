/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Vertical.ReversibleChannels
public import TNLean.MPS.CanonicalForm.VerticalForm.FirstSiteSlice
import TNLean.MPS.MPDO.Fusion.RFPCharacterization
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockPermutation
import TNLean.Algebra.DirectSumFixedPoints

/-!
# Reading vertical sectors from the periodic family

Two canonical tensors with proportional periodic operators may have
different horizontal bond dimensions. Nevertheless the spaces spanned by
their one-site vertical letters agree, by Lemma C.16 of arXiv:1606.00608.
The two channels which remove multiplicities are therefore reversible
on the same space. The induced maps on the direct sums of sector
algebras are mutually inverse. In particular a single collection of
linear maps on physical matrices reads the vertical sectors of both
tensors, up to unitaries, permutation and ratios of multiplicity traces.

Compare arXiv:1606.00608, Appendix C.4, lines 1955–2010.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open MPTensor MPSTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D E : ℕ}
  {M : MPTensor (α × α) (Fin D)} {N : MPTensor (α × α) (Fin E)} {z : ℂ}

omit [DecidableEq α] in
/-- Transfer linear identities between vertical letters through a proportionality
of periodic families. One direction only needs canonical form on the target. -/
theorem map_verticalTensor_of_proportional (hN : N.IsCanonicalForm)
    (h : ∀ n, 0 < n → mpo N n = z • mpo M n)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {F G : Matrix α α ℂ →ₗ[ℂ] W}
    (hfg : ∀ v, F (verticalTensor M v) = G (verticalTensor M v)) :
    ∀ v, F (verticalTensor N v) = G (verticalTensor N v) := by
  apply hN.map_verticalTensor_congr
  intro n _ σ τ
  have he : firstSiteSlice N σ τ = z • firstSiteSlice M σ τ := by
    ext i j
    simp only [firstSiteSlice, h _ (Nat.succ_pos n), Matrix.smul_apply]
  rw [he, map_smul, map_smul, map_firstSiteSlice_congr hfg]

namespace CPSVVerticalDecomposition

private theorem mpo_eq_scaled_of_unitary {m n p : ℕ} (hd : n = m) (u v : ℂ)
    (hu0 : u ≠ 0) (hv : v ≠ 0)
    (A : MPOTensor p n) (B : MPOTensor p m) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (hu : ∀ i, B i = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr hd) (v • A i) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ)
    (L : ℕ) : mpo A L = (u / v) ^ L • mpo (u⁻¹ • B) L := by
  subst hd
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 U.property
  have hU' : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.property
  have hint (i) : B i * (U : Matrix (Fin n) (Fin n) ℂ) = U * (v • A) i := by
    rw [hu, Matrix.mul_assoc, hU', Matrix.mul_one]
    rfl
  ext σ τ
  have h := sameMPV_of_unitary_intertwiner hU hU' hint L (fun k ↦ (σ k, τ k))
  simp only [← mpv_pair, Matrix.smul_apply, smul_eq_mul]
  change MPTensor.mpv (fun i ↦ v • A i) _ = _ at h
  rw [mpv_smul] at h
  change _ = _ * MPTensor.mpv (fun i ↦ u⁻¹ • B i) (fun k ↦ (σ k, τ k))
  rw [mpv_smul]
  rw [← h, ← mul_assoc, ← mul_pow, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ hu0, one_mul, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero L hv)]

/-- Simultaneous readout of the sectors of two canonical tensors generating
proportional periodic operators. The readout is normalized for the first tensor.
The other tensor requires exactly the quotient of the two sector traces. -/
theorem exists_readout_of_proportional (A : CPSVVerticalDecomposition M)
    (B : CPSVVerticalDecomposition N) (hM : M.IsCanonicalForm) (hN : N.IsCanonicalForm)
    (ha : Nonempty (Fin A.labelCount)) (hb : Nonempty (Fin B.labelCount))
    (hz : z ≠ 0) (h : ∀ n, 0 < n → mpo N n = z • mpo M n) :
    ∃ (e : Fin B.labelCount ≃ Fin A.labelCount)
      (F : ∀ a, Matrix α α ℂ →ₗ[ℂ] Matrix (Fin (A.bondDim a)) (Fin (A.bondDim a)) ℂ),
      (∀ a v, F a (verticalTensor M v) = A.tensor a v) ∧
      ∀ b L, mpo (B.tensor b) L = (A.sectorTrace (e b) / B.sectorTrace b) ^ L •
        mpo (fun v ↦ F (e b) (verticalTensor N v)) L := by
  classical
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hΨ₁, h₁⟩ := A.exists_isChannel_sectorSum ha
  obtain ⟨Φ₂, Ψ₂, hΦ₂, hΨ₂, h₂⟩ := B.exists_isChannel_sectorSum hb
  let V₁ : Fin D × Fin D → ∀ k, Matrix (Fin (A.bondDim k)) (Fin (A.bondDim k)) ℂ :=
    fun v k ↦ A.sectorTrace k • A.tensor k v
  let V₂ : Fin E × Fin E → ∀ k, Matrix (Fin (B.bondDim k)) (Fin (B.bondDim k)) ℂ :=
    fun v k ↦ B.sectorTrace k • B.tensor k v
  let P₁ := Matrix.directSumDiagonalCompression ∘ₗ Φ₁
  let P₂ := Matrix.directSumDiagonalCompression ∘ₗ Φ₂
  let I₁ := Ψ₁ ∘ₗ Matrix.directSumDiagonalEmbedding (n := fun k ↦ Fin (A.bondDim k))
  let I₂ := Ψ₂ ∘ₗ Matrix.directSumDiagonalEmbedding (n := fun k ↦ Fin (B.bondDim k))
  have hP₁ (v) : P₁ (verticalTensor M v) = V₁ v := by
    dsimp only [P₁, LinearMap.comp_apply]
    rw [(h₁ v).1]
    exact Matrix.directSumDiagonalCompression_embedding (V₁ v)
  have hP₂ (v) : P₂ (verticalTensor N v) = V₂ v := by
    dsimp only [P₂, LinearMap.comp_apply]
    rw [(h₂ v).1]
    exact Matrix.directSumDiagonalCompression_embedding (V₂ v)
  have hI₁ (v) : I₁ (V₁ v) = verticalTensor M v := (h₁ v).2
  have hI₂ (v) : I₂ (V₂ v) = verticalTensor N v := (h₂ v).2
  have hback (n) (hn : 0 < n) : mpo M n = z⁻¹ • mpo N n := by
    rw [h n hn, inv_smul_smul₀ hz]
  have h₁N := map_verticalTensor_of_proportional hN h (F := I₁ ∘ₗ P₁) (G := LinearMap.id)
    fun v ↦ by rw [LinearMap.comp_apply, hP₁, hI₁]; rfl
  have h₂M := map_verticalTensor_of_proportional hM hback (F := I₂ ∘ₗ P₂) (G := LinearMap.id)
    fun v ↦ by rw [LinearMap.comp_apply, hP₂, hI₂]; rfl
  let T := P₁ ∘ₗ I₂
  let S := P₂ ∘ₗ I₁
  have hT := isChannel_comp hΨ₂ hΦ₁
  have hS := isChannel_comp hΨ₁ hΦ₂
  have hST : S ∘ₗ T = LinearMap.id := by
    obtain ⟨L, hL, hspan⟩ := B.exists_span_prod_eq_top
    refine (hT.isKrausDirectSumMap.comp hS.isKrausDirectSumMap).eq_id_of_span_prod_eq_top
      (fun X ↦ (hS.isTracePreservingDirectSumMap _).trans (hT.isTracePreservingDirectSumMap X))
      V₂ (fun v ↦ ?_) hL hspan
    change P₂ (I₁ (P₁ (I₂ (V₂ v)))) = _
    rw [hI₂, show I₁ (P₁ (verticalTensor N v)) = _ from h₁N v]
    exact hP₂ v
  have hTS : T ∘ₗ S = LinearMap.id := by
    obtain ⟨L, hL, hspan⟩ := A.exists_span_prod_eq_top
    refine (hS.isKrausDirectSumMap.comp hT.isKrausDirectSumMap).eq_id_of_span_prod_eq_top
      (fun X ↦ (hT.isTracePreservingDirectSumMap _).trans (hS.isTracePreservingDirectSumMap X))
      V₁ (fun v ↦ ?_) hL hspan
    change P₁ (I₂ (P₂ (I₁ (V₁ v)))) = _
    rw [hI₁, show I₂ (P₂ (verticalTensor M v)) = _ from h₂M v]
    exact hP₁ v
  have : ∀ k, NeZero (A.bondDim k) := fun k ↦
    ⟨(A.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero⟩
  have : ∀ k, NeZero (B.bondDim k) := fun k ↦
    ⟨(B.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero⟩
  obtain ⟨e, hdim, U, hU, -⟩ :=
    Matrix.exists_blockEquiv_dim_eq_unitary_forward_of_mutual_inverse_kraus_direct_sum_maps T S
      hT.isKrausDirectSumMap hS.isKrausDirectSumMap hT.isTracePreservingDirectSumMap
      hS.isTracePreservingDirectSumMap hST hTS
  refine ⟨e, fun a ↦ (A.sectorTrace a)⁻¹ • (LinearMap.proj a ∘ₗ P₁), ?_, ?_⟩
  · intro a v
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hP₁]
    exact inv_smul_smul₀ (A.sectorTrace_pos a).ne' _
  · intro b L
    apply mpo_eq_scaled_of_unitary (hdim b) _ _ (A.sectorTrace_pos (e b)).ne'
      (B.sectorTrace_pos b).ne' _ (fun v ↦ P₁ (verticalTensor N v) (e b)) (U b)
    intro v
    have he : T (V₂ v) = P₁ (verticalTensor N v) := by
      change P₁ (I₂ (V₂ v)) = _
      rw [hI₂]
    have hk := congrFun he (e b)
    rw [← Finset.univ_sum_single (V₂ v), map_sum, Finset.sum_apply,
      Fintype.sum_eq_single b (fun j hj ↦ by
        rw [hU, Pi.single_eq_of_ne (e.injective.ne hj.symm)]), hU, Pi.single_eq_same] at hk
    exact hk.symm

end CPSVVerticalDecomposition

end MPOTensor
