/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Vertical.MatchedSectors
public import QICLean.Channel.FixedPoint.DirectSum.DirectSumKraus
import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockPermutation
import QICLean.Kraus.BlockTriangularWord
import TNLean.Algebra.DirectSumFixedPoints
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.MPDO.Vertical.VerticalCompression
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge

/-!
# Vertical tensors exchanged by channels have matched decompositions

Let `M` and `N` be matrix product operator tensors with the same bond space, with vertical canonical
decompositions into sectors `μ_i ⊗ M_i` and `ν_k ⊗ N_k`. If trace-preserving completely positive
maps `T` and `S` exchange the letters of the vertical tensors of `M` and `N`, then the two
decompositions are matched: after a bijection of the labels, `N_i U_i = U_i M_i` with `U_i` unitary,
and `tr ν_i = tr μ_i`.

Discarding the multiplicity spaces and preparing them again are channels between the physical space
and the direct sum of the bond spaces of the sectors; they exchange the vertical tensor of `M` with
`⨁_i (tr μ_i) M_i`. So `T` and `S` induce channels between the direct sums `⨁_i Mat(D_i)` and
`⨁_k Mat(E_k)` which exchange `⨁_i (tr μ_i) M_i` and `⨁_k (tr ν_k) N_k`. Products of the letters of
`⨁_i (tr μ_i) M_i` span `⨁_i Mat(D_i)`, because the `M_i` are normal and inequivalent; both
composites are therefore the identity, and the induced maps permute the summands and conjugate by
unitaries. The scalars `tr μ_i / tr ν_i` are equal to one, since both tensors are normal.

## Main results

* `MPOTensor.CPSVVerticalDecomposition.exists_isChannel_sectorSum`: the channels between a tensor
  and the sum of its sectors.
* `MPOTensor.CPSVVerticalDecomposition.matched_of_isChannel`: the statement above.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.4,
  lines 1955--2010
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open MPTensor MPSTensor

/-- Removing the off-diagonal blocks is completely positive. -/
theorem Matrix.isCPMap_embedding_comp_compression {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] :
    IsCPMap (Matrix.directSumDiagonalEmbedding ∘ₗ Matrix.directSumDiagonalCompression (n := n)) :=
  Matrix.isKrausDirectSumMap_piMap (fun i : ι ↦ (LinearMap.id : _ →ₗ[ℂ] Matrix (n i) (n i) ℂ))
    fun _ ↦ isCPMap_id

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ι → Type*} {m : κ → Type*}
  [∀ i, Fintype (n i)] [∀ k, Fintype (m k)]
  {R : Matrix ((i : ι) × n i) ((i : ι) × n i) ℂ →ₗ[ℂ] Matrix ((k : κ) × m k) ((k : κ) × m k) ℂ}

/-- The restriction of a channel to block-diagonal matrices, followed by the restriction to the
diagonal blocks, is completely positive. -/
theorem IsChannel.isKrausDirectSumMap [DecidableEq κ] (hR : IsChannel R) :
    Matrix.IsKrausDirectSumMap
      (Matrix.directSumDiagonalCompression ∘ₗ R ∘ₗ Matrix.directSumDiagonalEmbedding) :=
  Matrix.isCPMap_embedding_comp_compression.comp
    (hR.cp.comp Matrix.isCPMap_embedding_comp_compression)

/-- The restriction of a channel to block-diagonal matrices, followed by the restriction to the
diagonal blocks, preserves the trace. -/
theorem IsChannel.isTracePreservingDirectSumMap (hR : IsChannel R) :
    Matrix.IsTracePreservingDirectSumMap
      (Matrix.directSumDiagonalCompression ∘ₗ R ∘ₗ Matrix.directSumDiagonalEmbedding) := fun X ↦ by
  simp only [LinearMap.comp_apply]
  rw [Matrix.sum_trace_directSumDiagonalCompression, hR.tp,
    Matrix.directSumDiagonalEmbedding_apply, Matrix.trace_blockDiagonal']

end

namespace MPOTensor.CPSVVerticalDecomposition

variable {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] {D : ℕ}
  {M : MPTensor (α × α) (Fin D)} {N : MPTensor (α' × α') (Fin D)}

/-- The sum of the multiplicities of a sector. -/
noncomputable def sectorTrace (dec : CPSVVerticalDecomposition M) (k : Fin dec.labelCount) : ℂ :=
  ∑ q, dec.weight k q

theorem sectorTrace_pos (dec : CPSVVerticalDecomposition M) (k : Fin dec.labelCount) :
    0 < dec.sectorTrace k :=
  have : Nonempty (Fin (dec.multiplicity k)) := ⟨⟨0, dec.multiplicity_pos k⟩⟩
  Finset.sum_pos (fun q _ ↦ dec.weight_pos k q) Finset.univ_nonempty

/-- **Channels which remove the multiplicity spaces.** Let `μ_k ⊗ M_k` be the sectors of a nonzero
tensor `M`. Two channels exchange the letters of the vertical tensor of `M` with those of the direct
sum of the tensors `(tr μ_k) M_k`: this direct sum has a vertical decomposition with one-dimensional
multiplicity spaces, matched with the given one.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem exists_isChannel_sectorSum (dec : CPSVVerticalDecomposition M)
    (h : Nonempty (Fin dec.labelCount)) :
    ∃ (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix ((k : Fin dec.labelCount) × Fin (dec.bondDim k))
          ((k : Fin dec.labelCount) × Fin (dec.bondDim k)) ℂ)
      (Ψ : Matrix ((k : Fin dec.labelCount) × Fin (dec.bondDim k))
          ((k : Fin dec.labelCount) × Fin (dec.bondDim k)) ℂ →ₗ[ℂ] Matrix α α ℂ),
      IsChannel Φ ∧ IsChannel Ψ ∧ ∀ v,
        Φ (verticalTensor M v) =
            Matrix.blockDiagonal' (fun k ↦ dec.sectorTrace k • dec.tensor k v) ∧
          Ψ (Matrix.blockDiagonal' fun k ↦ dec.sectorTrace k • dec.tensor k v) =
            verticalTensor M v := by
  let s := (k : Fin dec.labelCount) × Fin (dec.bondDim k)
  let N : MPTensor (s × s) (Fin D) := fun x ↦ Matrix.of fun a b ↦
    Matrix.blockDiagonal' (fun k ↦ dec.sectorTrace k • dec.tensor k (a, b)) x.1 x.2
  have hproj : ∀ k, (Matrix.blockEmbed dec.bondDim k)ᴴ = Matrix.blockProj dec.bondDim k := fun k ↦
    by ext; simp [Matrix.blockProj, Matrix.blockEmbed, apply_ite]
  let decN : CPSVVerticalDecomposition N :=
    ofSectors (g := dec.labelCount) (dim := dec.bondDim) (mult := fun _ ↦ 1)
      (ω := fun k _ ↦ dec.sectorTrace k) (A := dec.tensor) (fun _ ↦ one_pos)
      (fun k _ ↦ dec.sectorTrace_pos k) dec.isBasisOfNormalTensors.blocks_normal
      dec.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
      (fun p ↦ Matrix.blockEmbed dec.bondDim p.1)
      (fun p ↦ (congrArg (· * _) (hproj p.1)).trans (Matrix.blockProj_mul_blockEmbed_self p.1))
      (fun p q hpq ↦ (congrArg (· * _) (hproj p.1)).trans
        (Matrix.blockProj_mul_blockEmbed_of_ne fun h ↦
          hpq (Sigma.ext h (heq_of_eq (Subsingleton.elim _ _)))))
      fun v ↦ by
        rw [Fintype.sum_sigma]
        simp only [Finset.univ_unique, Finset.sum_singleton, hproj]
        exact (Matrix.sum_blockEmbed_mul_mul_blockProj fun k ↦
          dec.sectorTrace k • dec.tensor k v).symm
  have hone : ∀ k, (1 : Matrix (Fin (dec.bondDim k)) (Fin (dec.bondDim k)) ℂ) * 1ᴴ = 1 ∧
      (1 : Matrix (Fin (dec.bondDim k)) (Fin (dec.bondDim k)) ℂ)ᴴ * 1 = 1 := fun k ↦ by simp
  have hmatch : dec.Matched decN := ⟨Equiv.refl _, fun k ↦
    ⟨⟨(1 : Matrix (Fin (dec.bondDim k)) (Fin (dec.bondDim k)) ℂ), (hone k).1, (hone k).2, fun v ↦
      (Matrix.mul_one (dec.tensor k v)).trans (Matrix.one_mul _).symm⟩, Fin.sum_univ_one _⟩⟩
  have : ∀ k, Nonempty (Fin (dec.bondDim k)) := fun k ↦
    Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero
      (dec.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero)
  obtain ⟨k⟩ := h
  obtain ⟨Φ, hΦ, hΦM⟩ := hmatch.exists_isChannel fun _ ↦ ⟨⟨k, Classical.arbitrary _⟩⟩
  obtain ⟨Ψ, hΨ, hΨM⟩ := hmatch.symm.exists_isChannel fun _ ↦ by
    by_contra hα
    rw [not_nonempty_iff] at hα
    obtain ⟨V, a, ha, hV⟩ := dec.isVerticalCompression_tensor k
    obtain ⟨v, hv⟩ := (dec.isBasisOfNormalTensors.blocks_normal k).exists_apply_ne_zero
    exact smul_ne_zero ha.ne' hv (by rw [← hV]; ext; simp [Matrix.mul_apply])
  exact ⟨Φ, Ψ, hΦ, hΨ, fun v ↦ ⟨hΦM v, hΨM v⟩⟩

/-- A vertical decomposition of a tensor with vanishing letters has no sectors. -/
theorem isEmpty_labelCount (dec : CPSVVerticalDecomposition M) (h : ∀ v, verticalTensor M v = 0) :
    IsEmpty (Fin dec.labelCount) := by
  refine ⟨fun k ↦ ?_⟩
  obtain ⟨V, a, ha, hV⟩ := dec.isVerticalCompression_tensor k
  obtain ⟨v, hv⟩ := (dec.isBasisOfNormalTensors.blocks_normal k).exists_apply_ne_zero
  exact smul_ne_zero ha.ne' hv (by rw [← hV, h, Matrix.mul_zero, Matrix.zero_mul])

/-- A tensor whose vertical decomposition has no sectors has vanishing letters. -/
theorem verticalTensor_eq_zero (dec : CPSVVerticalDecomposition M)
    (h : IsEmpty (Fin dec.labelCount)) (v : Fin D × Fin D) : verticalTensor M v = 0 := by
  obtain ⟨W, -, -, hW⟩ := dec.exists_sectors
  rw [hW, Finset.univ_eq_empty, Finset.sum_empty]

/-- The products of some positive number `L` of letters of the direct sum of the tensors
`(tr μ_k) M_k` span the direct sum of the matrix algebras. -/
theorem exists_span_prod_eq_top (dec : CPSVVerticalDecomposition M) :
    ∃ L, 0 < L ∧ Submodule.span ℂ (Set.range fun w : Fin L → Fin D × Fin D ↦
      (List.ofFn fun t ↦ fun k ↦ dec.sectorTrace k • dec.tensor k (w t)).prod) = ⊤ := by
  obtain ⟨L, hL, h⟩ := exists_positive_wordTupleSpanTop_of_isNormal
    (fun k ↦ (dec.isBasisOfNormalTensors.blocks_normal k).isNormal)
    (fun k ↦ Nat.pos_of_ne_zero (dec.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero)
    dec.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
  have h' := h.of_gaugePhaseEquiv (B := fun k ↦ dec.sectorTrace k • dec.tensor k) fun k ↦
    ⟨1, dec.sectorTrace k, (dec.sectorTrace_pos k).ne', fun v ↦ by simp⟩
  have hprod : ∀ (l : List (Fin D × Fin D)) (k : Fin dec.labelCount),
      (l.map fun v k ↦ dec.sectorTrace k • dec.tensor k v).prod k =
        Kraus.evalWord (dec.sectorTrace k • dec.tensor k) l := fun l k ↦ by
    induction l with
    | nil => rfl
    | cons v l ih => rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih]; rfl
  refine ⟨L, hL, Eq.trans (congrArg (Submodule.span ℂ ∘ Set.range) (funext fun w ↦
    funext fun k ↦ ?_)) h'⟩
  exact (congrFun (congrArg List.prod List.map_ofFn) k).symm.trans (hprod (List.ofFn w) k)

/-- Two normal tensors which agree up to positive factors after a unitary change of basis are
unitarily equivalent, and the factors are equal. -/
private theorem eq_and_exists_unitary {β : Type*} [Fintype β] {n m : ℕ} (h : n = m)
    {A : MPTensor β (Fin n)} {B : MPTensor β (Fin m)} (hA : A.IsNormalTensor)
    (hB : B.IsNormalTensor) {a b : ℂ} (ha : 0 < a) (hb : 0 < b)
    (U : Matrix.unitaryGroup (Fin m) ℂ)
    (hU : ∀ v, b • B v = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr h) (a • A v) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) :
    b = a ∧ ∃ V : Matrix (Fin m) (Fin n) ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ∀ v, B v * V = V * A v := by
  subst h
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 U.property
  have hUU' : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.property
  have hB' : ∀ v, B v = (a / b) • ((U : Matrix (Fin n) (Fin n) ℂ) * A v *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := fun v ↦ by
    have h : b • B v = a • ((U : Matrix (Fin n) (Fin n) ℂ) * A v *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
      rw [hU, ← Matrix.smul_mul, ← Matrix.mul_smul]
      rfl
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hb.ne']
  have hab : a / b = 1 := by
    have hnorm : ‖a / b‖ = 1 := norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hA hB rfl
      (X := ⟨U, (U : Matrix (Fin n) (Fin n) ℂ)ᴴ, hUU, hUU'⟩) hB'
    rw [Complex.eq_coe_norm_of_nonneg (div_nonneg ha.le hb.le), hnorm, Complex.ofReal_one]
  refine ⟨((div_eq_one_iff_eq hb.ne').1 hab).symm, U, hUU, hUU', fun v ↦ ?_⟩
  rw [hB', hab, one_smul, Matrix.mul_assoc, hUU', Matrix.mul_one]

/-- **Reversible channels match vertical decompositions.** Suppose two channels exchange the letters
of the vertical tensors of `M` and `N`. Then every vertical decomposition of `M` is matched with
every vertical decomposition of `N`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--2010. -/
theorem matched_of_isChannel (D₁ : CPSVVerticalDecomposition M) (D₂ : CPSVVerticalDecomposition N)
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix α' α' ℂ} {S : Matrix α' α' ℂ →ₗ[ℂ] Matrix α α ℂ}
    (hT : IsChannel T) (hS : IsChannel S) (hTM : ∀ v, T (verticalTensor M v) = verticalTensor N v)
    (hSN : ∀ v, S (verticalTensor N v) = verticalTensor M v) : D₁.Matched D₂ := by
  cases isEmpty_or_nonempty (Fin D₁.labelCount) with
  | inl h₁ =>
    have h₂ : IsEmpty (Fin D₂.labelCount) := D₂.isEmpty_labelCount fun v ↦ by
      rw [← hTM, D₁.verticalTensor_eq_zero h₁, map_zero]
    exact ⟨Equiv.equivOfIsEmpty _ _, h₁.elim⟩
  | inr h₁ =>
  have h₂ : Nonempty (Fin D₂.labelCount) := by
    by_contra h₂
    exact not_isEmpty_iff.2 h₁ (D₁.isEmpty_labelCount fun v ↦ by
      rw [← hSN, D₂.verticalTensor_eq_zero (not_nonempty_iff.1 h₂), map_zero])
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hΨ₁, h₁⟩ := D₁.exists_isChannel_sectorSum h₁
  obtain ⟨Φ₂, Ψ₂, hΦ₂, hΨ₂, h₂⟩ := D₂.exists_isChannel_sectorSum h₂
  let V₁ : Fin D × Fin D → ∀ k, Matrix (Fin (D₁.bondDim k)) (Fin (D₁.bondDim k)) ℂ := fun v k ↦
    D₁.sectorTrace k • D₁.tensor k v
  let V₂ : Fin D × Fin D → ∀ k, Matrix (Fin (D₂.bondDim k)) (Fin (D₂.bondDim k)) ℂ := fun v k ↦
    D₂.sectorTrace k • D₂.tensor k v
  have hT' := isChannel_comp hΨ₁ (isChannel_comp hT hΦ₂)
  have hS' := isChannel_comp hΨ₂ (isChannel_comp hS hΦ₁)
  let T' := Matrix.directSumDiagonalCompression ∘ₗ ((Φ₂ ∘ₗ T) ∘ₗ Ψ₁) ∘ₗ
    Matrix.directSumDiagonalEmbedding (n := fun k ↦ Fin (D₁.bondDim k))
  let S' := Matrix.directSumDiagonalCompression ∘ₗ ((Φ₁ ∘ₗ S) ∘ₗ Ψ₂) ∘ₗ
    Matrix.directSumDiagonalEmbedding (n := fun k ↦ Fin (D₂.bondDim k))
  have hTV : ∀ v, T' (V₁ v) = V₂ v := fun v ↦ by
    simp only [T', LinearMap.comp_apply, Matrix.directSumDiagonalEmbedding_apply, V₁, (h₁ v).2,
      hTM, (h₂ v).1]
    exact Matrix.directSumDiagonalCompression_embedding (V₂ v)
  have hSV : ∀ v, S' (V₂ v) = V₁ v := fun v ↦ by
    simp only [S', LinearMap.comp_apply, Matrix.directSumDiagonalEmbedding_apply, V₂, (h₂ v).2,
      hSN, (h₁ v).1]
    exact Matrix.directSumDiagonalCompression_embedding (V₁ v)
  -- Both composites fix the letters, whose products span the direct sum.
  have hST : S' ∘ₗ T' = LinearMap.id := by
    obtain ⟨L, hL, hspan⟩ := D₁.exists_span_prod_eq_top
    exact (hT'.isKrausDirectSumMap.comp hS'.isKrausDirectSumMap).eq_id_of_span_prod_eq_top
      (fun X ↦ (hS'.isTracePreservingDirectSumMap _).trans (hT'.isTracePreservingDirectSumMap X))
      V₁ (fun v ↦ (congrArg S' (hTV v)).trans (hSV v)) hL hspan
  have hTS : T' ∘ₗ S' = LinearMap.id := by
    obtain ⟨L, hL, hspan⟩ := D₂.exists_span_prod_eq_top
    exact (hS'.isKrausDirectSumMap.comp hT'.isKrausDirectSumMap).eq_id_of_span_prod_eq_top
      (fun X ↦ (hT'.isTracePreservingDirectSumMap _).trans (hS'.isTracePreservingDirectSumMap X))
      V₂ (fun v ↦ (congrArg T' (hSV v)).trans (hTV v)) hL hspan
  have : ∀ k, NeZero (D₁.bondDim k) := fun k ↦
    ⟨(D₁.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero⟩
  have : ∀ k, NeZero (D₂.bondDim k) := fun k ↦
    ⟨(D₂.isBasisOfNormalTensors.blocks_normal k).bondDim_ne_zero⟩
  obtain ⟨f, hdim, U, hU, -⟩ :=
    Matrix.exists_blockEquiv_dim_eq_unitary_forward_of_mutual_inverse_kraus_direct_sum_maps T' S'
      hT'.isKrausDirectSumMap hS'.isKrausDirectSumMap hT'.isTracePreservingDirectSumMap
      hS'.isTracePreservingDirectSumMap hST hTS
  refine ⟨f, fun i ↦ ?_⟩
  obtain ⟨htr, hV⟩ := eq_and_exists_unitary (hdim i)
    (D₁.isBasisOfNormalTensors.blocks_normal i) (D₂.isBasisOfNormalTensors.blocks_normal (f i))
    (D₁.sectorTrace_pos i) (D₂.sectorTrace_pos (f i)) (U i) fun v ↦ by
      have h := congrFun (hTV v) (f i)
      rw [← Finset.univ_sum_single (V₁ v), map_sum, Finset.sum_apply,
        Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [hU, Pi.single_eq_of_ne (f.injective.ne hj.symm)]) (by simp), hU,
        Pi.single_eq_same] at h
      exact h.symm
  exact ⟨hV, htr⟩

end MPOTensor.CPSVVerticalDecomposition
