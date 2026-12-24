/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlock
public import TNLean.MPS.Operator.Product.ActionTensor
public import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
public import TNLean.MPS.Operator.PairAlphabet
public import QICLean.Kraus.BlockingTransfer

/-!
# Compression of matrix product operator products, fusion tensors and action tensors

The asymmetric compression theorem applies verbatim to matrix product operators once a pair of
physical indices is read as one letter.  This file records three consequences.

* The stacked product `B^{ij} = ∑_m M_α^{im} ⊗ M_β^{mj}` of two MPO tensors, whose periodic
  operators decompose as `O_N(B) = ∑_{γ,μ} λ_{γμ}^N O_N(M_γ)` with normal `M_γ` and nonzero
  weights, compresses onto every weighted block
  (`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.7, Theorem 7.12,
  `cor:p5-mpo-product`).
* An MPO group representation `U_g U_h = U_{gh}` by normal tensors, not necessarily unitary,
  has fusion tensors that decompose the product of two tensors at every length, with a
  nilpotent off-diagonal remainder (Garre-Rubio--Lootens--Molnár, arXiv:2203.12563,
  equation `fusiontensorG2` and the lemma at line 1211; the original statement
  is Molnár--Ge--Schuch--Cirac, arXiv:1706.07329v2, Proposition 20).
* A matrix product state whose periodic vector is carried by an MPO to the periodic vector of
  a normal tensor has action tensors that decompose the action at every length
  (arXiv:2203.12563, equation `mpoMPSsten`).

The weights of a group representation are all one; the weighted form is what covers the
non-invertible case in which the acted state decomposes over several blocks.

## Main results

* `MPOTensor.GroupFamily.IsNormalRepresentation`: a group-indexed family of MPO tensors that
  are normal on the pair alphabet, with the exact positive-length operator law.
* `MPOTensor.left_mul_evalWord_mul_right_smul`: the compression identity
  `W B^{i₁j₁} ⋯ B^{i_Nj_N} V = λ^N M^{i₁j₁} ⋯ M^{i_Nj_N}`, the note's
  `eq:p5-mpo-product-compression`.
* `MPOTensor.exists_multiBlockCompression_mulTensor_of_mpo_eq_sum`: Theorem 7.12 itself.
* `MPOTensor.GroupFamily.IsNormalRepresentation.exists_fusionTensors`: the fusion tensors of
  an MPO group representation by normal tensors, with the sharpened nilpotency length.
* `MPOTensor.exists_isReduction_actTensor_of_isNormal`: the action tensors of a single target
  block.
* `MPOTensor.exists_multiBlockCompression_actTensor_of_isNormal`: the action tensors of a
  weighted family of target blocks.
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] {ι : Type*} [DecidableEq ι]

/-! ### Compression of a product of matrix product operators -/

omit [Fintype α] in
/-- **The compression identity for matrix product operators** (P5 note, Theorem 7.12,
`eq:p5-mpo-product-compression`). Compressing a length-`N` pair word of an MPO tensor `B` onto
the slot `s` of a multi-block compression whose blocks are the weighted doubled-index views
`λ s • (C s)` returns the corresponding pair word of `C s` scaled by `λ s ^ N`. -/
theorem left_mul_evalWord_mul_right_smul {DB : ℕ} {Dγ : ι → ℕ} {B : MPTensor (α × α) (Fin DB)}
    {S : Finset ι} {lam : ι → ℂ} {C : ∀ s, MPTensor (α × α) (Fin (Dγ s))}
    (P : MPSTensor.MultiBlockCompression B S fun s => lam s • C s)
    (s : {s // s ∈ S}) {N : ℕ} (σ τ : Fin N → α) :
    P.left s * evalWord B (List.ofFn σ) (List.ofFn τ) * P.right s =
      lam s.val ^ N • evalWord (C s.val) (List.ofFn σ) (List.ofFn τ) := by
  have h := P.left_mul_evalWord_mul_right_smul s (List.ofFn fun k => (σ k, τ k))
  rw [List.length_ofFn] at h
  simpa only [kraus_evalWord_ofFn_pair] using h

/-- **Compression of an MPO product** (P5 note, Theorem 7.12, `cor:p5-mpo-product`). Let the
periodic operators of the stacked product `B^{ij} = ∑_m M_α^{im} ⊗ M_β^{mj}` decompose as
`O_N(B) = ∑_{s ∈ S} λ_s^N O_N(M_s)` at every positive length, with normal MPO tensors `M_s` of
positive bond dimension and nonzero weights `λ_s`.  Then the stacked product admits a
multi-block compression onto the weighted blocks on the pair alphabet.

Reading the conclusions: `MPSTensor.MultiBlockCompression.left_mul_right_self` gives
`W_s V_s = 1`, `MPOTensor.left_mul_evalWord_mul_right_smul` gives
`W_s B^{i₁j₁} ⋯ B^{i_Nj_N} V_s = λ_s^N M_s^{i₁j₁} ⋯ M_s^{i_Nj_N}`,
`MPSTensor.MultiBlockCompression.left_mul_right_of_ne` gives the mutual biorthogonality of
distinct slots, and `MPSTensor.MultiBlockCompression.evalWord_remainder_eq_zero` gives the
nilpotency of the remainder. -/
theorem exists_multiBlockCompression_mulTensor_of_mpo_eq_sum {Dα Dβ : ℕ} {Dγ : ι → ℕ}
    (Mα : MPTensor (α × α) (Fin Dα)) (Mβ : MPTensor (α × α) (Fin Dβ))
    (S : Finset ι) (lam : ι → ℂ)
    (Mγ : ∀ s, MPTensor (α × α) (Fin (Dγ s))) (hlam : ∀ s ∈ S, lam s ≠ 0)
    (hMγ : ∀ s ∈ S, Kraus.IsNormal (Mγ s)) (hD : ∀ s ∈ S, 0 < Dγ s)
    (hmpo : ∀ N : ℕ, 0 < N →
      mpo (mulTensor Mα Mβ) N = ∑ s ∈ S, lam s ^ N • mpo (Mγ s) N) :
    Nonempty (MPSTensor.MultiBlockCompression (mulTensor Mα Mβ) S fun s => lam s • Mγ s) := by
  refine MPSTensor.exists_weightedMultiBlockCompression_of_isNormal S lam Mγ hlam hMγ hD _ ?_
  intro N hN ρ
  rw [mpv_eq_mpo, hmpo N hN, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by
    rw [Matrix.smul_apply, smul_eq_mul, mpv_eq_mpo]

/-! ### Fusion tensors of a matrix product operator group representation -/

namespace GroupFamily

universe u

variable {G : Type u} [Group G]

/-- A group-indexed family of matrix product operator tensors represents the
group with normal tensors when every tensor is normal on the pair alphabet and the
periodic operators multiply exactly as the group on every nonempty chain.

Source: arXiv:2502.20257, lines 1403--1407 (the representation law), and
Garre-Rubio--Lootens--Molnár, arXiv:2203.12563, `REsubmission.tex` line 1211,
whose lemma on fusion tensors asks for an injective, not necessarily unitary,
representation.  Normality of the tensors is weaker than injectivity and is the
hypothesis under which the fusion tensors exist, see
`MPOTensor.GroupFamily.IsNormalRepresentation.exists_fusionTensors`.  Neither
unitarity nor the identity law `U_e = 1` is required: the lemma at line 1211 lists `U_e = 1`
among its hypotheses, but the fusion-tensor statement it quotes from Molnár et al. assumes only
`U_g U_h = U_{gh}` and injectivity (line 1001), and line 1216 remarks that `U_e = 1` can be
weakened to `U_e` a projector. -/
structure IsNormalRepresentation (F : GroupFamily G α) : Prop where
  /-- Every tensor `T_g` is normal on the pair alphabet. This is weaker than the injectivity of
  arXiv:2203.12563, `REsubmission.tex` line 1211, which it replaces. -/
  isNormal : ∀ g, Kraus.IsNormal (F.tensor g)
  /-- The representation law `U_g U_h = U_{gh}` on every nonempty periodic chain
  (arXiv:2203.12563, line 1211; arXiv:2502.20257, lines 1403--1407). -/
  operator_mul : ∀ g h N, 0 < N →
    mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N

/-- An exact representation by simple injective tensors has normal tensors: injective tensors
are normal, and the representation law is shared.

Source: arXiv:2203.12563, line 1211 (the injective representations the fusion-tensor lemma
covers); arXiv:2502.20257, lines 1403--1407 (the representation law). -/
theorem IsRepresentation.isNormalRepresentation [DecidableEq α] {F : GroupFamily G α}
    (hF : F.IsRepresentation) : F.IsNormalRepresentation :=
  ⟨fun g ↦ (hF.isInjective g).isNormal, hF.operator_mul⟩

/-- Relabelling the physical index of an injective blocked tensor keeps it injective. -/
theorem _root_.Kraus.IsInjective.block_reindexPhysical {α β : Type*} {D : ℕ}
    {A : MPTensor β (Fin D)} {m : ℕ} (hA : Kraus.IsInjective (Kraus.block A m)) (e : α ≃ β) :
    Kraus.IsInjective (Kraus.block (Kraus.reindexPhysical e A) m) := by
  unfold Kraus.IsInjective at hA ⊢
  have hfn : Kraus.block (Kraus.reindexPhysical e A) m =
      Kraus.block A m ∘ (Equiv.arrowCongr (Equiv.refl (Fin m)) e) := by
    funext s
    simp only [Function.comp_def, Kraus.block_apply, Kraus.evalWord_reindexPhysical, List.map_ofFn]
    rfl
  rw [hfn, (Equiv.arrowCongr (Equiv.refl (Fin m)) e).surjective.range_comp]
  exact hA

/-- Positive physical blocking preserves `IsNormalRepresentation`. -/
theorem IsNormalRepresentation.block {F : GroupFamily G α} (hF : F.IsNormalRepresentation)
    {L : ℕ} (hL : 0 < L) :
    (F.block L).IsNormalRepresentation where
  isNormal g := by
    obtain ⟨m, hm, hinj⟩ := (hF.isNormal g).block hL
    refine ⟨m, hm, ?_⟩
    rw [Kraus.isNBlkInjective_iff_isInjective_block] at hinj ⊢
    dsimp only [GroupFamily.block]
    rw [MPTensor.blockOp_eq_reindexPhysical_block]
    exact hinj.block_reindexPhysical _
  operator_mul g h N hN := by
    classical
    simp only [GroupFamily.block]
    rw [mpo_blockOp, mpo_blockOp, mpo_blockOp]
    change
      (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm) (mpo (F.tensor g) (N * L)) *
        (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor h) (N * L)) =
        (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor (g * h)) (N * L))
    rw [← map_mul, hF.operator_mul g h (N * L) (Nat.mul_pos hN hL)]

/-- Stacking the tensors of `g` and `h` gives the positive-length matrix product
vectors of the tensor of `g * h`.

Source: arXiv:2502.20257, lines 1403--1407. -/
theorem IsNormalRepresentation.sameMPV₂Pos_mulTensor {F : GroupFamily G α}
    (hF : F.IsNormalRepresentation) (g h : G) :
    MPTensor.SameMPV₂Pos (mulTensor (F.tensor g) (F.tensor h)) (F.tensor (g * h)) :=
  sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
    rw [mpo_mulTensor, hF.operator_mul g h N hN]

/-- **Fusion tensors of an MPO group representation** (Garre-Rubio--Lootens--Molnár,
arXiv:2203.12563, equation `fusiontensorG2`, lines 1002--1026, and the lemma at line 1211).
For a representation `U_g U_h = U_{gh}` on every nonempty chain by tensors that are normal
on the pair alphabet, the stacked product of the tensors of `g` and `h` reduces
onto the tensor of `g * h`: there are maps `V` and `W` that intertwine the pair word of the
product with the pair word of the tensor of `g * h` at every length, and the remainder after
the matched sector is removed is nilpotent.

The lemma at line 1211 assumes an injective, not necessarily unitary, representation with
`U_e = 1`.  Injectivity implies normality, and neither unitarity, simplicity, nor the identity
law is used, so this statement carries no hypothesis absent from the source.

The empty pair word gives `V W = 1`, the biorthogonality relations of the fusion tensors that
the paper obtains at `n = 0`.  The nilpotency length is the sharpened bound of the single-block
compression theorem, and is the paper's `ℓ`, "of the order of the bond dimension".

The result is the single-block asymmetric compression theorem of
Molnár--Ge--Schuch--Cirac, arXiv:1706.07329v2, Proposition 20, applied on the pair alphabet;
the paper cites exactly that reference at line 1002.  The weights are absent here because the
representation law `U_g U_h = U_{gh}` is an exact operator identity.  Example D of
`Notes/OpenProblemsTN/strategies/p5_asymmetric_compression_theorem.tex` is the anomalous
instance just outside this hypothesis: the CZX-type matrix product operator squares to
`(-1)^L` times the identity rather than to the identity, so it is covered by the weighted
theorem `MPOTensor.exists_multiBlockCompression_mulTensor_of_mpo_eq_sum` with weight `-1`
instead. -/
theorem IsNormalRepresentation.exists_fusionTensors {F : GroupFamily G α}
    (hF : F.IsNormalRepresentation) (g h : G) :
    ∃ (V : Matrix (Fin (F.bondDim (g * h))) (Fin (F.bondDim g * F.bondDim h)) ℂ)
      (W : Matrix (Fin (F.bondDim g * F.bondDim h)) (Fin (F.bondDim (g * h))) ℂ),
      MPTensor.IsReduction (mulTensor (F.tensor g) (F.tensor h)) (F.tensor (g * h)) V W ∧
        ∀ w : List (α × α),
          F.bondDim g * F.bondDim h - F.bondDim (g * h) + 1 ≤ w.length →
            Kraus.evalWord (fun i => mulTensor (F.tensor g) (F.tensor h) i -
              W * F.tensor (g * h) i * V) w = 0 := by
  exact MPSTensor.exists_isReduction_and_nilpotent_of_isNormal (F.tensor (g * h))
    (hF.isNormal (g * h)) (F.bondDim_pos (g * h)) (mulTensor (F.tensor g) (F.tensor h))
    (hF.sameMPV₂Pos_mulTensor g h)

end GroupFamily

/-! ### Action tensors -/

/-- **Action tensors of an MPO acting on a single block** (Garre-Rubio--Lootens--Molnár,
arXiv:2203.12563, equation `mpoMPSsten`, lines 1070--1090). If the periodic operator of `T`
carries the periodic vector of `Ax` to the periodic vector of a normal tensor `Ay` of positive
bond dimension at every positive length, then the action tensor `T · Ax` reduces onto `Ay`:
there are maps `V` and `W` that decompose the action at every length, with a nilpotent
remainder.

This is the single-block asymmetric compression theorem of Molnár--Ge--Schuch--Cirac,
arXiv:1706.07329v2, Proposition 20, applied to the action tensor, which is the reference the
paper cites at line 1078. -/
theorem exists_isReduction_actTensor_of_isNormal {D Dx Dy : ℕ} (T : MPTensor (α × α) (Fin D))
    (Ax : MPTensor α (Fin Dx)) (Ay : MPTensor α (Fin Dy)) (hAy : Kraus.IsNormal Ay) (hDy : 0 < Dy)
    (hact : ∀ N : ℕ, 0 < N →
      mpo T N *ᵥ (fun τ : Fin N → α => MPTensor.mpv Ax τ) =
        fun σ : Fin N → α => MPTensor.mpv Ay σ) :
    ∃ (V : Matrix (Fin Dy) (Fin (D * Dx)) ℂ) (W : Matrix (Fin (D * Dx)) (Fin Dy) ℂ),
      MPTensor.IsReduction (actTensor T Ax) Ay V W ∧
        ∀ w : List α, D * Dx - Dy + 1 ≤ w.length →
          Kraus.evalWord (fun i => actTensor T Ax i - W * Ay i * V) w = 0 := by
  refine MPSTensor.exists_isReduction_and_nilpotent_of_isNormal Ay hAy hDy (actTensor T Ax)
    fun N hN σ => ?_
  have h := (mpo_mulVec_mpv T Ax N).symm.trans (hact N hN)
  exact congrFun h σ

/-- **Action tensors of an MPO acting on a weighted family of blocks** (P5 note, Theorem 7.8,
`cor:p5-weighted-compression`, applied to the action tensor; Garre-Rubio--Lootens--Molnár,
arXiv:2203.12563, equation `mpoMPSsten`, lines 1070--1090). If the periodic operator of `T`
carries the periodic vector of `Ax` to the weighted sum `∑_{s ∈ S} μ_s^N V_N(A_s)` of the
periodic vectors of normal tensors of positive bond dimension, with nonzero weights, then the
action tensor `T · Ax` admits a multi-block compression onto the weighted blocks.

This is the form needed when the acting operator is not invertible, so that the image of a
block is a superposition of several blocks rather than a single one. -/
theorem exists_multiBlockCompression_actTensor_of_isNormal {D Dx : ℕ} {Dy : ι → ℕ}
    (T : MPTensor (α × α) (Fin D)) (Ax : MPTensor α (Fin Dx)) (S : Finset ι) (μ : ι → ℂ)
    (Ay : ∀ s, MPTensor α (Fin (Dy s))) (hμ : ∀ s ∈ S, μ s ≠ 0)
    (hAy : ∀ s ∈ S, Kraus.IsNormal (Ay s)) (hD : ∀ s ∈ S, 0 < Dy s)
    (hact : ∀ N : ℕ, 0 < N →
      mpo T N *ᵥ (fun τ : Fin N → α => MPTensor.mpv Ax τ) =
        fun σ : Fin N → α => ∑ s ∈ S, μ s ^ N * MPTensor.mpv (Ay s) σ) :
    Nonempty (MPSTensor.MultiBlockCompression (actTensor T Ax) S fun s => μ s • Ay s) :=
  MPSTensor.exists_weightedMultiBlockCompression_of_isNormal S μ Ay hμ hAy hD
    (actTensor T Ax) fun N hN σ =>
      congrFun ((mpo_mulVec_mpv T Ax N).symm.trans (hact N hN)) σ

end MPOTensor
