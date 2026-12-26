/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.PhysicalSector.NeighboringTraceObstruction
public import TNLean.MPS.Operator.Product.BlockOp
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.KrausMap.SupportCompletion
import TNLean.MPS.MPDO.Vertical.MatchedSectors

/-!
# Channels between the closures of a tensor with a physical-sector factorization

Let `K` have a physical-sector factorization with left and right tensors `l_k`, `r_k` and positive
semidefinite neighboring operators `η_{k,h}`, and let `T_{k,h} = tr η_{k,h}`. In suitable
coordinates every physical slice of the blocked tensor `K^{[n]}` is
`⊕_{k,h} l_k[β] ⊗ r_h[α] ⊗ N_{k,h}` with positive semidefinite `N_{k,h}` of trace `(T^{n-1})_{k,h}`
which do not depend on `β` and `α`. Discarding one family `N` and preparing another one with the
same traces is a channel. Hence some channel takes the closures of `m` sites to those of `n` sites
whenever `T^{m-1} = T^{n-1}`. There are two cases.

* If `T` has rank one, `T_{k,h} = a_k b_h` with `∑ a_k b_k = 1`, then `T² = T` and the channels
  exist for all `m, n ≥ 2`. This is Proposition C.7.
* If the physical-trace transfer of `K` is idempotent, then `T³ = T²` and the channels exist for all
  `m, n ≥ 3`. This is what remains of Proposition C.15, which asserts them for `m = 2` and `n = 3`.

## Main results

* `MPOTensor.PhysicalSectorFactorization.exists_isChannel_physCloseN_of_traceMatrix_pow_eq`
* `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.exists_isChannel_physCloseN`
* `MPOTensor.PhysicalSectorFactorization.exists_isChannel_physCloseN_of_physTraceTransfer_sq`

**Local fix (zero-weight quotient):** the source divides by `tr η_{k,h}`; where this vanishes, any
state is prepared. Documented in
`docs/paper-gaps/cpgsv17_mpdo_zero_weight_preparation_completion.tex`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.2, Proposition C.7,
  lines 1510--1563, and Proposition `prop2to5`, lines 1810--1825
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix

/-- Conjugating a block diagonal matrix by `W` is the sum over the blocks of the conjugations by the
corresponding columns of `W`. -/
private theorem mul_blockDiagonal'_mul_conjTranspose {α ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ι → Type*} [∀ i, Fintype (n i)] (W : Matrix α (Σ i, n i) ℂ)
    (B : ∀ i, Matrix (n i) (n i) ℂ) :
    W * blockDiagonal' B * Wᴴ =
      ∑ i, W.submatrix id (Sigma.mk i) * B i * (W.submatrix id (Sigma.mk i))ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply, submatrix_apply, id,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ congrArg (· * _) ?_
  rw [Fintype.sum_eq_single i fun j hj ↦ ?_]
  · exact Finset.sum_congr rfl fun y _ ↦ by rw [blockDiagonal'_apply_eq]
  · exact Finset.sum_eq_zero fun y _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]

/-- The restrictions of an isometry to the blocks of its domain are isometries with pairwise
orthogonal ranges. -/
private theorem isometry_submatrix_sigma {α ι : Type*} [Fintype α] [DecidableEq ι] {n : ι → Type*}
    [∀ i, DecidableEq (n i)] {W : Matrix α (Σ i, n i) ℂ} (hW : Wᴴ * W = 1) :
    (∀ i, (W.submatrix id (Sigma.mk i))ᴴ * W.submatrix id (Sigma.mk i) = 1) ∧
      ∀ i j, i ≠ j → (W.submatrix id (Sigma.mk i))ᴴ * W.submatrix id (Sigma.mk j) = 0 := by
  have h (i j u v) : ((W.submatrix id (Sigma.mk i))ᴴ * W.submatrix id (Sigma.mk j)) u v =
      (1 : Matrix (Σ i, n i) (Σ i, n i) ℂ) ⟨i, u⟩ ⟨j, v⟩ := by
    rw [← hW]; rfl
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩ <;> ext u v <;> rw [h]
  · simp [Matrix.one_apply]
  · exact Matrix.one_apply_ne fun h ↦ hij (congrArg Sigma.fst h)

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- The matrix `T_{k,h} = tr η_{k,h}` of the traces of the neighboring operators.

Source: arXiv:1606.00608, Appendix C.2, equation `Tkn`, lines 1480--1482. -/
noncomputable def traceMatrix (F : PhysicalSectorFactorization K) :
    Matrix (Fin F.sectorCount) (Fin F.sectorCount) ℂ :=
  Matrix.of fun k h ↦ (F.neighboringOperator k h).trace

/-- If the physical-trace transfer `E` is idempotent, then `T³ = T²`: with the matrices `L` and `Q`
of the traces of the left and right tensors, `E = L Q` and `T = Q L`. -/
theorem traceMatrix_pow_three (F : PhysicalSectorFactorization K)
    (hE : physTraceTransfer K * physTraceTransfer K = physTraceTransfer K) :
    F.traceMatrix ^ 3 = F.traceMatrix ^ 2 := by
  have hT : F.traceMatrix = F.rightTraceMatrix * F.leftTraceMatrix := by
    ext k h
    exact (F.rightTraceMatrix_mul_leftTraceMatrix_apply k h).symm
  rw [F.physTraceTransfer_eq_leftTraceMatrix_mul_rightTraceMatrix] at hE
  calc F.traceMatrix ^ 3
      = F.rightTraceMatrix * (F.leftTraceMatrix * F.rightTraceMatrix *
          (F.leftTraceMatrix * F.rightTraceMatrix)) * F.leftTraceMatrix := by
        rw [hT]; simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    _ = F.traceMatrix ^ 2 := by
        rw [hE, hT]; simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]

/-- The coordinates of a tensor whose outer legs are the left leg of sector `x.1` and the right leg
of sector `x.2`, with an inner space `E x`. -/
abbrev OuterIndex (F : PhysicalSectorFactorization K)
    (E : Fin F.sectorCount × Fin F.sectorCount → Type) :=
  (x : Fin F.sectorCount × Fin F.sectorCount) × (Fin (F.leftDim x.1) × Fin (F.rightDim x.2)) × E x

/-- The inner space of a product of two tensors with inner spaces `E` and `E'`. -/
private abbrev InnerIndex (F : PhysicalSectorFactorization K)
    (E E' : Fin F.sectorCount × Fin F.sectorCount → Type)
    (x : Fin F.sectorCount × Fin F.sectorCount) :=
  (y : Fin F.sectorCount × Fin F.sectorCount) ×
    E (x.1, y.1) × F.NeighborIndex y.1 y.2 × E' (y.2, x.2)

/-- The physical slices of `M` are, in the coordinates given by an isometry, the block diagonal
matrices `⊕_{k,h} l_k[β] ⊗ r_h[α] ⊗ N_{k,h}` with positive semidefinite `N_{k,h}` of trace
`t_{k,h}`. -/
def HasOuterForm (F : PhysicalSectorFactorization K) {α : Type*} [Fintype α]
    (M : MPTensor (α × α) (Fin D)) (t : Matrix (Fin F.sectorCount) (Fin F.sectorCount) ℂ) : Prop :=
  ∃ (E : Fin F.sectorCount × Fin F.sectorCount → Type) (_ : ∀ x, Fintype (E x))
    (_ : ∀ x, DecidableEq (E x)) (N : ∀ x, Matrix (E x) (E x) ℂ)
    (W : Matrix α (F.OuterIndex E) ℂ),
    (∀ x, (N x).PosSemidef) ∧ (∀ x, (N x).trace = t x.1 x.2) ∧ Wᴴ * W = 1 ∧
      ∀ b a, physicalSlice M b a =
        W * blockDiagonal' (fun x ↦ (F.leftTensor x.1 b ⊗ₖ F.rightTensor x.2 a) ⊗ₖ N x) * Wᴴ

variable (F : PhysicalSectorFactorization K)

/-- One site has the outer form with the identity matrix as traces. -/
private theorem hasOuterForm_one : F.HasOuterForm (K.blockOp 1) 1 := by
  let ψ : F.OuterIndex (fun x ↦ PLift (x.1 = x.2)) ≃
      ((k : Fin F.sectorCount) × Fin (F.leftDim k) × Fin (F.rightDim k)) :=
    { toFun := fun ⟨(k, _), (l, r), h⟩ ↦ ⟨k, l, Fin.cast (by rw [← h.down]) r⟩
      invFun := fun ⟨k, l, r⟩ ↦ ⟨(k, k), (l, r), ⟨rfl⟩⟩
      left_inv := by
        rintro ⟨⟨k, p⟩, ⟨l, r⟩, ⟨h⟩⟩
        obtain rfl : k = p := h
        rfl
      right_inv := by rintro ⟨k, l, r⟩; rfl }
  have hU : F.physicalIsometry * F.physicalIsometryᴴ = 1 :=
    mul_eq_one_comm.mp F.physicalIsometry_isometry
  let e := Equiv.funUnique (Fin 1) (Fin d)
  let g := ψ.trans F.sectorEquiv.symm
  refine ⟨_, inferInstance, inferInstance, fun _ ↦ 1, F.physicalIsometryᴴ.submatrix e g,
    fun _ ↦ PosSemidef.one, fun x ↦ ?_, ?_, fun b a ↦ ?_⟩
  · rw [trace_one]
    by_cases h : x.1 = x.2
    · rw [Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun _ ↦ Subsingleton.elim _ _⟩, h, one_apply_eq,
        Nat.cast_one]
    · have : IsEmpty (PLift (x.1 = x.2)) := ⟨fun p ↦ h p.down⟩
      rw [one_apply_ne h, Fintype.card_eq_zero, Nat.cast_zero]
  · rw [conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv, hU,
      submatrix_one_equiv]
  · have hf : (blockDiagonal' fun x : Fin F.sectorCount × Fin F.sectorCount ↦
        (F.leftTensor x.1 b ⊗ₖ F.rightTensor x.2 a) ⊗ₖ (1 : Matrix (PLift (x.1 = x.2)) _ ℂ)) =
        (F.physicalIsometry * physicalSlice K b a * F.physicalIsometryᴴ).submatrix g g := by
      have h := congrArg (fun A ↦ A.submatrix ψ ψ) (F.factorization b a)
      simp only [reindex_apply, submatrix_submatrix] at h
      refine Eq.trans ?_ h.symm
      ext ⟨⟨k, p⟩, ⟨l, r⟩, ⟨h⟩⟩ ⟨⟨k', p'⟩, ⟨l', r'⟩, ⟨h'⟩⟩
      obtain rfl : k = p := h
      obtain rfl : k' = p' := h'
      by_cases hk : k = k'
      · subst hk
        simp [ψ]
      · rw [submatrix_apply, blockDiagonal'_apply_ne _ _ _ (by simpa using hk)]
        exact (blockDiagonal'_apply_ne _ _ _ hk).symm
    rw [hf, conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv,
      submatrix_mul_equiv]
    have h1 : F.physicalIsometryᴴ * (F.physicalIsometry * physicalSlice K b a *
        F.physicalIsometryᴴ) * F.physicalIsometry = physicalSlice K b a := by
      have hU' := F.physicalIsometry_isometry
      calc _ = (F.physicalIsometryᴴ * F.physicalIsometry) * physicalSlice K b a *
            (F.physicalIsometryᴴ * F.physicalIsometry) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    rw [h1]
    ext i j
    simp [physicalSlice, e]

variable {F}

/-- Contracting two tensors in outer form over their common bond gives the outer form with traces
`t T t'`. The inner operators are `⊕_{h,h'} N_{k,h} ⊗ η_{h,h'} ⊗ N'_{h',p}`. -/
private theorem HasOuterForm.mul {α α' γ : Type*} [Fintype α] [Fintype α'] [Fintype γ]
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {M : MPTensor (α × α) (Fin D)} {M' : MPTensor (α' × α') (Fin D)}
    {L : MPTensor (γ × γ) (Fin D)} (e : γ ≃ α × α')
    {t t' : Matrix (Fin F.sectorCount) (Fin F.sectorCount) ℂ}
    (hM : F.HasOuterForm M t) (hM' : F.HasOuterForm M' t')
    (hL : ∀ b a, physicalSlice L b a =
      (∑ c, physicalSlice M b c ⊗ₖ physicalSlice M' c a).submatrix e e) :
    F.HasOuterForm L (t * F.traceMatrix * t') := by
  obtain ⟨E, _, _, N, W, hN, ht, hW, hs⟩ := hM
  obtain ⟨E', _, _, N', W', hN', ht', hW', hs'⟩ := hM'
  let φ : F.OuterIndex (F.InnerIndex E E') ≃ F.OuterIndex E × F.OuterIndex E' :=
    { toFun := fun ⟨(k, p), (l, r'), ⟨(h, h'), u, (r, l'), u'⟩⟩ ↦
        (⟨(k, h), (l, r), u⟩, ⟨(h', p), (l', r'), u'⟩)
      invFun := fun (⟨(k, h), (l, r), u⟩, ⟨(h', p), (l', r'), u'⟩) ↦
        ⟨(k, p), (l, r'), ⟨(h, h'), u, (r, l'), u'⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdec : ∀ x, DecidableEq (F.InnerIndex E E' x) := inferInstance
  refine ⟨F.InnerIndex E E', inferInstance, hdec, fun x ↦ blockDiagonal' fun y ↦
      N (x.1, y.1) ⊗ₖ (F.neighboringOperator y.1 y.2 ⊗ₖ N' (y.2, x.2)),
    (W ⊗ₖ W').submatrix e φ, fun x ↦ PosSemidef.blockDiagonal' _ fun y ↦
      (hN _).kronecker ((hη _ _).kronecker (hN' _)), fun x ↦ ?_, ?_, fun b a ↦ ?_⟩
  · rw [trace_blockDiagonal']
    simp only [trace_kronecker, ht, ht', Matrix.mul_apply, traceMatrix, of_apply, Finset.sum_mul,
      Fintype.sum_prod_type, mul_assoc]
    exact Finset.sum_comm
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, hW, hW', one_kronecker_one, submatrix_one_equiv]
  · have key : (blockDiagonal' fun x : Fin F.sectorCount × Fin F.sectorCount ↦
        (F.leftTensor x.1 b ⊗ₖ F.rightTensor x.2 a) ⊗ₖ blockDiagonal'
          fun y : Fin F.sectorCount × Fin F.sectorCount ↦
          N (x.1, y.1) ⊗ₖ (F.neighboringOperator y.1 y.2 ⊗ₖ N' (y.2, x.2))) =
        (∑ c, (blockDiagonal' fun x ↦ (F.leftTensor x.1 b ⊗ₖ F.rightTensor x.2 c) ⊗ₖ N x) ⊗ₖ
          blockDiagonal' fun x ↦ (F.leftTensor x.1 c ⊗ₖ F.rightTensor x.2 a) ⊗ₖ N' x).submatrix
            φ φ := by
      ext ⟨⟨k, p⟩, ⟨l, r'⟩, ⟨⟨h, h'⟩, u, ⟨r, l'⟩, u'⟩⟩
        ⟨⟨k₂, p₂⟩, ⟨l₂, r₂'⟩, ⟨⟨h₂, h₂'⟩, u₂, ⟨r₂, l₂'⟩, u₂'⟩⟩
      simp only [submatrix_apply, Matrix.sum_apply, kronecker_apply, φ, Equiv.coe_fn_mk]
      by_cases hk : k = k₂ ∧ p = p₂
      · obtain ⟨rfl, rfl⟩ := hk
        by_cases hh : h = h₂ ∧ h' = h₂'
        · obtain ⟨rfl, rfl⟩ := hh
          simp only [blockDiagonal'_apply_eq, kronecker_apply, neighboringOperator, of_apply,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [blockDiagonal'_apply_eq, kronecker_apply,
            blockDiagonal'_apply_ne _ _ _ (by simpa using hh), mul_zero]
          refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
          by_cases h1 : h = h₂
          · rw [blockDiagonal'_apply_ne
              (fun x ↦ (F.leftTensor x.1 c ⊗ₖ F.rightTensor x.2 a) ⊗ₖ N' x)
              _ _ (by simpa using fun h2 ↦ hh ⟨h1, h2⟩), mul_zero]
          · rw [blockDiagonal'_apply_ne _ _ _ (by simpa using h1), zero_mul]
      · rw [blockDiagonal'_apply_ne _ _ _ (by simpa using hk)]
        refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
        by_cases h1 : k = k₂
        · rw [blockDiagonal'_apply_ne (fun x ↦ (F.leftTensor x.1 c ⊗ₖ F.rightTensor x.2 a) ⊗ₖ N' x)
            _ _ (by simpa using fun _ h2 ↦ hk ⟨h1, h2⟩), mul_zero]
        · rw [blockDiagonal'_apply_ne _ _ _ (by simpa using fun h ↦ absurd h h1), zero_mul]
    rw [key, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hL]
    congr 1
    simp only [hs, hs', Matrix.mul_sum, Matrix.sum_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul]

/-- The blocked tensor `K^{[n+1]}` has the outer form with traces `T^n`. -/
theorem hasOuterForm_blockOp (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) (n : ℕ) :
    F.HasOuterForm (K.blockOp (n + 1)) (F.traceMatrix ^ n) := by
  induction n with
  | zero => simpa using F.hasOuterForm_one
  | succ n ih =>
    have h := F.hasOuterForm_one.mul hη
      ((Fin.consEquiv fun _ : Fin (n + 1 + 1) ↦ Fin d).symm.trans
        ((Equiv.funUnique (Fin 1) (Fin d)).symm.prodCongr (Equiv.refl _)))
      ih (L := K.blockOp (n + 1 + 1)) fun b a ↦ by
        ext i j
        simp [physicalSlice, MPTensor.blockOp_succ_apply K (n + 1), Matrix.mul_apply,
          Matrix.sum_apply, Fin.consEquiv, Fin.tail_def, Function.comp_def,
          Matrix.one_apply]
    rwa [Matrix.one_mul, ← pow_succ'] at h

/-- Two tensors with outer forms of equal traces are related by a channel. -/
theorem HasOuterForm.exists_isChannel {α α' : Type*} [Fintype α] [Fintype α']
    [Nonempty α'] {M : MPTensor (α × α) (Fin D)} {M' : MPTensor (α' × α') (Fin D)}
    {t : Matrix (Fin F.sectorCount) (Fin F.sectorCount) ℂ}
    (hM : F.HasOuterForm M t) (hM' : F.HasOuterForm M' t) :
    ∃ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α' α' ℂ, IsChannel Φ ∧
      ∀ b a, Φ (physicalSlice M b a) = physicalSlice M' b a := by
  classical
  obtain ⟨E, _, _, N, W, -, ht, hW, hs⟩ := hM
  obtain ⟨E', _, _, N', W', hN', ht', hW', hs'⟩ := hM'
  -- in each block, prepare the inner operator of the second tensor
  have hprep (x : Fin F.sectorCount × Fin F.sectorCount) :
      ∃ S : Matrix (Fin (F.leftDim x.1) × Fin (F.rightDim x.2))
          (Fin (F.leftDim x.1) × Fin (F.rightDim x.2)) ℂ →ₗ[ℂ] Matrix α' α' ℂ, IsChannel S ∧
        ∀ X, t x.1 x.2 • S X = W'.submatrix id (Sigma.mk x) * (X ⊗ₖ N' x) *
          (W'.submatrix id (Sigma.mk x))ᴴ := by
    by_cases h0 : t x.1 x.2 = 0
    · have hN0 : N' x = 0 := (hN' x).trace_eq_zero_iff.mp ((ht' x).trans h0)
      exact ⟨_, tracePrepareMap_isChannel (faithfulDensity α')
        (faithfulDensity_posDef α').posSemidef (faithfulDensity_trace α'),
        fun X ↦ by simp [h0, hN0]⟩
    · have hinv : 0 ≤ (t x.1 x.2)⁻¹ := by
        rw [← ht' x]; exact inv_nonneg.mpr (hN' x).trace_nonneg
      refine ⟨singleKrausMap (W'.submatrix id (Sigma.mk x)) ∘ₗ
        preparationMap ((t x.1 x.2)⁻¹ • N' x), isChannel_comp
          (preparationMap_isChannel _ ((hN' x).smul hinv) (by
            rw [trace_smul, ht', smul_eq_mul, inv_mul_cancel₀ h0]))
          (singleKrausMap_isChannel _ ((isometry_submatrix_sigma hW').1 x)), fun X ↦ ?_⟩
      change t x.1 x.2 • singleKrausMap _ (X ⊗ₖ ((t x.1 x.2)⁻¹ • N' x)) = _
      rw [singleKrausMap_apply, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mul_inv_cancel₀ h0, one_smul]
  choose S hS hSt using fun x ↦ hprep x
  obtain ⟨Φ, hΦ, hΦV⟩ := exists_isChannel_of_orthogonal_isometries (fun _ ↦ ‹_›)
    (fun x ↦ W.submatrix id (Sigma.mk x))
    (isometry_submatrix_sigma hW).1 (isometry_submatrix_sigma hW).2
    (fun x ↦ S x ∘ₗ partialTraceRightLM)
    fun x ↦ isChannel_comp partialTraceRightLM_isChannel (hS x)
  refine ⟨Φ, hΦ, fun b a ↦ ?_⟩
  rw [hs, hs', mul_blockDiagonal'_mul_conjTranspose, mul_blockDiagonal'_mul_conjTranspose, hΦV]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hSt, LinearMap.comp_apply, ← map_smul]
  congr 1
  exact (partialTraceRight_kronecker _ _).trans (by rw [ht])

/-- If the matrix `T` of the traces of the positive semidefinite neighboring operators satisfies
`Tᵐ = Tⁿ`, then some channel takes the closure of `m + 1` sites to that of `n + 1` sites, for every
virtual boundary.

Source: arXiv:1606.00608, Appendix C.2, lines 1508--1565, where `T² = T`. -/
theorem exists_isChannel_physCloseN_of_traceMatrix_pow_eq
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) {m n : ℕ}
    (hT : F.traceMatrix ^ m = F.traceMatrix ^ n) :
    ∃ Φ : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ,
      IsChannel Φ ∧ ∀ X, Φ (physCloseN K (m + 1) X) = physCloseN K (n + 1) X := by
  obtain hd | hd := isEmpty_or_nonempty (Fin d)
  · exact ⟨0, ⟨isCPMap_zero, fun _ ↦ by simp [Matrix.trace]⟩, fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨Φ, hΦ, hΦs⟩ := (hasOuterForm_blockOp hη m).exists_isChannel
    (hT ▸ hasOuterForm_blockOp hη n)
  exact ⟨Φ, hΦ, fun X ↦ by
    simp only [← physClose1_blockOp_eq_physCloseN, physClose1_eq_sum_physicalSlice, map_sum,
      map_smul, hΦs]⟩

/-- **Proposition C.7.** If the neighboring operators are positive semidefinite with
`tr η_{k,h} = a_k b_h` and `∑ a_k b_k = 1`, then some channel takes the closure of `m` sites to that
of `n` sites, for all `m, n ≥ 2`. The source states the cases `(2, 3)` and `(3, 2)`.

Source: arXiv:1606.00608, Appendix C.2, Proposition C.7, lines 1510--1563, and lines 1821--1825. -/
theorem NeighboringTraceFactorization.exists_isChannel_physCloseN
    (H : NeighboringTraceFactorization F) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ Φ : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ →ₗ[ℂ] Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      IsChannel Φ ∧ ∀ X, Φ (physCloseN K m X) = physCloseN K n X := by
  have hT : F.traceMatrix * F.traceMatrix = F.traceMatrix := by
    ext k h
    simp only [traceMatrix, Matrix.mul_apply, of_apply, H.trace_neighboringOperator]
    norm_cast
    calc ∑ j, H.a k * H.b j * (H.a j * H.b h) = H.a k * H.b h * ∑ j, H.a j * H.b j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = H.a k * H.b h := by rw [H.sum_mul, mul_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpow (l : ℕ) : F.traceMatrix ^ (l + 1) = F.traceMatrix :=
    IsIdempotentElem.pow_succ_eq l hT
  exact exists_isChannel_physCloseN_of_traceMatrix_pow_eq (m := m + 1) (n := n + 1)
    H.neighboringOperator_pos ((hpow m).trans (hpow n).symm)

/-- If the neighboring operators are positive semidefinite and the physical-trace transfer of `K`
is idempotent, then some channel takes the closure of `m` sites to that of `n` sites, for all
`m, n ≥ 3`.

Source: arXiv:1606.00608, Appendix C.2, lines 1810--1825, where this is claimed for
`(m, n) = (2, 3)`. -/
theorem exists_isChannel_physCloseN_of_physTraceTransfer_sq
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hE : physTraceTransfer K * physTraceTransfer K = physTraceTransfer K) {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ Φ : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ →ₗ[ℂ] Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      IsChannel Φ ∧ ∀ X, Φ (physCloseN K m X) = physCloseN K n X := by
  have hstab (l : ℕ) : F.traceMatrix ^ (l + 2) = F.traceMatrix ^ 2 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [show l + 1 + 2 = (l + 2) + 1 by ring, pow_succ, ih, ← pow_succ,
        F.traceMatrix_pow_three hE]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact exists_isChannel_physCloseN_of_traceMatrix_pow_eq (m := m + 2) (n := n + 2) hη
    ((hstab m).trans (hstab n).symm)

end MPOTensor.PhysicalSectorFactorization
