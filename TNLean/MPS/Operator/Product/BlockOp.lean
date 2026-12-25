/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import TNLean.MPS.Operator.Product.ActionTensor
public import TNLean.MPS.Operator.Periodic.FirstSite
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Kraus.Transfer

/-!
# Operator blocking on words (`MPTensor.blockOp`)

Blocking `L` adjacent sites of an operator tensor `M : MPTensor (α × α') β` replaces the
physical basis `α × α'` by the paired words `(Fin L → α) × (Fin L → α')`, without numbering
words into `Fin (d ^ L)`. As a Kraus family on the pair alphabet it is the canonical reindexing
of `Kraus.block M L` along `(Equiv.arrowProdEquivProdArrow (Fin L) _ _).symm`.

## Main definitions

* `MPTensor.blockOp`: physical blocking of an operator tensor on words of length `L`.
* `MPOTensor.blockOpTwoPairEquiv`: identification of a pair of length-two words with a
  right-associated four-tuple of physical letters.

## Main results

* `MPTensor.blockOp_apply`, `MPTensor.blockOp_eq_reindexPhysical_block`,
  `MPTensor.blockOp_zero`, `MPTensor.blockOp_one`, `MPTensor.blockOp_two_apply`,
  `MPTensor.blockOp_two_finTwoArrowEquiv_symm`, `MPTensor.blockOp_succ_apply`: letter
  evaluation formulas.
* `MPTensor.blockOp_blockOp`, `MPOTensor.evalWord_blockOp_ofFn`,
  `MPOTensor.reindexPhysical_nestedBlockEquiv_blockOp_blockOp`: word evaluation and iterated
  blocking.
* `MPTensor.transferMap_blockOp`,
  `MPTensor.isInjective_blockOp_iff`, `MPTensor.blockOp_smul`,
  `MPTensor.continuous_blockOp`, `Continuous.blockOp`: algebraic, injectivity, transfer, and
  continuity properties.
* `MPOTensor.mpo_blockOp`, `MPOTensor.mpo_apply_prefix_blockOp_suffix`,
  `MPOTensor.blockOp_mulTensor`, `MPOTensor.blockOp_actTensor`,
  `MPOTensor.physicalAdjointTensor_blockOp`, `MPOTensor.blockOp_ketLeftMul`: compatibility
  with periodic operators, stacking, action, adjoints, and one-site physical multiplication.
* `MPOTensor.physTraceTransfer_blockOp`, `MPOTensor.IsPhysicalTraceIdempotent.blockOp`,
  `MPOTensor.IsSourceZCL.blockOp`, `MPOTensor.IsMPDO.blockOp`,
  `MPOTensor.physClose1_blockOp_two`, `MPOTensor.physClose1_blockOp_two_reindex`,
  `MPOTensor.physClose2_blockOp_two_reindex`, `MPOTensor.IsRFPViaTS.blockOp`:
  density-operator, physical-closure, zero-correlation-length, and renormalization-fixed-point
  preservation.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.9, lines 851--856, and Appendix C.4, lines 1952--2017
* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1703.09188,
  Definition `blocking`, lines 297--305
-/

@[expose] public section

universe u u' v

section Core

open scoped Matrix ComplexOrder BigOperators

namespace MPTensor

variable {α : Type u} {α' : Type u'} {β : Type v} [Fintype β] [DecidableEq β]

/-- Blocking `L` adjacent sites of an operator tensor `M : MPTensor (α × α') β`.
A ket word `σ : Fin L → α` and a bra word `τ : Fin L → α'` are paired site by site and
evaluated as the ordered product `M (σ 0, τ 0) * ⋯ * M (σ (L - 1), τ (L - 1))`.

Source: arXiv:1606.00608, lines 317--345 and Theorem 4.9, lines 851--856;
arXiv:1703.09188, Definition `blocking`, lines 297--305. -/
def blockOp (M : MPTensor (α × α') β) (L : ℕ) :
    MPTensor ((Fin L → α) × (Fin L → α')) β :=
  Kraus.reindexPhysical
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α')).symm (Kraus.block M L)

/-- Evaluating a blocked operator tensor gives the Kraus word evaluation of the paired letters. -/
@[simp] theorem blockOp_apply (M : MPTensor (α × α') β) (L : ℕ)
    (σ : Fin L → α) (τ : Fin L → α') :
    M.blockOp L (σ, τ) = Kraus.evalWord M (List.ofFn fun k ↦ (σ k, τ k)) := rfl

/-- `blockOp` is the canonical reindexing of `Kraus.block` on the pair alphabet. -/
theorem blockOp_eq_reindexPhysical_block (M : MPTensor (α × α') β) (L : ℕ) :
    M.blockOp L =
      Kraus.reindexPhysical
        (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α')).symm
        (Kraus.block M L) := rfl

/-- Blocking zero sites gives the identity matrix on the bond space. -/
@[simp] theorem blockOp_zero (M : MPTensor (α × α') β)
    (σ : Fin 0 → α) (τ : Fin 0 → α') :
    M.blockOp 0 (σ, τ) = 1 := by
  simp [blockOp_apply]

/-- Blocking one site evaluates the single letter at site `0`. -/
@[simp] theorem blockOp_one (M : MPTensor (α × α') β)
    (σ : Fin 1 → α) (τ : Fin 1 → α') :
    M.blockOp 1 (σ, τ) = M (σ 0, τ 0) := by
  simp [blockOp_apply]

/-- Blocking two sites multiplies the letters at sites `0` and `1`. -/
@[simp] theorem blockOp_two_apply (M : MPTensor (α × α') β)
    (σ : Fin 2 → α) (τ : Fin 2 → α') :
    M.blockOp 2 (σ, τ) = M (σ 0, τ 0) * M (σ 1, τ 1) := by
  simp [blockOp_apply, List.ofFn_succ]

/-- Blocking two sites evaluated on pairs decoded via `finTwoArrowEquiv.symm`. -/
@[simp] theorem blockOp_two_finTwoArrowEquiv_symm (M : MPTensor (α × α') β)
    (i : α × α) (j : α' × α') :
    M.blockOp 2 ((finTwoArrowEquiv α).symm i, (finTwoArrowEquiv α').symm j) =
      M (i.1, j.1) * M (i.2, j.2) := by
  simp [finTwoArrowEquiv_symm_apply]

/-- Blocking `L + 1` sites splits off the first site from the remaining `L` sites. -/
theorem blockOp_succ_apply (M : MPTensor (α × α') β) (L : ℕ)
    (σ : Fin (L + 1) → α) (τ : Fin (L + 1) → α') :
    M.blockOp (L + 1) (σ, τ) =
      M (σ 0, τ 0) * M.blockOp L (σ ∘ Fin.succ, τ ∘ Fin.succ) := by
  simp [blockOp_apply, List.ofFn_succ, Function.comp_def]

/-- Blocking `K` blocks of length `L` is blocking `K * L` sites. -/
theorem blockOp_blockOp (M : MPTensor (α × α') β) (L K : ℕ)
    (σ : Fin K → Fin L → α) (τ : Fin K → Fin L → α') :
    (M.blockOp L).blockOp K (σ, τ) =
      M.blockOp (K * L) (fun k ↦ σ k.divNat k.modNat, fun k ↦ τ k.divNat k.modNat) := by
  have h : (List.ofFn fun k : Fin K ↦ (σ k, τ k)) =
      (List.ofFn fun k : Fin K ↦ fun l : Fin L ↦ (σ k l, τ k l)).map
        (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α')) := by
    simp [List.map_ofFn, Function.comp_def, Equiv.arrowProdEquivProdArrow]
  rw [blockOp_apply, blockOp_eq_reindexPhysical_block, h,
    Kraus.evalWord_reindexPhysical]
  simp only [List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  have hid : (List.ofFn fun k : Fin K ↦ fun l : Fin L ↦ (σ k l, τ k l)).map id =
      List.ofFn fun k : Fin K ↦ fun l : Fin L ↦ (σ k l, τ k l) := List.map_id _
  rw [show (fun x : Fin L → α × α' ↦ x) = id from rfl, hid]
  exact Kraus.block_block M L K fun k l ↦ (σ k l, τ k l)

/-- Rescaling an operator tensor multiplies its `L`-site blocking by `c ^ L`. -/
theorem blockOp_smul (c : ℂ) (M : MPTensor (α × α') β) (L : ℕ) :
    (c • M).blockOp L = c ^ L • M.blockOp L := by
  funext ⟨σ, τ⟩
  change Kraus.evalWord (fun a ↦ c • M a) (List.ofFn fun k ↦ (σ k, τ k)) = _
  rw [Kraus.evalWord_smul, List.length_ofFn]
  rfl

/-- An operator blocking is injective if and only if the pair-alphabet Kraus blocking is. -/
theorem isInjective_blockOp_iff (M : MPTensor (α × α') β) (L : ℕ) :
    Kraus.IsInjective (M.blockOp L) ↔ Kraus.IsInjective (Kraus.block M L) := by
  have h : Set.range (M.blockOp L) = Set.range (Kraus.block M L) :=
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α')).symm.surjective.range_comp _
  simp only [Kraus.IsInjective, h]

/-- The Kraus transfer map of a blocked operator tensor is the `L`-th power of the transfer map. -/
theorem transferMap_blockOp [Fintype α] [Fintype α']
    (M : MPTensor (α × α') β) (L : ℕ) :
    Kraus.mapLM (M.blockOp L) = Kraus.mapLM M ^ L := by
  rw [← Kraus.transferMap_block]
  refine LinearMap.ext fun X ↦ ?_
  simp only [Kraus.transferMap_apply, blockOp_eq_reindexPhysical_block, Kraus.reindexPhysical]
  exact (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α')).symm.sum_comp
    fun w ↦ Kraus.block M L w * X * (Kraus.block M L w)ᴴ

/-- Kraus word evaluation at a fixed word depends continuously on the tensor. -/
private theorem continuous_kraus_evalWord {ι : Type*} (w : List ι) :
    Continuous (fun M : MPTensor ι β ↦ Kraus.evalWord M w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (continuous_apply a).matrix_mul ih

/-- Fixed-length operator blocking is continuous in the tensor entries.

Source: arXiv:1703.09188, proof of Proposition `prop:continuity-index`, lines 747--752. -/
theorem continuous_blockOp (L : ℕ) :
    Continuous (fun M : MPTensor (α × α') β ↦ M.blockOp L) := by
  refine continuous_pi fun ⟨σ, τ⟩ ↦ ?_
  exact continuous_kraus_evalWord (List.ofFn fun k ↦ (σ k, τ k))

end MPTensor

/-- A continuous family of operator tensors remains continuous after any fixed blocking.

Source: arXiv:1703.09188, proof of Proposition `prop:continuity-index`, lines 747--752. -/
theorem Continuous.blockOp {X : Type*} [TopologicalSpace X]
    {α : Type u} {α' : Type u'} {β : Type v} [Fintype β] [DecidableEq β]
    {M : X → MPTensor (α × α') β} (hM : Continuous M) (L : ℕ) :
    Continuous (fun x ↦ (M x).blockOp L) :=
  (MPTensor.continuous_blockOp L).comp hM

end Core

section OperatorProperties

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- Reindexing a matrix by an equivalence and then by its inverse returns the
original matrix. -/
theorem equivReindexMap_symm_apply_self
    {α β : Type*} (e : α ≃ β) (X : Matrix α α ℂ) :
    Matrix.equivReindexMap e.symm (Matrix.equivReindexMap e X) = X := by
  ext i j
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv]

/-- Word evaluation at fixed ket and bra words depends continuously on the MPO tensor.

The recursive proof follows the ordered product in `evalWord`: the head matrix
multiplies the continuously evaluated tail on the left. -/
theorem continuous_evalWord {α : Type*} {D : ℕ} (is js : List α) :
    Continuous (fun M : MPTensor (α × α) (Fin D) ↦ evalWord M is js) := by
  induction is generalizing js with
  | nil =>
      cases js <;> exact continuous_const
  | cons i is ih =>
      cases js with
      | nil => exact continuous_const
      | cons j js =>
          have hhead : Continuous (fun M : MPTensor (α × α) (Fin D) ↦ M (i, j)) :=
            continuous_apply (i, j)
          exact hhead.matrix_mul (ih js)

/-- Evaluating a blocked operator tensor on ket and bra words agrees with `MPOTensor.evalWord`. -/
theorem blockOp_apply_eq_evalWord (M : MPTensor (α × α) (Fin D)) (L : ℕ)
    (σ τ : Fin L → α) :
    M.blockOp L (σ, τ) = evalWord M (List.ofFn σ) (List.ofFn τ) :=
  kraus_evalWord_ofFn_pair M σ τ

/-- Blocking one site is the original operator tensor relabelled by `Equiv.funUnique (Fin 1) α`.

Source: arXiv:1703.09188, Definition `blocking`, lines 297--305. -/
theorem blockOp_one_eq_reindexPhysical (M : MPTensor (α × α) (Fin D)) :
    M.blockOp 1 = reindexPhysical (Equiv.funUnique (Fin 1) α) M := by
  funext ⟨σ, τ⟩
  simp [reindexPhysical]

/-- Word evaluation of a blocked operator tensor on configurations of blocks is word evaluation
of the original tensor on the concatenated configurations. -/
theorem evalWord_blockOp_ofFn (M : MPTensor (α × α) (Fin D)) (L N : ℕ)
    (σ τ : Fin N → Fin L → α) :
    evalWord (M.blockOp L) (List.ofFn σ) (List.ofFn τ) =
      evalWord M
        (List.ofFn (Kraus.blockConfigEquiv α N L σ))
        (List.ofFn (Kraus.blockConfigEquiv α N L τ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [List.ofFn_succ, evalWord_cons, blockOp_apply_eq_evalWord, ih]
      rw [← evalWord_append M _ _ _ _ (by simp)]
      have hconcat : ∀ (f : Fin (N + 1) → Fin L → α),
          List.ofFn (f 0) ++ List.ofFn (Kraus.blockConfigEquiv α N L fun i ↦ f i.succ) =
            List.ofFn (Kraus.blockConfigEquiv α (N + 1) L f) := by
        intro f
        rw [Kraus.ofFn_blockConfigEquiv, Kraus.ofFn_blockConfigEquiv, List.ofFn_succ,
          List.flatMap_cons]
      rw [hconcat σ, hconcat τ]

/-- Reading a word of `p = m * e` letters as `e` blocks of `m` letters, iterated operator
blocking equals direct operator blocking. -/
theorem reindexPhysical_nestedBlockEquiv_blockOp_blockOp (M : MPTensor (α × α) (Fin D))
    {p m e : ℕ} (h : p = m * e) :
    reindexPhysical (MPSTensor.nestedBlockEquiv α h) ((M.blockOp m).blockOp e) = M.blockOp p := by
  subst h
  funext ⟨σ, τ⟩
  simp only [reindexPhysical, blockOp_apply_eq_evalWord, evalWord_blockOp_ofFn]
  have hcfg : ∀ (f : Fin (m * e) → α),
      List.ofFn (Kraus.blockConfigEquiv α e m (MPSTensor.nestedBlockEquiv α rfl f)) =
        List.ofFn f := by
    intro f
    simp only [MPSTensor.nestedBlockEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (List.ofFn_congr (Nat.mul_comm e m).symm f).symm
  rw [hcfg σ, hcfg τ]

/-- Closing a chain of `N` blocked operator tensors gives the closed chain of length `N * L`,
reindexed by `Kraus.blockConfigEquiv`.

Source: arXiv:1606.00608, Appendix C.4, lines 1952--2017. -/
theorem mpo_blockOp (M : MPTensor (α × α) (Fin D)) (L N : ℕ) :
    mpo (M.blockOp L) N =
      Matrix.reindex (Kraus.blockConfigEquiv α N L).symm
        (Kraus.blockConfigEquiv α N L).symm (mpo M (N * L)) := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mpo_apply, mpoMatrixEntry,
    Equiv.symm_symm]
  rw [evalWord_blockOp_ofFn]

/-- The matrix entry of a closed MPO chain is the trace of its residual prefix,
blocked middle, and residual suffix products.

Source: arXiv:1606.00608, Appendix C.4, lines 1952--2017. -/
theorem mpo_apply_prefix_blockOp_suffix
    (U : MPTensor (α × α) (Fin D)) (L p m s : ℕ)
    (i₀ j₀ : Fin p → α) (i₁ j₁ : Fin m → Fin L → α) (i₂ j₂ : Fin s → α) :
    mpo U (p + (m * L + s))
        (Fin.append i₀ (Fin.append (Kraus.blockConfigEquiv α m L i₁) i₂))
        (Fin.append j₀ (Fin.append (Kraus.blockConfigEquiv α m L j₁) j₂)) =
      Matrix.trace
        (evalWord U (List.ofFn i₀) (List.ofFn j₀) *
          evalWord (U.blockOp L) (List.ofFn i₁) (List.ofFn j₁) *
          evalWord U (List.ofFn i₂) (List.ofFn j₂)) := by
  simp only [mpo_apply, mpoMatrixEntry, List.ofFn_fin_append]
  rw [evalWord_append U (List.ofFn i₀) (List.ofFn j₀)
    (List.ofFn (Kraus.blockConfigEquiv α m L i₁) ++ List.ofFn i₂)
    (List.ofFn (Kraus.blockConfigEquiv α m L j₁) ++ List.ofFn j₂) (by simp)]
  rw [evalWord_append U
    (List.ofFn (Kraus.blockConfigEquiv α m L i₁))
    (List.ofFn (Kraus.blockConfigEquiv α m L j₁))
    (List.ofFn i₂) (List.ofFn j₂) (by simp)]
  rw [← evalWord_blockOp_ofFn U L m i₁ j₁, Matrix.mul_assoc]

/-- Positive-length operator blocking preserves the MPDO positivity condition.

Source: arXiv:1606.00608, Appendix C.4, lines 1952--2017. -/
theorem IsMPDO.blockOp [Fintype α] {M : MPTensor (α × α) (Fin D)} (hM : IsMPDO M)
    (L : ℕ) (hL : 0 < L) : IsMPDO (M.blockOp L) := by
  intro N hN
  rw [mpo_blockOp, Matrix.reindex_apply]
  exact (hM (N * L) (Nat.mul_pos hN hL)).submatrix _

/-- Operator blocking commutes with the stacked product of MPO tensors. -/
theorem blockOp_mulTensor [Fintype α] {D₁ D₂ : ℕ}
    (M : MPTensor (α × α) (Fin D₁)) (N : MPTensor (α × α) (Fin D₂)) (L : ℕ) :
    (mulTensor M N).blockOp L = mulTensor (M.blockOp L) (N.blockOp L) := by
  funext ⟨σ, τ⟩
  rw [blockOp_apply_eq_evalWord, mulTensor_apply, evalWord_mulTensor]
  simp only [blockOp_apply_eq_evalWord]

/-- Blocking commutes with the action tensor of an operator tensor on a state tensor.

Source: arXiv:2502.20257, `main.tex` lines 1789--1870. -/
theorem blockOp_actTensor [Fintype α] {D₁ D₂ : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D₂)) (L : ℕ) :
    Kraus.block (actTensor T A) L = actTensor (T.blockOp L) (Kraus.block A L) := by
  funext σ
  rw [Kraus.block_apply, evalWord_actTensor, actTensor_apply]
  simp only [blockOp_apply_eq_evalWord, Kraus.block_apply]

/-- Operator blocking commutes with the physical adjoint.

Source: arXiv:1703.09188, lines 390--405. -/
theorem physicalAdjointTensor_blockOp (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    physicalAdjointTensor (U.blockOp L) = (physicalAdjointTensor U).blockOp L := by
  funext ⟨σ, τ⟩
  ext b a
  rw [physicalAdjointTensor_apply, blockOp_apply_eq_evalWord, blockOp_apply_eq_evalWord,
    evalWord_physicalAdjointTensor U _ _ (by simp)]
  rfl

/-- Word evaluation after a one-site ket action expands against `Matrix.piKronecker`. -/
theorem evalWord_ketLeftMul_ofFn [Fintype α]
    (W : MPTensor (α × α) (Fin D)) (Q : Matrix α α ℂ) :
    ∀ (N : ℕ) (s t : Fin N → α),
      evalWord (ketLeftMul W Q) (List.ofFn s) (List.ofFn t) =
        ∑ r : Fin N → α,
          (Matrix.piKronecker fun _ : Fin N ↦ Q) s r •
            evalWord W (List.ofFn r) (List.ofFn t) := by
  intro N
  induction N with
  | zero =>
      intro s t
      simp
  | succ N ih =>
      intro s t
      rw [List.ofFn_succ, List.ofFn_succ, evalWord_cons, ketLeftMul,
        ih (fun n ↦ s n.succ) (fun n ↦ t n.succ)]
      rw [Finset.sum_mul_sum]
      rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ α).sum_comp
        (fun r : Fin (N + 1) → α ↦
          (Matrix.piKronecker fun _ : Fin (N + 1) ↦ Q) s r •
            evalWord W (List.ofFn r) (t 0 :: List.ofFn fun n ↦ t n.succ))]
      simp [← Fintype.sum_prod_type', Fin.consEquiv, Fin.prod_univ_succ,
        Matrix.piKronecker_apply, List.ofFn_succ, evalWord_cons, smul_smul, mul_comm]

/-- Blocking a tensor after a one-site ket action is the ket action of the corresponding
Kronecker power `Matrix.piKronecker` on the blocked tensor.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem blockOp_ketLeftMul [Fintype α] (W : MPTensor (α × α) (Fin D))
    (Q : Matrix α α ℂ) (L : ℕ) :
    (ketLeftMul W Q).blockOp L =
      ketLeftMul (W.blockOp L) (Matrix.piKronecker fun _ : Fin L ↦ Q) := by
  funext ⟨s, t⟩
  simp only [blockOp_apply_eq_evalWord, ketLeftMul, evalWord_ketLeftMul_ofFn]

/-! ### Physical-trace transfer and zero correlation length -/

/-- Blocking raises the physical-trace transfer to the `L`-th power.

Source: arXiv:1606.00608, lines 227--230 and Definition 4.2, lines 735--739. -/
theorem physTraceTransfer_blockOp [Fintype α] (M : MPTensor (α × α) (Fin D)) (L : ℕ) :
    physTraceTransfer (M.blockOp L) = physTraceTransfer M ^ L := by
  induction L with
  | zero =>
      simp [physTraceTransfer]
  | succ L ih =>
      rw [pow_succ', ← ih]
      simp only [physTraceTransfer, MPTensor.blockOp_succ_apply, Finset.sum_mul, Finset.mul_sum]
      rw [← (Fin.consEquiv fun _ : Fin (L + 1) ↦ α).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.consEquiv, Function.comp_def]

/-- Positive-length blocking preserves literal physical-trace idempotence. -/
theorem IsPhysicalTraceIdempotent.blockOp [Fintype α] {M : MPTensor (α × α) (Fin D)}
    (h : IsPhysicalTraceIdempotent M) (L : ℕ) (hL : 0 < L) :
    IsPhysicalTraceIdempotent (M.blockOp L) := by
  rw [IsPhysicalTraceIdempotent, physTraceTransfer_blockOp, h.pow_eq hL.ne']
  exact h

/-- Positive-length blocking preserves the scale-invariant nonzero physical-trace relation. -/
theorem IsSourceZCL.blockOp [Fintype α] {M : MPTensor (α × α) (Fin D)}
    (h : IsSourceZCL M) (L : ℕ) (hL : 0 < L) :
    IsSourceZCL (M.blockOp L) := by
  obtain ⟨h0, lam, hlam, hidem⟩ := h
  have hpow : ∀ k : ℕ, physTraceTransfer M ^ (k + 1) =
      ((lam : ℂ) ^ k) • physTraceTransfer M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, Matrix.smul_mul, hidem, smul_smul, pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  refine ⟨?_, lam ^ (k + 1), pow_pos hlam _, ?_⟩
  · rw [physTraceTransfer_blockOp, hpow k]
    exact smul_ne_zero (pow_ne_zero k hlamC) h0
  · rw [physTraceTransfer_blockOp, hpow k, smul_mul_smul_comm, hidem, smul_smul, smul_smul]
    congr 1
    push_cast
    ring

/-! ### Two-site physical closures and renormalization fixed points -/

/-- Decode a pair of length-two words into four right-associated physical letters. -/
def blockOpTwoPairEquiv (α : Type*) :
    (Fin 2 → α) × (Fin 2 → α) ≃ α × (α × (α × α)) :=
  (Equiv.prodCongr (finTwoArrowEquiv α) (finTwoArrowEquiv α)).trans
    (Equiv.prodAssoc α α (α × α))

/-- The one-site physical closure of an `L`-site blocking is literally the length-`L` physical
closure of the original tensor. -/
theorem physClose1_blockOp_eq_physCloseN (M : MPTensor (α × α) (Fin D)) (L : ℕ) :
    physClose1 (M.blockOp L) = physCloseN M L := by
  ext X σ τ
  rw [physClose1_apply, physCloseN_apply, blockOp_apply_eq_evalWord]

/-- After decoding length-two words into pairs, the one-site closure of `M.blockOp 2` is the
two-site closure of `M`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem physClose1_blockOp_two (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (finTwoArrowEquiv α)
        (finTwoArrowEquiv α)).toLinearMap ∘ₗ physClose1 (M.blockOp 2) =
      physClose2 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv]

/-- Pointwise reindexing form of `physClose1_blockOp_two`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem physClose1_blockOp_two_reindex (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
        (physClose1 (M.blockOp 2) X) = physClose2 M X :=
  LinearMap.congr_fun (physClose1_blockOp_two M) X

/-- After decoding both length-two words into four right-associated letters, the two-site closure
of `M.blockOp 2` is the four-site closure of `M`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem physClose2_blockOp_two (M : MPTensor (α × α) (Fin D)) :
    (Matrix.reindexLinearEquiv ℂ ℂ (blockOpTwoPairEquiv α)
        (blockOpTwoPairEquiv α)).toLinearMap ∘ₗ physClose2 (M.blockOp 2) =
      physClose4 M := by
  ext X i j
  simp [Matrix.coe_reindexLinearEquiv, blockOpTwoPairEquiv, Matrix.mul_assoc]

/-- Pointwise reindexing form of `physClose2_blockOp_two`.

Source: arXiv:1606.00608, Appendix C.4, lines 1955--1979. -/
theorem physClose2_blockOp_two_reindex (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.reindex (blockOpTwoPairEquiv α) (blockOpTwoPairEquiv α)
        (physClose2 (M.blockOp 2) X) = physClose4 M X :=
  LinearMap.congr_fun (physClose2_blockOp_two M) X

/-- After cutting a chain of `2L` sites in the middle, the `2L`-site closure of `M` is the two-site
closure of `M.blockOp L`. -/
theorem physCloseN_add_self_reindex (M : MPTensor (α × α) (Fin D)) (L : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.reindex (Fin.appendEquiv L L).symm (Fin.appendEquiv L L).symm
        (physCloseN M (L + L) X) = physClose2 (M.blockOp L) X := by
  ext i j
  simp [physCloseN_apply, Fin.appendEquiv, List.ofFn_fin_append, evalWord_append,
    kraus_evalWord_ofFn_pair, Matrix.mul_assoc]

/-- The blocked tensor `M.blockOp L` is a renormalization fixed point if and only if channels
exchange the closures of `L` and of `2L` sites of `M`.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659, and Appendix C.2, lines 1819--1825. -/
theorem isRFPViaTS_blockOp_iff [Fintype α] (M : MPTensor (α × α) (Fin D)) (L : ℕ) :
    IsRFPViaTS (M.blockOp L) ↔
      (∃ S : Matrix (Fin (L + L) → α) (Fin (L + L) → α) ℂ →ₗ[ℂ] Matrix (Fin L → α) (Fin L → α) ℂ,
        IsChannel S ∧ ∀ X, S (physCloseN M (L + L) X) = physCloseN M L X) ∧
      ∃ T : Matrix (Fin L → α) (Fin L → α) ℂ →ₗ[ℂ] Matrix (Fin (L + L) → α) (Fin (L + L) → α) ℂ,
        IsChannel T ∧ ∀ X, T (physCloseN M L X) = physCloseN M (L + L) X := by
  classical
  let e : (Fin L → α) × (Fin L → α) ≃ (Fin (L + L) → α) := Fin.appendEquiv L L
  have h₁ (X) : Matrix.equivReindexMap e.symm (physCloseN M (L + L) X) =
      physClose2 (M.blockOp L) X := physCloseN_add_self_reindex M L X
  have h₂ (X) : Matrix.equivReindexMap e (physClose2 (M.blockOp L) X) =
      physCloseN M (L + L) X := by
    rw [← h₁]
    exact (Matrix.reindexLinearEquiv ℂ ℂ e e).apply_symm_apply _
  simp only [IsRFPViaTS, physClose1_blockOp_eq_physCloseN]
  constructor
  · rintro ⟨S, T, hS, hT, hSM, hTM⟩
    exact ⟨⟨S ∘ₗ Matrix.equivReindexMap e.symm,
        isChannel_comp (Matrix.equivReindexMap_isChannel _) hS, fun X ↦ by
          rw [LinearMap.comp_apply, h₁, hSM]⟩,
      ⟨Matrix.equivReindexMap e ∘ₗ T, isChannel_comp hT (Matrix.equivReindexMap_isChannel _),
        fun X ↦ by rw [LinearMap.comp_apply, hTM, h₂]⟩⟩
  · rintro ⟨⟨S, hS, hSM⟩, T, hT, hTM⟩
    exact ⟨S ∘ₗ Matrix.equivReindexMap e, Matrix.equivReindexMap e.symm ∘ₗ T,
      isChannel_comp (Matrix.equivReindexMap_isChannel _) hS,
      isChannel_comp hT (Matrix.equivReindexMap_isChannel _), fun X ↦ by
        rw [LinearMap.comp_apply, h₂, hSM], fun X ↦ by rw [LinearMap.comp_apply, hTM, h₁]⟩

/-- Trace-preserving completely positive maps exchanging the two-site and four-site physical
closures witness that `M.blockOp 2` is a renormalization fixed point.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659, and Appendix C.2, lines 1819--1825. -/
theorem blockOp_two_isRFPViaTS_of_two_four_maps [Fintype α]
    (M : MPTensor (α × α) (Fin D))
    (S₂₄ : Matrix (α × (α × (α × α))) (α × (α × (α × α))) ℂ →ₗ[ℂ]
      Matrix (α × α) (α × α) ℂ)
    (T₂₄ : Matrix (α × α) (α × α) ℂ →ₗ[ℂ]
      Matrix (α × (α × (α × α))) (α × (α × (α × α))) ℂ)
    (hS : IsChannel S₂₄) (hT : IsChannel T₂₄)
    (hSclose : ∀ X, S₂₄ (physClose4 M X) = physClose2 M X)
    (hTclose : ∀ X, T₂₄ (physClose2 M X) = physClose4 M X) :
    IsRFPViaTS (M.blockOp 2) := by
  classical
  refine ⟨Matrix.equivReindexMap (finTwoArrowEquiv α).symm ∘ₗ S₂₄ ∘ₗ
      Matrix.equivReindexMap (blockOpTwoPairEquiv α),
    Matrix.equivReindexMap (blockOpTwoPairEquiv α).symm ∘ₗ T₂₄ ∘ₗ
      Matrix.equivReindexMap (finTwoArrowEquiv α), ?_, ?_, ?_, ?_⟩
  · exact isChannel_comp
      (isChannel_comp (Matrix.equivReindexMap_isChannel (blockOpTwoPairEquiv α)) hS)
      (Matrix.equivReindexMap_isChannel (finTwoArrowEquiv α).symm)
  · exact isChannel_comp
      (isChannel_comp (Matrix.equivReindexMap_isChannel (finTwoArrowEquiv α)) hT)
      (Matrix.equivReindexMap_isChannel (blockOpTwoPairEquiv α).symm)
  · intro X
    change Matrix.reindex (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm
        (S₂₄ (Matrix.reindex (blockOpTwoPairEquiv α) (blockOpTwoPairEquiv α)
          (physClose2 (M.blockOp 2) X))) =
      physClose1 (M.blockOp 2) X
    rw [physClose2_blockOp_two_reindex M X, hSclose X, ← physClose1_blockOp_two_reindex M X]
    ext σ τ
    simp
  · intro X
    change Matrix.reindex (blockOpTwoPairEquiv α).symm (blockOpTwoPairEquiv α).symm
        (T₂₄ (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
          (physClose1 (M.blockOp 2) X))) =
      physClose2 (M.blockOp 2) X
    rw [physClose1_blockOp_two_reindex M X, hTclose X, ← physClose2_blockOp_two_reindex M X]
    ext σ τ
    simp

/-- Two-site blocking preserves the operational renormalization-fixed-point condition of
arXiv:1606.00608, Definition 4.1, by applying the one-to-two and two-to-one channels twice.

Source: arXiv:1606.00608, Definition 4.1, lines 645--659, and Appendix C.2, lines 1810--1825. -/
theorem IsRFPViaTS.blockOp [Fintype α]
    {M : MPTensor (α × α) (Fin D)} (h : IsRFPViaTS M) :
    IsRFPViaTS (M.blockOp 2) := by
  classical
  obtain ⟨S, T, hS, hT, hSclose, hTclose⟩ := h
  let T₂₃ := Matrix.equivReindexMap (Equiv.prodAssoc α α α) ∘ₗ
    Matrix.tensorMapIdLM (δ := α) T
  let T₃₄ := Matrix.equivReindexMap (Equiv.prodAssoc α α (α × α)) ∘ₗ
    Matrix.tensorMapIdLM (δ := α × α) T
  let S₃₂ := Matrix.tensorMapIdLM (δ := α) S ∘ₗ
    Matrix.equivReindexMap (Equiv.prodAssoc α α α).symm
  let S₄₃ := Matrix.tensorMapIdLM (δ := α × α) S ∘ₗ
    Matrix.equivReindexMap (Equiv.prodAssoc α α (α × α)).symm
  have hT₂₃ : ∀ X, T₂₃ (physClose2 M X) = physClose3 M X := by
    intro X
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    change Matrix.tensorMapId T (physClose2 M X) ((i₁, i₂), i₃) ((j₁, j₂), j₃) = _
    rw [Matrix.tensorMapId_apply]
    have hslice : Matrix.bipartiteSlice (physClose2 M X) i₃ j₃ =
        physClose1 M (M (i₃, j₃) * X) := by
      ext a b
      simp [Matrix.bipartiteSlice, Matrix.mul_assoc]
    rw [hslice, hTclose]
    simp [Matrix.mul_assoc]
  have hT₃₄ : ∀ X, T₃₄ (physClose3 M X) = physClose4 M X := by
    intro X
    ext ⟨i₁, i₂, i₃, i₄⟩ ⟨j₁, j₂, j₃, j₄⟩
    change Matrix.tensorMapId T (physClose3 M X) ((i₁, i₂), (i₃, i₄)) ((j₁, j₂), (j₃, j₄)) = _
    rw [Matrix.tensorMapId_apply]
    have hslice : Matrix.bipartiteSlice (physClose3 M X) (i₃, i₄) (j₃, j₄) =
        physClose1 M (M (i₃, j₃) * M (i₄, j₄) * X) := by
      ext a b
      simp [Matrix.bipartiteSlice, Matrix.mul_assoc]
    rw [hslice, hTclose]
    simp [Matrix.mul_assoc]
  have hS₃₂ : ∀ X, S₃₂ (physClose3 M X) = physClose2 M X := by
    intro X
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change Matrix.tensorMapId S
        (Matrix.equivReindexMap (Equiv.prodAssoc α α α).symm (physClose3 M X))
        (i₁, i₂) (j₁, j₂) = _
    rw [Matrix.tensorMapId_apply]
    have hslice : Matrix.bipartiteSlice
        (Matrix.equivReindexMap (Equiv.prodAssoc α α α).symm (physClose3 M X)) i₂ j₂ =
        physClose2 M (M (i₂, j₂) * X) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp [Matrix.bipartiteSlice, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
        Matrix.mul_assoc]
    rw [hslice, hSclose]
    simp [Matrix.mul_assoc]
  have hS₄₃ : ∀ X, S₄₃ (physClose4 M X) = physClose3 M X := by
    intro X
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    change Matrix.tensorMapId S
        (Matrix.equivReindexMap (Equiv.prodAssoc α α (α × α)).symm (physClose4 M X))
        (i₁, (i₂, i₃)) (j₁, (j₂, j₃)) = _
    rw [Matrix.tensorMapId_apply]
    have hslice : Matrix.bipartiteSlice
        (Matrix.equivReindexMap (Equiv.prodAssoc α α (α × α)).symm (physClose4 M X))
        (i₂, i₃) (j₂, j₃) =
        physClose2 M (M (i₂, j₂) * M (i₃, j₃) * X) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp [Matrix.bipartiteSlice, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
        Matrix.mul_assoc]
    rw [hslice, hSclose]
    simp [Matrix.mul_assoc]
  refine blockOp_two_isRFPViaTS_of_two_four_maps M (S₃₂ ∘ₗ S₄₃) (T₃₄ ∘ₗ T₂₃) ?_ ?_ ?_ ?_
  · exact isChannel_comp
      (isChannel_comp (Matrix.equivReindexMap_isChannel (Equiv.prodAssoc α α (α × α)).symm)
        (Matrix.tensorMapIdLM_isChannel hS))
      (isChannel_comp (Matrix.equivReindexMap_isChannel (Equiv.prodAssoc α α α).symm)
        (Matrix.tensorMapIdLM_isChannel hS))
  · exact isChannel_comp
      (isChannel_comp (Matrix.tensorMapIdLM_isChannel hT)
        (Matrix.equivReindexMap_isChannel (Equiv.prodAssoc α α α)))
      (isChannel_comp (Matrix.tensorMapIdLM_isChannel hT)
        (Matrix.equivReindexMap_isChannel (Equiv.prodAssoc α α (α × α))))
  · intro X
    simp [hS₄₃, hS₃₂]
  · intro X
    simp [hT₂₃, hT₃₄]

end MPOTensor

end OperatorProperties
