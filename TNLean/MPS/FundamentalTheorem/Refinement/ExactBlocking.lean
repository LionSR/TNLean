/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.BlockingSemisimple
public import TNLean.MPS.Tensor.Defs
import TNLean.MPS.FundamentalTheorem.Arbitrary.CompletelyReducible
import TNLean.MPS.FundamentalTheorem.Arbitrary.BlockPermutation
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import TNLean.MPS.CanonicalForm.NormalBlocks.IrreducibleDecomposition
import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import QICLean.Kraus.IrreducibleAction

/-!
# Exact blocking on the target bond, preserving the entire fine family

Replace an arbitrary fine tensor by its irreducible summands with nonzero
letters. These summands reproduce the traces of all nonempty words.
Complete reducibility survives blocking, so the equal-state fundamental
theorem gives a single change of basis to the prescribed blocked tensor.
Use it directly on the fine letters.

This reasoning allows unnormalized tensors. It needs neither the period of
a block nor a correction of the phases of individual sectors.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open MPTensor Matrix

namespace MPSTensor

open WordAlgebra

variable {α : Type*} {D D' p : ℕ}

private theorem hasNonzeroLetter_of_common_kernel {A : MPTensor α (Fin D)}
    (hK : ∀ x, (∀ i, A i *ᵥ x = 0) → x = 0)
    (N : Submodule (WordAlgebra α) A.WordModule) (hN : IsSimpleModule (WordAlgebra α) N) :
    HasNonzeroLetter α N := by
  obtain ⟨v, hv, hn⟩ := N.ne_bot_iff.mp (isSimpleModule_iff_isAtom.mp hN).ne_bot
  by_contra! h
  apply hn
  apply (WordModule.toVec A).map_eq_zero_iff.mp
  apply hK
  intro i
  rw [← asModuleEquiv_letter_smul]
  have hz : (ofWord [i] : WordAlgebra α) • v = 0 :=
    congrArg Subtype.val (h i (⟨v, hv⟩ : N))
  rw [hz, map_zero]

private theorem gauge_of_reduced {A : MPTensor α (Fin D)} {B : MPTensor α (Fin D')}
    (hA : IsSemisimpleModule (WordAlgebra α) A.WordModule)
    (hB : IsSemisimpleModule (WordAlgebra α) B.WordModule)
    (hKA : ∀ x, (∀ i, A i *ᵥ x = 0) → x = 0)
    (hKB : ∀ x, (∀ i, B i *ᵥ x = 0) → x = 0) (he : SameMPV₂Pos A B) :
    IsGaugeRelated A B := by
  obtain ⟨S, hi, ht, hs⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (WordAlgebra α) A.WordModule
  obtain ⟨T, hi', ht', hs'⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (WordAlgebra α) B.WordModule
  exact (sameMPV₂Pos_iff_isGaugeRelated_of_forall_exists_smul_ne_zero
    (fun i : S ↦ i.val) (fun i : T ↦ i.val)
    (sSupIndep_iff S |>.mp hi) (by rwa [← sSup_eq_iSup']) (fun i ↦ hs i.val i.property)
    (sSupIndep_iff T |>.mp hi') (by rwa [← sSup_eq_iSup']) (fun i ↦ hs' i.val i.property)
    (fun i ↦ hasNonzeroLetter_of_common_kernel hKA _ (hs i.val i.property))
    (fun i ↦ hasNonzeroLetter_of_common_kernel hKB _ (hs' i.val i.property))).mp he

private theorem common_kernel_block {A : MPTensor α (Fin D)}
    (hK : ∀ x, (∀ i, A i *ᵥ x = 0) → x = 0) (n : ℕ) (x : Fin D → ℂ)
    (hx : ∀ i, Kraus.block A n i *ᵥ x = 0) : x = 0 := by
  induction n with
  | zero => simpa using hx Fin.elim0
  | succ n ih =>
    refine ih fun w ↦ hK _ fun i ↦ ?_
    simpa [List.ofFn_succ, mulVec_mulVec] using hx (Fin.cons i w)

private theorem common_kernel_sum {r : ℕ} {dim : Fin r → ℕ}
    (C : (k : Fin r) → MPTensor α (Fin (dim k))) (hC : ∀ k, IsAdmissible (C k))
    (x : Fin (∑ k, dim k) → ℂ)
    (hx : ∀ i, toTensorFromBlocks (fun _ ↦ 1) C i *ᵥ x = 0) : x = 0 := by
  have h (k : Fin r) : (blockInclusion dim k)ᴴ *ᵥ x = 0 := by
    let y := (blockInclusion dim k)ᴴ *ᵥ x
    have hy (i : α) : C k i *ᵥ y = 0 := by
      have hi := congrArg ((blockInclusion dim k)ᴴ *ᵥ ·) (hx i)
      rwa [mulVec_mulVec, blockInclusion_conjTranspose_mul_toTensorFromBlocks, one_smul,
        ← mulVec_mulVec, mulVec_zero] at hi
    have hz : (Matrix.of fun j (_ : Fin 1) ↦ y j) = 0 := by
      apply eq_zero_of_forall_apply_mul_eq_zero (hC k)
      intro i
      ext a b
      exact congrFun (hy i) a
    exact funext fun j ↦ congrArg (fun M ↦ M j 0) hz
  have hi := congrArg (· *ᵥ x) (sum_blockInclusion_mul_conjTranspose dim)
  simpa [Matrix.sum_mulVec, ← mulVec_mulVec, h] using hi.symm

/-- **An exact root on the prescribed bond.** Assume the target is completely
reducible and has no nonzero common kernel vector. Any tensor whose blocking
matches the target at all positive lengths can be replaced by one on the target
bond with exactly the given blocked letters. This preserves all positive-length
fine vectors, even at lengths not divisible by \(p\). -/
theorem exists_sameMPV₂Pos_block_eq [Finite α] (A : MPTensor α (Fin D')) (hp : 0 < p)
    {B : MPTensor (Fin p → α) (Fin D)}
    (hB : IsSemisimpleModule (WordAlgebra (Fin p → α)) B.WordModule)
    (hK : ∀ x, (∀ i, B i *ᵥ x = 0) → x = 0)
    (hSame : SameMPV₂Pos (Kraus.block A p) B) :
    D ≤ D' ∧ ∃ R : MPTensor α (Fin D), SameMPV₂Pos A R ∧ Kraus.block R p = B := by
  obtain ⟨r, dim, C, hirr, hne, _, hA, hdim⟩ := exists_irreducible_blockDecomp_nonzeroBlocks A
  let T := toTensorFromBlocks (fun _ ↦ 1) C
  have hadm : ∀ k, IsAdmissible (C k) :=
    fun k ↦ ⟨Kraus.isIrreducibleAction_of_isIrreducibleFamily _ (hirr k), hne k⟩
  have hT := isSemisimpleModule_wordModule_toTensorFromBlocks (fun _ ↦ 1)
    (fun k ↦ (hadm k).1)
  have h : IsGaugeRelated (Kraus.block T p) B :=
    gauge_of_reduced (isSemisimpleModule_block T hT (common_kernel_sum C hadm) hp)
      hB (common_kernel_block (common_kernel_sum C hadm) p) hK
      ((sameMPV₂Pos_block A T hA p hp).symm.trans hSame)
  refine ⟨h.dim_eq ▸ hdim, ?_⟩
  obtain ⟨X, Y, hX, hY, hB⟩ := h
  let R := fun i ↦ Y * T i * X
  have hR (i) : T i * X = X * R i := by
    rw [show R i = _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  have hTR : IsGaugeRelated T R := ⟨X, Y, hX, hY, hR⟩
  refine ⟨R, hA.trans hTR.sameMPV₂Pos, funext fun w ↦ ?_⟩
  have hw : X * Kraus.block R p w = X * B w :=
    (Kraus.evalWord_intertwine T R X hR (List.ofFn w)).symm.trans (hB w)
  simpa only [← Matrix.mul_assoc, hY, Matrix.one_mul] using congrArg (Y * ·) hw

end MPSTensor
