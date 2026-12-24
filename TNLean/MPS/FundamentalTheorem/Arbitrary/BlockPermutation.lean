/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.GaugeConversions
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule

/-!
# Block permutations of weighted direct sums, and their complete reducibility

Two weighted direct sums `toTensorFromBlocks μ A` and `toTensorFromBlocks ν B` whose weighted
blocks are gauge related in pairs along a bijection of the block indices are gauge related: the
gauge is a block permutation times the block gauges. The word module of a weighted direct sum of
irreducible blocks is semisimple.

## Main results

* `MPSTensor.IsGaugeRelated.smul`,
  `MPSTensor.forall_sum_pow_mul_mpv_eq_iff_exists_equiv_isGaugeRelated`: weighted sums of
  admissible blocks.
* `MPSTensor.isGaugeRelated_toTensorFromBlocks_of_equiv`: block permutation and block gauges.
* `MPSTensor.isSemisimpleModule_wordModule_toTensorFromBlocks`: semisimplicity of the word module.

## Block sums with the same states are gauge equivalent

Let `X` and `Y` be tensors of bond dimension `D`, each gauge related to a block sum
`⨁_k μ_k C_k` with nonzero complex weights and irreducible blocks that have a nonzero letter. If
`X` and `Y` have the same states, they are gauge equivalent.

This contains the case of the irreducible form of arXiv:1708.00029 (Section 2.1, equation
`eq:irreducible-form`, lines 249–253, and the definition at lines 260–262), where the tensor is
such a block sum, the weights are positive and the transfer maps have spectral radius one; the
equality of the bond dimensions is part of the statement here. The relation
`Z A^i = Y B^i Y⁻¹`, `[A^i, Z] = 0` of `thm:bdequal` (lines 643–656) then holds with `Z = 1`; the
blockwise structure of `Z` in that theorem is not stated here.

### Main results

* `MPSTensor.gaugeEquiv_of_sameMPV_of_isGaugeRelated_toTensorFromBlocks`.

### References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, Definition (Irreducible form),
  lines 249–262, and `thm:bdequal`, lines 643–656.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*}

/-- Rescaling both tensors preserves a gauge relation, with the same intertwiner. -/
theorem IsGaugeRelated.smul {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (h : IsGaugeRelated A B) (c : ℂ) : IsGaugeRelated (c • A) (c • B) := by
  obtain ⟨X, Y, hXY, hYX, hint⟩ := h
  refine ⟨X, Y, hXY, hYX, fun i => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, hint]

/-- The word trace of a weighted direct sum is the weighted sum of the block word traces. -/
private theorem trace_evalWord_toTensorFromBlocks_eq_sum {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : ∀ k, MPTensor α (Fin (dim k))) (w : List α) :
    Matrix.trace (Kraus.evalWord (toTensorFromBlocks μ A) w) =
      ∑ k, μ k ^ w.length * Matrix.trace (Kraus.evalWord (A k) w) := by
  have h := mpv_toTensorFromBlocks_eq_sum μ A w.get
  simpa [List.ofFn_get] using h

/-- **Weighted sums of admissible blocks.** Two weighted sums of states of admissible blocks, with
nonzero weights, agree at every positive length exactly when the weighted blocks are gauge related
in pairs along a bijection of the index types. -/
theorem forall_sum_pow_mul_mpv_eq_iff_exists_equiv_isGaugeRelated {ι κ : Type*} [Fintype ι]
    [Fintype κ] {D : ι → ℕ} {D' : κ → ℕ} {C : ∀ s, MPTensor α (Fin (D s))}
    {C' : ∀ t, MPTensor α (Fin (D' t))} {μ : ι → ℂ} {ν : κ → ℂ}
    (hadm : ∀ s, IsAdmissible (C s))
    (hadm' : ∀ t, IsAdmissible (C' t))
    (hμ : ∀ s, μ s ≠ 0) (hν : ∀ t, ν t ≠ 0) :
    (∀ N, 0 < N → ∀ σ : Fin N → α,
        ∑ s, μ s ^ N * mpv (C s) σ = ∑ t, ν t ^ N * mpv (C' t) σ) ↔
      ∃ τ : ι ≃ κ, ∀ s, IsGaugeRelated (μ s • C s) (ν (τ s) • C' (τ s)) := by
  classical
  constructor
  · intro h
    refine exists_equiv_isGaugeRelated_of_sum_trace_eq (fun s => (hadm s).smul (hμ s))
      (fun t => (hadm' t).smul (hν t)) fun w hw => ?_
    simp only [trace_evalWord_smul]
    simpa [List.ofFn_get] using h w.length (List.length_pos_of_ne_nil hw) w.get
  · rintro ⟨τ, hτ⟩ N hN σ
    have h1 : ∀ s, μ s ^ N * mpv (C s) σ = ν (τ s) ^ N * mpv (C' (τ s)) σ := fun s => by
      have h := (hτ s).trace_evalWord_eq (List.ofFn σ)
      rw [trace_evalWord_smul, trace_evalWord_smul, List.length_ofFn] at h
      simpa using h
    rw [Finset.sum_congr rfl fun s _ => h1 s]
    exact Equiv.sum_comp τ (fun t => ν t ^ N * mpv (C' t) σ)

/-- **Block permutation.** If the weighted blocks of two direct sums are gauge related in pairs
along a bijection `e` of the block indices, the two direct sums are gauge related. -/
theorem isGaugeRelated_toTensorFromBlocks_of_equiv {r r' : ℕ} {dim : Fin r → ℕ}
    {dim' : Fin r' → ℕ} {μ : Fin r → ℂ} {ν : Fin r' → ℂ} {A : ∀ k, MPTensor α (Fin (dim k))}
    {B : ∀ k, MPTensor α (Fin (dim' k))} (e : Fin r ≃ Fin r')
    (h : ∀ k, IsGaugeRelated (μ k • A k) (ν (e k) • B (e k))) :
    IsGaugeRelated (toTensorFromBlocks μ A) (toTensorFromBlocks ν B) := by
  classical
  choose X Y hXY hYX hint using h
  have hint' : ∀ k i, (μ k • A k i) * X k = X k * (ν (e k) • B (e k) i) := hint
  refine ⟨∑ k, blockInclusion dim k * X k * (blockInclusion dim' (e k))ᴴ,
    ∑ k, blockInclusion dim' (e k) * Y k * (blockInclusion dim k)ᴴ, ?_, ?_, fun i => ?_⟩
  · simp only [Matrix.sum_mul, Matrix.mul_sum]
    rw [← sum_blockInclusion_mul_conjTranspose dim]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single_of_mem (f := fun l => blockInclusion dim l * X l *
      (blockInclusion dim' (e l))ᴴ * (blockInclusion dim' (e k) * Y k * (blockInclusion dim k)ᴴ))
      k (Finset.mem_univ k)]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (blockInclusion dim' (e k))ᴴ, blockInclusion_conjTranspose_mul_self,
        Matrix.one_mul, ← Matrix.mul_assoc (X k), hXY, Matrix.one_mul]
    · intro l _ hlk
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (blockInclusion dim' (e l))ᴴ,
        blockInclusion_conjTranspose_mul_eq_zero dim' (e.injective.ne hlk),
        Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  · simp only [Matrix.sum_mul, Matrix.mul_sum]
    rw [← sum_blockInclusion_mul_conjTranspose dim',
      ← Equiv.sum_comp e (fun l => blockInclusion dim' l * (blockInclusion dim' l)ᴴ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single_of_mem (f := fun l => blockInclusion dim' (e l) * Y l *
      (blockInclusion dim l)ᴴ * (blockInclusion dim k * X k * (blockInclusion dim' (e k))ᴴ))
      k (Finset.mem_univ k)]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (blockInclusion dim k)ᴴ, blockInclusion_conjTranspose_mul_self,
        Matrix.one_mul, ← Matrix.mul_assoc (Y k), hYX, Matrix.one_mul]
    · intro l _ hlk
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (blockInclusion dim l)ᴴ,
        blockInclusion_conjTranspose_mul_eq_zero dim hlk,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Matrix.mul_assoc]
    rw [toTensorFromBlocks_mul_blockInclusion, Matrix.mul_assoc (blockInclusion dim k), hint' k i,
      ← Matrix.mul_assoc, Matrix.mul_assoc (blockInclusion dim k * X k),
      ← blockInclusion_conjTranspose_mul_toTensorFromBlocks, ← Matrix.mul_assoc]

/-- **Semisimplicity.** The word module of a weighted direct sum of irreducible blocks is
semisimple. No nonzero letter and no nonzero weight is needed: a block with zero weight acts as
zero, and its word module is a sum of lines. -/
theorem isSemisimpleModule_wordModule_toTensorFromBlocks {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) {A : ∀ k, MPTensor α (Fin (dim k))}
    (hirr : ∀ k, Matrix.IsIrreducibleAction (A k)) :
    IsSemisimpleModule (WordAlgebra α) (WordModule (toTensorFromBlocks μ A)) := by
  classical
  set T : MPTensor α (Fin (∑ k, dim k)) := toTensorFromBlocks μ A with hT
  -- the inclusion of the word module of the weighted block `k`
  let f : ∀ k, (μ k • A k).WordModule →ₗ[WordAlgebra α] T.WordModule := fun k =>
    WordAlgebra.linearMapOfLetter
      (((WordModule.toVec T).symm.toLinearMap.comp (Matrix.mulVecLin (blockInclusion dim k))).comp
        (WordModule.toVec (μ k • A k)).toLinearMap) fun i x => by
      apply (WordModule.toVec T).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply]
      rw [asModuleEquiv_letter_smul, asModuleEquiv_letter_smul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT,
        toTensorFromBlocks_mul_blockInclusion]
      rfl
  have hf : ∀ k y, WordModule.toVec T (f k y) =
      blockInclusion dim k *ᵥ WordModule.toVec (μ k • A k) y := fun k y => by
    simp [f]
  -- each weighted block has a semisimple word module
  have hk : ∀ k, IsSemisimpleModule (WordAlgebra α) (μ k • A k).WordModule := by
    intro k
    by_cases hμk : μ k = 0
    · refine isSemisimpleModule_wordModule_of_conjTranspose_mem_adjoin _ fun i => ?_
      simp only [Pi.smul_apply, hμk, zero_smul, Matrix.conjTranspose_zero]
      exact zero_mem _
    · rcases Nat.eq_zero_or_pos (dim k) with h0 | hpos
      · refine isSemisimpleModule_wordModule_of_conjTranspose_mem_adjoin _ fun i => ?_
        have hsub : ((μ k • A k) i)ᴴ = (μ k • A k) i := by
          ext a
          exact absurd a.isLt (by omega)
        rw [hsub]
        exact Algebra.subset_adjoin ⟨i, rfl⟩
      · have := (isIrreducibleAction_and_pos_iff_isSimpleModule (μ k • A k)).1
          ⟨isIrreducibleAction_smul (hirr k) hμk, hpos⟩
        infer_instance
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun k => LinearMap.range (f k)) (fun k => ?_) ?_
  · have := hk k
    exact IsSemisimpleModule.range (f k)
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : x = ∑ k, f k ((WordModule.toVec (μ k • A k)).symm
        ((blockInclusion dim k)ᴴ *ᵥ WordModule.toVec T x)) := by
      apply (WordModule.toVec T).injective
      rw [map_sum]
      simp only [hf, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]
      rw [← Matrix.sum_mulVec, sum_blockInclusion_mul_conjTranspose, Matrix.one_mulVec]
    rw [hx]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.mem_iSup_of_mem k (LinearMap.mem_range_self _ _)

end MPSTensor

end

section

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Block sums with the same states are gauge equivalent.** Let `X` be gauge related to
`⨁_k μ_k C_k` and `Y` to `⨁_l μ'_l C'_l`, with nonzero weights and irreducible blocks that have a
nonzero letter. If `X` and `Y` have the same states, they are gauge equivalent: the weighted
blocks are gauge related along a bijection of the block indices, hence so are the block sums. -/
theorem gaugeEquiv_of_sameMPV_of_isGaugeRelated_toTensorFromBlocks {r r' : ℕ} {dim : Fin r → ℕ}
    {dim' : Fin r' → ℕ} {blocks : ∀ k, MPTensor α (Fin (dim k))}
    {blocks' : ∀ k, MPTensor α (Fin (dim' k))}
    {μ : Fin r → ℂ} {μ' : Fin r' → ℂ} {X Y : MPTensor α (Fin D)}
    (hμ : ∀ k, μ k ≠ 0) (hμ' : ∀ k, μ' k ≠ 0)
    (hadm : ∀ k, IsAdmissible (blocks k))
    (hadm' : ∀ k, IsAdmissible (blocks' k))
    (hX : IsGaugeRelated (toTensorFromBlocks μ blocks) X)
    (hY : IsGaugeRelated (toTensorFromBlocks μ' blocks') Y) (h : SameMPV X Y) :
    GaugeEquiv X Y := by
  have hsum : ∀ N, 0 < N → ∀ σ : Fin N → α,
      ∑ k, μ k ^ N * mpv (blocks k) σ = ∑ k, μ' k ^ N * mpv (blocks' k) σ := by
    intro N hN σ
    have e1 := hX.sameMPV₂Pos N hN σ
    have e2 := hY.sameMPV₂Pos N hN σ
    rw [mpv_toTensorFromBlocks_eq_sum] at e1 e2
    simp only [smul_eq_mul] at e1 e2
    rw [e1, e2]
    exact h N σ
  obtain ⟨τ, hτ⟩ := (forall_sum_pow_mul_mpv_eq_iff_exists_equiv_isGaugeRelated hadm hadm' hμ hμ').1
    hsum
  exact isGaugeRelated_iff_gaugeEquiv.1
    ((hX.symm.trans (isGaugeRelated_toTensorFromBlocks_of_equiv τ hτ)).trans hY)

end MPSTensor

end
