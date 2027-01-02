/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.GaugeConversions
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import QICLean.Kraus.IrreducibleAction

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

* `MPSTensor.isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos`,
  `MPSTensor.gaugeEquiv_of_sameMPV_of_isGaugeRelated_toTensorFromBlocks`.
* `MPSTensor.exists_isDiag_and_gauge_of_sameMPV₂Pos_of_isIrreducibleFamily`: arXiv:2011.12127,
  Theorem `thm:fundamental-general`.
* `MPSTensor.dim_eq_and_isGaugeRelated_of_sameMPV₂Pos_of_isNormalTensor`: arXiv:2011.12127,
  Corollary `II_cor2`.
* `MPTensor.CanonicalFormData.gaugeEquiv_of_sameMPV₂Pos`: two canonical forms of the same bond
  dimension.

### References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, Definition (Irreducible form),
  lines 249–262, and `thm:bdequal`, lines 643–656.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:2011.12127, Section IV.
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

/-- **Weighted block sums with the same states are gauge related**, for block sums of any total
bond dimensions: if two direct sums of admissible blocks with nonzero weights have the same states
at every positive length, the weighted blocks are gauge related along a bijection of the block
indices, hence so are the block sums. -/
theorem isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos {r r' : ℕ} {dim : Fin r → ℕ}
    {dim' : Fin r' → ℕ} {blocks : ∀ k, MPTensor α (Fin (dim k))}
    {blocks' : ∀ k, MPTensor α (Fin (dim' k))} {μ : Fin r → ℂ} {μ' : Fin r' → ℂ}
    (hμ : ∀ k, μ k ≠ 0) (hμ' : ∀ k, μ' k ≠ 0) (hadm : ∀ k, IsAdmissible (blocks k))
    (hadm' : ∀ k, IsAdmissible (blocks' k))
    (h : SameMPV₂Pos (toTensorFromBlocks μ blocks) (toTensorFromBlocks μ' blocks')) :
    IsGaugeRelated (toTensorFromBlocks μ blocks) (toTensorFromBlocks μ' blocks') := by
  obtain ⟨τ, hτ⟩ := (forall_sum_pow_mul_mpv_eq_iff_exists_equiv_isGaugeRelated hadm hadm' hμ hμ').1
    fun N hN σ => by
      simpa only [mpv_toTensorFromBlocks_eq_sum, smul_eq_mul] using h N hN σ
  exact isGaugeRelated_toTensorFromBlocks_of_equiv τ hτ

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
  have hsum := isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos hμ hμ' hadm hadm' fun N hN σ =>
    (hX.sameMPV₂Pos N hN σ).trans ((h N σ).trans (hY.sameMPV₂Pos N hN σ).symm)
  exact isGaugeRelated_iff_gaugeEquiv.1 ((hX.symm.trans hsum).trans hY)

open scoped Matrix.Norms.Operator in
/-- An irreducible block whose transfer map has spectral radius one is admissible: if every letter
vanished, the transfer map would be zero. -/
theorem _root_.MPTensor.IsAdmissible.of_isIrreducibleFamily_of_spectralRadius_eq_one [Fintype α]
    {C : MPTensor α (Fin D)} (hirr : Kraus.IsIrreducibleFamily C)
    (hrad : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) (Kraus.mapLM C)) = 1) :
    IsAdmissible C := by
  refine ⟨(Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).2 hirr, ?_⟩
  by_contra h
  push Not at h
  have h0 : Kraus.mapLM C = 0 := by
    ext X : 1
    simp [Kraus.mapLM_apply, h]
  rw [h0, map_zero, spectralRadius_zero] at hrad
  exact zero_ne_one hrad

open scoped Matrix.Norms.Operator in
/-- **Fundamental theorem without blocking** (arXiv:2011.12127, Theorem
`thm:fundamental-general`, lines 1911--1918; the block diagonal form is eq. `eq:II_Aiplusk1`,
lines 1798--1811). Let `A = ⨁_k μ_k A_k` and `B = ⨁_l μ'_l B_l` have positive weights and blocks
whose transfer maps are irreducible with spectral radius one. If `A` and `B` have the same states
at every positive length, there are a diagonal `Z` and an invertible `Y` with `[Z, A^i] = 0`,
`Z A^i = Y B^i Y⁻¹`, and `A` and `Z A` have the same states.

The proof gives `Z = 1`: the root of unity by which a periodic block may be multiplied is absorbed
by a gauge of that block. -/
theorem exists_isDiag_and_gauge_of_sameMPV₂Pos_of_isIrreducibleFamily [Fintype α] {r r' : ℕ}
    {dim : Fin r → ℕ} {dim' : Fin r' → ℕ} {blocks : ∀ k, MPTensor α (Fin (dim k))}
    {blocks' : ∀ k, MPTensor α (Fin (dim' k))} {μ : Fin r → ℝ} {μ' : Fin r' → ℝ}
    (hμ : ∀ k, 0 < μ k) (hμ' : ∀ k, 0 < μ' k)
    (hirr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hirr' : ∀ k, Kraus.IsIrreducibleFamily (blocks' k))
    (hrad : ∀ k, spectralRadius ℂ ((Module.End.toContinuousLinearMap
      (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) (Kraus.mapLM (blocks k))) = 1)
    (hrad' : ∀ k, spectralRadius ℂ ((Module.End.toContinuousLinearMap
      (Matrix (Fin (dim' k)) (Fin (dim' k)) ℂ)) (Kraus.mapLM (blocks' k))) = 1)
    {A : MPTensor α (Fin (∑ k, dim k))} {B : MPTensor α (Fin (∑ k, dim' k))}
    (hA : A = toTensorFromBlocks (fun k => (μ k : ℂ)) blocks)
    (hB : B = toTensorFromBlocks (fun k => (μ' k : ℂ)) blocks') (h : SameMPV₂Pos A B) :
    ∃ (Z : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ)
      (Y : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim' k)) ℂ)
      (Y' : Matrix (Fin (∑ k, dim' k)) (Fin (∑ k, dim k)) ℂ),
      Z.IsDiag ∧ Y * Y' = 1 ∧ Y' * Y = 1 ∧ (∀ i, Z * A i = A i * Z) ∧
        (∀ i, Z * A i = Y * B i * Y') ∧ SameMPV₂Pos A fun i => Z * A i := by
  subst hA hB
  obtain ⟨Y, Y', hYY', hY'Y, hY⟩ := isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos
    (fun k => Complex.ofReal_ne_zero.2 (hμ k).ne') (fun k => Complex.ofReal_ne_zero.2 (hμ' k).ne')
    (fun k => .of_isIrreducibleFamily_of_spectralRadius_eq_one (hirr k) (hrad k))
    (fun k => .of_isIrreducibleFamily_of_spectralRadius_eq_one (hirr' k) (hrad' k)) h
  refine ⟨1, Y, Y', Matrix.isDiag_one, hYY', hY'Y, fun i => by simp, fun i => ?_, ?_⟩
  · rw [← hY, Matrix.mul_assoc, hYY', Matrix.one_mul, Matrix.mul_one]
  · simp only [Matrix.one_mul]
    exact fun N _ σ => rfl

/-- **Fundamental theorem for equal matrix product vectors** (arXiv:2011.12127, Corollary
`II_cor2`, lines 1896--1900; the canonical form is eq. `eq:II_CF1`, lines 1827--1838). If
`A = ⨁_k μ_k A_k` and `B = ⨁_l μ'_l B_l`, with positive weights and normal blocks, have the same
states at every positive length, then their bond dimensions coincide and `A^i = X B^i X⁻¹` for an
invertible matrix `X`. -/
theorem dim_eq_and_isGaugeRelated_of_sameMPV₂Pos_of_isNormalTensor [Fintype α] {r r' : ℕ}
    {dim : Fin r → ℕ} {dim' : Fin r' → ℕ} {blocks : ∀ k, MPTensor α (Fin (dim k))}
    {blocks' : ∀ k, MPTensor α (Fin (dim' k))} {μ : Fin r → ℝ} {μ' : Fin r' → ℝ}
    (hμ : ∀ k, 0 < μ k) (hμ' : ∀ k, 0 < μ' k) (hnormal : ∀ k, IsNormalTensor (blocks k))
    (hnormal' : ∀ k, IsNormalTensor (blocks' k))
    (h : SameMPV₂Pos (toTensorFromBlocks (fun k => (μ k : ℂ)) blocks)
      (toTensorFromBlocks (fun k => (μ' k : ℂ)) blocks')) :
    ∑ k, dim k = ∑ k, dim' k ∧ IsGaugeRelated (toTensorFromBlocks (fun k => (μ k : ℂ)) blocks)
      (toTensorFromBlocks (fun k => (μ' k : ℂ)) blocks') := by
  have hrel := isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos
    (fun k => Complex.ofReal_ne_zero.2 (hμ k).ne') (fun k => Complex.ofReal_ne_zero.2 (hμ' k).ne')
    (fun k => .of_isIrreducibleFamily_of_spectralRadius_eq_one (hnormal k).no_invariant_proj
      (hnormal k).spectral_radius_one)
    (fun k => .of_isIrreducibleFamily_of_spectralRadius_eq_one (hnormal' k).no_invariant_proj
      (hnormal' k).spectral_radius_one) h
  exact ⟨hrel.dim_eq, hrel⟩

open scoped Matrix in
/-- **Equal case for canonical forms of the same bond dimension.** Two tensors in canonical form
with the same bond dimension `D` and the same states at every positive length are gauge
equivalent. The canonical forms may have different numbers of coordinates on which all letters
vanish; the unused coordinates are matched by completing the coisometric inclusions of the two
direct sums to a unitary matrix.

The cited corollary compares the direct sums of the normal blocks; for different bond dimensions
the tensors themselves are not similar. See `docs/paper-gaps/tnlean_bnt_ft_theorem_surface.tex`.

Source: arXiv:1606.00608, Corollary 2.11, lines 354--361; arXiv:2011.12127, lines 1891--1900. -/
theorem _root_.MPTensor.CanonicalFormData.gaugeEquiv_of_sameMPV₂Pos [Fintype α]
    {A B : MPTensor α (Fin D)} (dataA : CanonicalFormData A) (dataB : CanonicalFormData B)
    (h : SameMPV₂Pos A B) : GaugeEquiv A B := by
  have hadm {A : MPTensor α (Fin D)} (data : CanonicalFormData A) (k) :
      IsAdmissible (data.blocks k) :=
    .of_isIrreducibleFamily_of_spectralRadius_eq_one (data.blocks_normal k).no_invariant_proj
      (data.blocks_normal k).spectral_radius_one
  have hrel := isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos dataA.weights_ne_zero
    dataB.weights_ne_zero (hadm dataA) (hadm dataB)
    (dataA.sameMPV₂Pos_toTensorFromBlocks.symm.trans
      (h.trans dataB.sameMPV₂Pos_toTensorFromBlocks))
  obtain ⟨n, S, U, hS, hU, hA⟩ : ∃ (n : ℕ) (S : MPTensor α (Fin n)) (U : Matrix (Fin n) (Fin D) ℂ),
      IsGaugeRelated S (toTensorFromBlocks dataB.weights dataB.blocks) ∧ U * Uᴴ = 1 ∧
      ∀ i, A i = Uᴴ * S i * U :=
    ⟨_, _, dataA.ambient_coisometry, hrel, dataA.coisometric, dataA.reconstruct⟩
  obtain rfl := hS.dim_eq
  exact .of_coisometry_reconstruction U dataB.ambient_coisometry hU dataB.coisometric hA
    dataB.reconstruct (isGaugeRelated_iff_gaugeEquiv.1 hS)

end MPSTensor

end
