/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.MultiBlock.SharpnessOneBlockGeneral
public import TNLean.MPS.Examples.MultiBlock.FlagVectors
public import TNLean.MPS.Examples.MultiBlock.Periodic
import TNLean.MPS.FundamentalTheorem.Compression.UniquenessAllReductions
import QICLean.Algebra.Matrix.MatrixSingleSpan
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Two flags with one block

The tensor `B = [[1, 1], [0, 0]]` with one letter and the block `C = (1)` (*The asymmetric
fundamental theorem of matrix product states*, Example 6.15) has the two invariant lines `ℂ e₁` (on
which `B` acts by `1`) and `ℂ (e₁ - e₂)` (on which `B` acts by `0`). The reduction `g = 1` puts the
block first, with the flag `0 ⊂ ℂ e₁ ⊂ ℂ²`; the reduction `g_tilde = [[0, -1], [1, 1]]` puts the
zero block first, with the flag `0 ⊂ ℂ (e₁ - e₂) ⊂ ℂ²` and `g_tilde B g_tilde⁻¹ = diag(0, 1)`. The
two reductions are the objects `MultiBlockExamples.SharpnessOneBlock.firstCompressionGen`,
`MultiBlockExamples.SharpnessOneBlock.lastCompressionGen` of the case `z = 1` of the sharpness
example.
The matching sends the block at position `1` to position `2`, `U = ℂ e₁`, `N = ℂ (e₁ - e₂)`; the
reading maps agree on `U` and after one letter, but not on `e₂`; the second reduction is split and
the first is not.

## Main results

* `MultiBlockExamples.OneBlock.isInvariantSubmodule_span_tensorB_iff`, `z_eq_one_and_gInt_conj`,
  `flagVec_one_firstCompression_and_lastCompression`,
  `eq_toFlagData_firstCompression_or_lastCompression`: the invariant lines, the two reductions and
  their flags.
* `MultiBlockExamples.OneBlock.left_right_matching_firstCompression_lastCompression`,
  `left_mulVec_e_one_and_left_mul_tensorB`,
  `remainder_lastCompression_eq_zero_and_firstCompression_ne_zero`: the matching, the reading maps
  and splitness.

## References

*The asymmetric fundamental theorem of matrix product states*, Example 6.15.
-/

@[expose] public section

open scoped Matrix

namespace MultiBlockExamples

namespace OneBlock

open MPSTensor MultiBlockExamples.SharpnessOneBlock

/-- The block `C = (1)` is normal (*The asymmetric fundamental theorem of matrix product states*,
Example 6.15): its letter spans `M₁(ℂ)`. -/
theorem isNormal_blockC : ∀ s ∈ oneSlot, Kraus.IsNormal (blockC s) := by
  intro s _
  refine Kraus.IsInjective.isNormal (Submodule.eq_top_of_forall_single_mem _ fun x y => ?_)
  obtain rfl : x = 0 := Subsingleton.elim x 0
  obtain rfl : y = 0 := Subsingleton.elim y 0
  have h1 : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ) = blockC s 0 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [blockC]
  rw [h1]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem blockC_pos : ∀ s ∈ oneSlot, 0 < (fun _ : Unit => 1) s := fun _ _ => Nat.one_pos

theorem tensorB_apply (i : Fin 1) : tensorBGen 1 i = !![1, 1; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tensorBGen]

private theorem gGen_one : gGen (z := 1) = !![0, -1; 1, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gGen]

private theorem rowE0_one : rowE0 1 = !![1, 0] := by
  ext a b
  fin_cases a; fin_cases b <;> simp [rowE0]

private theorem rowOnes_one : rowOnes 1 = !![1, 1] := by
  ext a b
  fin_cases a; fin_cases b <;> simp [rowOnes]

private theorem colE0_one : colE0 1 = !![1; 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [colE0]

/-- **The invariant lines** (*The asymmetric fundamental theorem of matrix product states*, Example
6.15): the lines invariant under `B = [[1, 1], [0, 0]]` are `ℂ e₁` and `ℂ (e₁ - e₂)`. -/
theorem isInvariantSubmodule_span_tensorB_iff (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Matrix.IsInvariantSubmodule (tensorBGen 1) (Submodule.span ℂ {v}) ↔
      Submodule.span ℂ {v} = Submodule.span ℂ {e 0} ∨
        Submodule.span ℂ {v} = Submodule.span ℂ {e 0 - e 1} := by
  rw [isInvariantSubmodule_span_singleton_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h 0
    have a0 : v 0 + v 1 = c * v 0 := by
      simpa [tensorB_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have a1 : 0 = c * v 1 := by
      simpa [tensorB_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> simp [h0, hv1])
      refine Or.inl (span_singleton_eq_of_eq_smul hv0 ?_)
      ext i; fin_cases i <;> simp [hv1]
    · have hc : c = 0 := (mul_eq_zero.mp a1.symm).resolve_right hv1
      rw [hc, zero_mul] at a0
      have hv0 : v 0 ≠ 0 := fun h0 => hv1 (by rw [h0, zero_add] at a0; exact a0)
      refine Or.inr (span_singleton_eq_of_eq_smul hv0 ?_)
      ext i; fin_cases i <;> simp
      linear_combination a0
  · rintro (h | h) i
    · obtain ⟨c, hc⟩ := exists_eq_smul_of_span_singleton_eq h
      have hv1 : v 1 = 0 := by simpa using congrFun hc 1
      refine ⟨1, ?_⟩
      ext j; fin_cases j <;> simp [tensorB_apply, Matrix.mulVec, dotProduct, hv1]
    · obtain ⟨c, hc⟩ := exists_eq_smul_of_span_singleton_eq h
      have hv0 : v 0 = c := by simpa using congrFun hc 0
      have hv1 : v 1 = -c := by simpa using congrFun hc 1
      refine ⟨0, ?_⟩
      ext j; fin_cases j <;> simp [tensorB_apply, Matrix.mulVec, dotProduct, hv0, hv1]

/-- **The two reductions** (*The asymmetric fundamental theorem of matrix product states*, Example
6.15): both reductions have `z = 1`, and `g_tilde B g_tilde⁻¹ = diag(0, 1)`. -/
theorem z_eq_one_and_gInt_conj :
    (firstCompressionGen (z := 1)).z = 1 ∧ (lastCompressionGen (z := 1)).z = 1 ∧
    gGen (z := 1) * tensorBGen 1 0 * gInvGen (z := 1) = !![0, 0; 0, 1] := by
  refine ⟨rfl, rfl, ?_⟩
  rw [gGen_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kGen]

theorem mem_flagVec_first_one (k : Fin (oneSlot.card + (firstCompressionGen (z := 1)).z + 1))
    (hk : k.val = 1) (v : Fin 2 → ℂ) : v ∈ flagVec (firstCompressionGen (z := 1)) k ↔ v 1 = 0 := by
  rw [mem_flagVec_gaugeOfMatrix (firstCompressionGen (z := 1)) gauge_firstCompressionGen]
  constructor
  · intro h
    have h1 := h ((coordOfOrd (firstOrdGen (z := 1))).symm 1) (by
      rw [Fin.le_def, hk]
      change 1 ≤ (firstOrdGen (z := 1) ((firstOrdGen (z := 1)).symm 1)).val
      rw [Equiv.apply_symm_apply]; rfl)
    erw [Equiv.apply_symm_apply] at h1
    simpa using h1
  · intro h y hy
    obtain ⟨n, rfl⟩ := (coordOfOrd (firstOrdGen (z := 1))).symm.surjective y
    fin_cases n
    · rw [Fin.le_def, hk] at hy
      change 1 ≤ (firstOrdGen (z := 1) ((firstOrdGen (z := 1)).symm 0)).val at hy
      rw [Equiv.apply_symm_apply] at hy
      exact absurd hy (by decide)
    · erw [Equiv.apply_symm_apply]
      simpa using h

theorem mem_flagVec_last_one (k : Fin (oneSlot.card + (lastCompressionGen (z := 1)).z + 1))
    (hk : k.val = 1) (v : Fin 2 → ℂ) :
    v ∈ flagVec (lastCompressionGen (z := 1)) k ↔ v 0 + v 1 = 0 := by
  rw [mem_flagVec_gaugeOfMatrix (lastCompressionGen (z := 1)) gauge_lastCompressionGen]
  constructor
  · intro h
    have h1 := h ((coordOfOrd (lastOrdGen (z := 1))).symm 1) (by
      rw [Fin.le_def, hk]
      change 1 ≤ (lastOrdGen (z := 1) ((lastOrdGen (z := 1)).symm 1)).val
      rw [Equiv.apply_symm_apply]; rfl)
    erw [Equiv.apply_symm_apply] at h1
    simpa [gGen_one, Matrix.mulVec, dotProduct] using h1
  · intro h y hy
    obtain ⟨n, rfl⟩ := (coordOfOrd (lastOrdGen (z := 1))).symm.surjective y
    fin_cases n
    · rw [Fin.le_def, hk] at hy
      change 1 ≤ (lastOrdGen (z := 1) ((lastOrdGen (z := 1)).symm 0)).val at hy
      rw [Equiv.apply_symm_apply] at hy
      exact absurd hy (by decide)
    · erw [Equiv.apply_symm_apply]
      simpa [gGen_one, Matrix.mulVec, dotProduct] using h

theorem mem_span_e0 (v : Fin 2 → ℂ) : v ∈ Submodule.span ℂ {e 0} ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h
    exact ⟨v 0, by ext i; fin_cases i <;> simp [h]⟩

theorem mem_span_e0_sub_e1 (v : Fin 2 → ℂ) :
    v ∈ Submodule.span ℂ {e 0 - e 1} ↔ v 0 + v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp
    linear_combination -h

theorem flagVec_first_one (k : Fin (oneSlot.card + (firstCompressionGen (z := 1)).z + 1))
    (hk : k.val = 1) : flagVec (firstCompressionGen (z := 1)) k = Submodule.span ℂ {e 0} := by
  ext v; rw [mem_flagVec_first_one k hk, mem_span_e0]

theorem flagVec_last_one (k : Fin (oneSlot.card + (lastCompressionGen (z := 1)).z + 1))
    (hk : k.val = 1) :
    flagVec (lastCompressionGen (z := 1)) k = Submodule.span ℂ {e 0 - e 1} := by
  ext v; rw [mem_flagVec_last_one k hk, mem_span_e0_sub_e1]

/-- **The two flags** (*The asymmetric fundamental theorem of matrix product states*, Example 6.15):
the flags are `0 ⊂ ℂ e₁ ⊂ ℂ²` and `0 ⊂ ℂ (e₁ - e₂) ⊂ ℂ²`. -/
theorem flagVec_one_firstCompression_and_lastCompression :
    (∀ k : Fin (oneSlot.card + (firstCompressionGen (z := 1)).z + 1), k.val = 1 →
      flagVec (firstCompressionGen (z := 1)) k = Submodule.span ℂ {e 0}) ∧
    ∀ k : Fin (oneSlot.card + (lastCompressionGen (z := 1)).z + 1), k.val = 1 →
      flagVec (lastCompressionGen (z := 1)) k = Submodule.span ℂ {e 0 - e 1} :=
  ⟨flagVec_first_one, flagVec_last_one⟩

theorem isIrreducibleAction_blockC :
    ∀ s ∈ oneSlot, Matrix.IsIrreducibleAction (blockC s) := fun s hs =>
  isIrreducibleAction_of_isNormal _ (isNormal_blockC s hs) (blockC_pos s hs)

theorem exists_ne_zero_blockC : ∀ s ∈ oneSlot, ∃ i, blockC s i ≠ 0 := fun s hs =>
  exists_ne_zero_of_isNormal_of_pos (isNormal_blockC s hs) (blockC_pos s hs)

theorem matching_first_last :
    (firstCompressionGen (z := 1)).matching (lastCompressionGen (z := 1))
        isIrreducibleAction_blockC exists_ne_zero_blockC
        isIrreducibleAction_blockC exists_ne_zero_blockC
        ((firstCompressionGen (z := 1)).ord (Sum.inl oneSlotMem)) =
      (lastCompressionGen (z := 1)).ord (Sum.inl oneSlotMem) := by
  refine matching_eq_of_flagVec_inf _ _ _ _ _ _ _ _ ⟨e 0, ?_, ?_, ?_⟩ ?_
  · rw [flagVec_first_one _ rfl]; exact Submodule.mem_span_singleton_self _
  · rw [flagVec_eq_top _ _ rfl]; exact Submodule.mem_top
  · rw [flagVec_eq_bot _ _ rfl]; simp
  · intro j hj v hv1 hv2
    have hj0 : j.val = 0 := by
      have := Fin.lt_def.mp hj
      change j.val < 1 at this
      omega
    rw [flagVec_first_one _ rfl] at hv1
    rw [mem_flagVec_last_one _ (by simp [hj0])] at hv2
    rw [mem_span_e0] at hv1
    have hv : v = 0 := by
      ext i; fin_cases i
      · simpa [hv1] using hv2
      · exact hv1
    rw [hv]
    exact Submodule.zero_mem _

/-- In a reduction of `B` onto `C = (1)` with the slot `b₀` at position `0`, the member `M₁` is
`ℂ e₁` when `b₀` is the block, and `ℂ (e₁ - e₂)` when `b₀` is a zero slot: `M₁` is an invariant
line containing `V_{b₀}`, on which `B` acts by the diagonal block of `b₀`. -/
theorem flagVec_one_cases (P : MultiBlockCompression (tensorBGen 1) oneSlot blockC)
    (b₀ b₁ : BlockIndex oneSlot P.z) (h₀ : (P.ord b₀).val = 0) (h₁ : (P.ord b₁).val = 1)
    (k : Fin (oneSlot.card + P.z + 1)) (hk : k.val = 1) :
    (b₀ = Sum.inl oneSlotMem ∧ flagVec P k = Submodule.span ℂ {e 0}) ∨
      ((∃ t, b₀ = Sum.inr t) ∧ flagVec P k = Submodule.span ℂ {e 0 - e 1}) := by
  have hks : (P.ord b₀).succ = k := Fin.ext (by rw [Fin.val_succ, h₀, hk])
  have hks' : (P.ord b₁).castSucc = k := Fin.ext (by rw [Fin.val_castSucc, h₁, hk])
  set u := P.rightCol b₀ *ᵥ (fun _ => (1 : ℂ)) with hu_def
  have hu : u ∈ flagVec P k := hks ▸ rightCol_mulVec_mem_flagVec P b₀ _
  have hWu : P.leftRow b₀ *ᵥ u = fun _ => 1 := by
    rw [hu_def, Matrix.mulVec_mulVec, P.leftRow_mul_rightCol_self, Matrix.one_mulVec]
  have hu0 : u ≠ 0 := fun h0 => by
    have := congrFun hWu ⟨0, by rw [slotSize_unit]; exact Nat.one_pos⟩
    rw [h0, Matrix.mulVec_zero] at this
    simp at this
  have hu' : P.rightCol b₁ *ᵥ (fun _ => (1 : ℂ)) ∉ flagVec P k := fun hin => by
    have h0 := leftRow_mulVec_eq_zero_of_mem_flagVec P (b := b₁) (hks'.symm ▸ hin)
    rw [Matrix.mulVec_mulVec, P.leftRow_mul_rightCol_self, Matrix.one_mulVec] at h0
    have := congrFun h0 ⟨0, by rw [slotSize_unit]; exact Nat.one_pos⟩
    simp at this
  have hinv : Matrix.IsInvariantSubmodule (tensorBGen 1) (flagVec P k) :=
    fun i v hv => mulVec_mem_flagVec P k i hv
  have hrank : Module.finrank ℂ (flagVec P k) = 1 := by
    have hle : Module.finrank ℂ (flagVec P k) ≤ 2 := by
      simpa using Submodule.finrank_le (flagVec P k)
    have h0 : Module.finrank ℂ (flagVec P k) ≠ 0 := fun h =>
      hu0 ((Submodule.mem_bot ℂ).mp (Submodule.finrank_eq_zero.mp h ▸ hu))
    have h2 : Module.finrank ℂ (flagVec P k) ≠ 2 := fun h =>
      hu' ((Submodule.eq_top_of_finrank_eq (S := flagVec P k) (by rw [h]; simp)) ▸
        Submodule.mem_top)
    omega
  obtain ⟨v, hv, hspan⟩ := exists_eq_span_singleton_of_finrank_eq_one _ hrank
  have hW := leftRow_mulVec_mulVec_of_mem_flagVec P (b := b₀) 0 (hks.symm ▸ hu)
  rcases (isInvariantSubmodule_span_tensorB_iff v hv).mp (hspan ▸ hinv) with h | h
  · have hfk := hspan.trans h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hfk ▸ hu)
    have hBu : tensorBGen 1 0 *ᵥ u = u := by
      rw [← ha]
      ext i; fin_cases i <;> simp [tensorB_apply, Matrix.mulVec, dotProduct]
    rw [hBu, hWu] at hW
    refine Or.inl ⟨?_, hfk⟩
    rcases b₀ with s | t
    · rw [eq_oneSlotMem s]
    · exfalso
      have := congrFun hW 0
      simp [blockOf, Matrix.mulVec, dotProduct] at this
  · have hfk := hspan.trans h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hfk ▸ hu)
    have hBu : tensorBGen 1 0 *ᵥ u = 0 := by
      rw [← ha]
      ext i; fin_cases i <;> simp [tensorB_apply, Matrix.mulVec, dotProduct]
    rw [hBu, Matrix.mulVec_zero, hWu] at hW
    refine Or.inr ⟨?_, hfk⟩
    rcases b₀ with s | t
    · exfalso
      obtain rfl : s = oneSlotMem := eq_oneSlotMem s
      have := congrFun hW 0
      simp [blockOf, blockC, Matrix.mulVec, dotProduct] at this
    · exact ⟨t, rfl⟩

theorem flag_eq_of_flagVec_eq {d DB : ℕ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {D : ι → ℕ} {D' : κ → ℕ} {S : Finset ι} {S' : Finset κ} {C : ∀ s, MPSTensor d (D s)}
    {C' : ∀ s, MPSTensor d (D' s)} {B : MPSTensor d DB} (P : MultiBlockCompression B S C)
    (Q : MultiBlockCompression B S' C') (k : Fin (S.card + P.z + 1))
    (k' : Fin (S'.card + Q.z + 1)) (h : flagVec P k = flagVec Q k') : P.flag k = Q.flag k' :=
  Submodule.restrictScalars_injective ℂ _ _
    (Submodule.map_injective_of_injective (WordModule.toVec B).injective h)

/-- **The labelled flags** (*The asymmetric fundamental theorem of matrix product states*, Example
6.15): the labelled invariant flags of `B` for `C = (1)` are exactly the flags of the two reductions
`g = 1` and `g_tilde`. -/
theorem eq_toFlagData_firstCompression_or_lastCompression
    (F : FlagData (tensorBGen 1).WordModule oneSlot blockC) :
    F = (firstCompressionGen (z := 1)).toFlagData ∨
      F = (lastCompressionGen (z := 1)).toFlagData := by
  have hz : F.z = 1 := by
    have := F.toMultiBlockCompression.dim_eq
    simp only [Finset.sum_const, Finset.card_singleton, smul_eq_mul, mul_one] at this
    change 2 = 1 + F.z at this
    omega
  have hr : F.r = 2 := by rw [F.r_eq, hz]; rfl
  obtain ⟨r, z, H, H0, Hl, Hm, label, hlb, hmat, hunf, hus⟩ := F
  dsimp only at hz hr
  subst hz hr
  set F : FlagData (tensorBGen 1).WordModule oneSlot blockC :=
    ⟨2, 1, H, H0, Hl, Hm, label, hlb, hmat, hunf, hus⟩ with hF
  set P := F.toMultiBlockCompression with hP
  have hH : ∀ k, H k = P.flag (Fin.cast (congrArg (· + 1) F.r_eq) k) :=
    fun k => (F.toMultiBlockCompression_flag k).symm
  have hlab : ∀ k, label k = P.ord.symm (Fin.cast F.r_eq k) :=
    fun k => (F.toMultiBlockCompression_ord_symm k).symm
  have hb₀ : (P.ord (P.ord.symm (Fin.cast F.r_eq 0))).val = 0 := by
    rw [Equiv.apply_symm_apply]; rfl
  have hb₁ : (P.ord (P.ord.symm (Fin.cast F.r_eq 1))).val = 1 := by
    rw [Equiv.apply_symm_apply]; rfl
  have hne : label 0 ≠ label 1 := fun h => absurd (hlb.injective h) (by decide)
  have hH0 : H 0 = ⊥ := H0
  have hH2 : H 2 = ⊤ := Hl
  rcases flagVec_one_cases P _ _ hb₀ hb₁ (Fin.cast (congrArg (· + 1) F.r_eq) 1) rfl with
    ⟨hl0, hflag⟩ | ⟨⟨t, hl0⟩, hflag⟩
  · left
    have hl0' : label 0 = Sum.inl oneSlotMem := (hlab 0).trans hl0
    have hl1 : label 1 = Sum.inr 0 := by
      rcases h1 : label 1 with s | t
      · exact absurd (hl0'.trans ((eq_oneSlotMem s) ▸ h1).symm) hne
      · rw [Subsingleton.elim t 0]
    have hH1 : H 1 = (firstCompressionGen (z := 1)).flag 1 := by
      rw [hH 1]
      exact flag_eq_of_flagVec_eq _ _ _ _ (hflag.trans (flagVec_first_one _ rfl).symm)
    have hHeq : H = (firstCompressionGen (z := 1)).flag := by
      funext k
      fin_cases k
      · exact hH0.trans (firstCompressionGen (z := 1)).flag_zero.symm
      · exact hH1
      · exact hH2.trans (firstCompressionGen (z := 1)).flag_last.symm
    have hleq : label = (firstOrdGen (z := 1)).symm := by
      funext k
      fin_cases k
      · exact hl0'
      · exact hl1
    subst hHeq hleq
    rfl
  · right
    have hl0' : label 0 = Sum.inr 0 := (hlab 0).trans (hl0.trans (congrArg Sum.inr
      (Fin.ext (by have := t.isLt; change t.val < 1 at this; change t.val = 0; omega))))
    have hl1 : label 1 = Sum.inl oneSlotMem := by
      rcases h1 : label 1 with s | t
      · rw [eq_oneSlotMem s]
      · exact absurd (hl0'.trans ((Subsingleton.elim t 0) ▸ h1).symm) hne
    have hH1 : H 1 = (lastCompressionGen (z := 1)).flag 1 := by
      rw [hH 1]
      exact flag_eq_of_flagVec_eq _ _ _ _ (hflag.trans (flagVec_last_one _ rfl).symm)
    have hHeq : H = (lastCompressionGen (z := 1)).flag := by
      funext k
      fin_cases k
      · exact hH0.trans (lastCompressionGen (z := 1)).flag_zero.symm
      · exact hH1
      · exact hH2.trans (lastCompressionGen (z := 1)).flag_last.symm
    have hleq : label = (lastOrdGen (z := 1)).symm := by
      funext k
      fin_cases k
      · exact hl0'
      · exact hl1
    subst hHeq hleq
    rfl

/-- **The matching and the maps** (*The asymmetric fundamental theorem of matrix product states*,
Example 6.15): `W = (1, 0)`, `V = e₁`, `W_tilde = (1, 1)`, `V_tilde = e₁`; the matching sends the
block at position `1` to position `2`; `U = ℂ e₁`, `N = ℂ (e₁ - e₂)`, `W_tilde e₁ = W e₁ = 1`,
`V_tilde - V = 0`. -/
theorem left_right_matching_firstCompression_lastCompression :
    (firstCompressionGen (z := 1)).left oneSlotMem = !![1, 0] ∧
    (firstCompressionGen (z := 1)).right oneSlotMem = !![1; 0] ∧
    (lastCompressionGen (z := 1)).left oneSlotMem = !![1, 1] ∧
    (lastCompressionGen (z := 1)).right oneSlotMem = !![1; 0] ∧
    ((firstCompressionGen (z := 1)).ord (Sum.inl oneSlotMem)).val = 0 ∧
    ((lastCompressionGen (z := 1)).ord (Sum.inl oneSlotMem)).val = 1 ∧
    (firstCompressionGen (z := 1)).matching (lastCompressionGen (z := 1))
        isIrreducibleAction_blockC exists_ne_zero_blockC
        isIrreducibleAction_blockC exists_ne_zero_blockC
        ((firstCompressionGen (z := 1)).ord (Sum.inl oneSlotMem)) =
      (lastCompressionGen (z := 1)).ord (Sum.inl oneSlotMem) ∧
    (let k := (firstCompressionGen (z := 1)).ord (Sum.inl oneSlotMem)
     let m := (firstCompressionGen (z := 1)).matching (lastCompressionGen (z := 1))
       isIrreducibleAction_blockC exists_ne_zero_blockC
       isIrreducibleAction_blockC exists_ne_zero_blockC k
     (((firstCompressionGen (z := 1)).flag k.succ ⊓
         (lastCompressionGen (z := 1)).flag m.succ).restrictScalars ℂ).map
         (WordModule.toVec (tensorBGen 1)).toLinearMap = Submodule.span ℂ {e 0} ∧
     (((firstCompressionGen (z := 1)).flag k.castSucc ⊔
         (lastCompressionGen (z := 1)).flag m.castSucc).restrictScalars ℂ).map
         (WordModule.toVec (tensorBGen 1)).toLinearMap = Submodule.span ℂ {e 0 - e 1}) ∧
    (lastCompressionGen (z := 1)).left oneSlotMem *ᵥ e 0 = ![1] ∧
    (firstCompressionGen (z := 1)).left oneSlotMem *ᵥ e 0 = ![1] ∧
    (lastCompressionGen (z := 1)).right oneSlotMem -
      (firstCompressionGen (z := 1)).right oneSlotMem = 0 := by
  have hfirstW : (firstCompressionGen (z := 1)).left oneSlotMem = !![1, 0] :=
    left_firstCompressionGen.trans rowE0_one
  have hfirstV : (firstCompressionGen (z := 1)).right oneSlotMem = !![1; 0] :=
    right_firstCompressionGen.trans colE0_one
  have hlastW : (lastCompressionGen (z := 1)).left oneSlotMem = !![1, 1] :=
    left_lastCompressionGen.trans rowOnes_one
  have hlastV : (lastCompressionGen (z := 1)).right oneSlotMem = !![1; 0] :=
    right_lastCompressionGen.trans colE0_one
  refine ⟨hfirstW, hfirstV, hlastW, hlastV, rfl, rfl, matching_first_last, ?_, ?_, ?_,
    by rw [hlastV, hfirstV, sub_self]⟩
  · simp only
    rw [matching_first_last, map_toVec_inf, map_toVec_sup]
    refine ⟨?_, ?_⟩
    · change flagVec (firstCompressionGen (z := 1)) _ ⊓
        flagVec (lastCompressionGen (z := 1)) _ = _
      rw [flagVec_first_one _ rfl, flagVec_eq_top _ _ rfl, inf_top_eq]
    · change flagVec (firstCompressionGen (z := 1)) _ ⊔
        flagVec (lastCompressionGen (z := 1)) _ = _
      rw [flagVec_eq_bot _ _ rfl, flagVec_last_one _ rfl, bot_sup_eq]
  · rw [hlastW]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · rw [hfirstW]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

/-- **The reading maps differ, but not after one letter** (*The asymmetric fundamental theorem of
matrix product states*, Example 6.15): `W_tilde e₂ = 1 ≠ 0 = W e₂`, and `W_tilde B = W B`. -/
theorem left_mulVec_e_one_and_left_mul_tensorB :
    (lastCompressionGen (z := 1)).left oneSlotMem *ᵥ e 1 = ![1] ∧
    (firstCompressionGen (z := 1)).left oneSlotMem *ᵥ e 1 = ![0] ∧
    (lastCompressionGen (z := 1)).left oneSlotMem * tensorBGen 1 0 =
      (firstCompressionGen (z := 1)).left oneSlotMem * tensorBGen 1 0 := by
  have hfirstW : (firstCompressionGen (z := 1)).left oneSlotMem = !![1, 0] :=
    left_firstCompressionGen.trans rowE0_one
  have hlastW : (lastCompressionGen (z := 1)).left oneSlotMem = !![1, 1] :=
    left_lastCompressionGen.trans rowOnes_one
  refine ⟨?_, ?_, ?_⟩
  · rw [hlastW]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · rw [hfirstW]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · rw [hlastW, hfirstW, tensorB_apply]
    ext a b; fin_cases a; fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Only the second reduction is split** (*The asymmetric fundamental theorem of matrix product
states*, Example 6.15): the second reduction is split and the first is not. -/
theorem remainder_lastCompression_eq_zero_and_firstCompression_ne_zero :
    (lastCompressionGen (z := 1)).remainder = 0 ∧
      (firstCompressionGen (z := 1)).remainder ≠ 0 := by
  have hfirstW : (firstCompressionGen (z := 1)).left oneSlotMem = !![1, 0] :=
    left_firstCompressionGen.trans rowE0_one
  have hfirstV : (firstCompressionGen (z := 1)).right oneSlotMem = !![1; 0] :=
    right_firstCompressionGen.trans colE0_one
  have hlastW : (lastCompressionGen (z := 1)).left oneSlotMem = !![1, 1] :=
    left_lastCompressionGen.trans rowOnes_one
  have hlastV : (lastCompressionGen (z := 1)).right oneSlotMem = !![1; 0] :=
    right_lastCompressionGen.trans colE0_one
  constructor
  · funext i
    rw [MultiBlockCompression.remainder_oneSlot _ oneSlotMem, hlastV, hlastW, tensorB_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [blockC]
  · intro h
    have h0 := congrFun h 0
    rw [MultiBlockCompression.remainder_oneSlot _ oneSlotMem, hfirstV, hfirstW,
      tensorB_apply] at h0
    have := congrFun (congrFun h0 0) 1
    simp [blockC] at this

end OneBlock

end MultiBlockExamples
