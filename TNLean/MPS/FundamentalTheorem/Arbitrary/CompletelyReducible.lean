/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TNLean.MPS.FundamentalTheorem.Arbitrary.InvariantFlags
public import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
import TNLean.MPS.FundamentalTheorem.Compression.UniquenessBlocks
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Completely reducible tensors and unitary gauges

A tensor is *completely reducible* when its word module is semisimple, a direct sum of simple
submodules, its *summands*; the zero summands are the lines on which every letter acts as zero.
Two completely reducible tensors have the same states exactly when their nonzero summands are
isomorphic in pairs; with equal bond dimensions, or without zero summands, exactly when they are
gauge equivalent. Between irreducible right-normalized tensors every gauge
is a nonzero scalar times a unitary, and the unitary is unique up to a phase.

## Main results

* `MPSTensor.sameMPV₂Pos_iff_exists_equiv_forall_nonempty_linearEquiv`,
  `MPSTensor.sameMPV₂Pos_iff_isGaugeRelated_of_isSemisimpleModule`,
  `MPSTensor.sameMPV₂Pos_iff_isGaugeRelated_of_forall_exists_smul_ne_zero`.
* `MPSTensor.exists_ne_zero_and_exists_mem_unitaryGroup_eq_smul`,
  `MPSTensor.exists_norm_eq_one_and_eq_smul_of_mem_unitaryGroup`.
* `MPSTensor.norm_eq_one_and_exists_pos_mem_unitaryGroup_eq_smul_of_leftCanonical`: unitary gauges
  between left-canonical tensors.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

section CompletelyReducible

open WordAlgebra

/-! ### Direct sums of simple submodules -/

section DirectSum

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Matched summands give isomorphic modules**: two internal direct sums of families of
submodules matched by a bijection pairing isomorphic summands are isomorphic. -/
private theorem nonempty_linearEquiv_of_iSupIndep {ι κ M' : Type*} [AddCommGroup M']
    [Module R M'] (N : ι → Submodule R M) (N' : κ → Submodule R M') (hN : iSupIndep N)
    (htop : ⨆ j, N j = ⊤) (hN' : iSupIndep N') (htop' : ⨆ k, N' k = ⊤) (f : ι ≃ κ)
    (h : ∀ j, Nonempty (N j ≃ₗ[R] N' (f j))) : Nonempty (M ≃ₗ[R] M') := by
  classical
  have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hN, htop⟩
  have hi' := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N').2 ⟨hN', htop'⟩
  let φ : ∀ k, N (f.symm k) ≃ₗ[R] N' k := fun k =>
    (h (f.symm k)).some.trans (LinearEquiv.ofEq _ _ (congrArg N' (f.apply_symm_apply k)))
  exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hi).symm.trans
    ((DirectSum.lequivCongrLeft R f).trans ((DFinsupp.mapRange.linearEquiv φ).trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap N') hi')))⟩

end DirectSum

section WordModule

variable {α : Type*}

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
  [IsScalarTower ℂ (WordAlgebra α) M]

/-- Two modules of equal finite dimension on which every letter acts as zero are isomorphic. -/
private theorem nonempty_linearEquiv_of_forall_smul_eq_zero {N : Type*} [AddCommGroup N]
    [Module ℂ N] [Module (WordAlgebra α) N] [IsScalarTower ℂ (WordAlgebra α) N]
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (hM : ∀ (i : α) (x : M), (ofWord [i] : WordAlgebra α) • x = 0)
    (hN : ∀ (i : α) (x : N), (ofWord [i] : WordAlgebra α) • x = 0)
    (h : Module.finrank ℂ M = Module.finrank ℂ N) : Nonempty (M ≃ₗ[WordAlgebra α] N) :=
  ⟨linearEquivOfLetter (LinearEquiv.ofFinrankEq M N h) fun i x => by
    rw [hM, hN, map_zero]⟩

/-- The empty word has trace the dimension. -/
private theorem traceWord_nil [FiniteDimensional ℂ M] :
    traceWord M ([] : List α) = Module.finrank ℂ M := by
  rw [traceWord_def, ofWord_nil, map_one, LinearMap.trace_one]

/-- Submodules of a finite-dimensional module are finite-dimensional. -/
private theorem finiteDimensional_submodule [FiniteDimensional ℂ M]
    (K : Submodule (WordAlgebra α) M) : FiniteDimensional ℂ K :=
  Module.Finite.of_injective (K.subtype.restrictScalars ℂ) K.subtype_injective

/-- An independent family of simple submodules of a finite-dimensional module is finite. -/
private theorem finite_of_iSupIndep [FiniteDimensional ℂ M] {ι : Type*}
    (N : ι → Submodule (WordAlgebra α) M) (hN : iSupIndep N)
    (hsimple : ∀ j, IsSimpleModule (WordAlgebra α) (N j)) : Finite ι := by
  have : IsNoetherian (WordAlgebra α) M := isNoetherian_of_tower ℂ inferInstance
  exact WellFoundedGT.finite_of_iSupIndep hN fun j => (isSimpleModule_iff_isAtom.1 (hsimple j)).1

/-- **Traces over a direct sum**: the trace of a word on an internal direct sum of simple
submodules is the sum of its traces on the summands. -/
private theorem traceWord_eq_sum_of_iSupIndep [FiniteDimensional ℂ M] {ι : Type*} [Fintype ι]
    (N : ι → Submodule (WordAlgebra α) M) (hN : iSupIndep N) (htop : ⨆ j, N j = ⊤) (w : List α) :
    traceWord M w = ∑ j, traceWord (N j) w := by
  classical
  have := fun j => finiteDimensional_submodule (N j)
  have hi : DirectSum.IsInternal fun j => (N j).restrictScalars ℂ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hN, htop⟩
  have : ∀ j, FiniteDimensional ℂ ((N j).restrictScalars ℂ) := this
  exact LinearMap.trace_eq_sum_trace_restrict hi
    (f := Algebra.lsmul ℂ ℂ M (ofWord w : WordAlgebra α)) fun j x hx => (N j).smul_mem _ hx

/-- For a nonempty word only the summands with a nonzero letter contribute. -/
private theorem traceWord_eq_sum_subtype_of_iSupIndep [FiniteDimensional ℂ M] {ι : Type*}
    [Finite ι] (N : ι → Submodule (WordAlgebra α) M) (hN : iSupIndep N) (htop : ⨆ j, N j = ⊤)
    [Fintype {j // HasNonzeroLetter α (N j)}] {w : List α} (hw : w ≠ []) :
    traceWord M w = ∑ j : {j // HasNonzeroLetter α (N j)}, traceWord (N j.val) w := by
  have := Fintype.ofFinite ι
  rw [traceWord_eq_sum_of_iSupIndep N hN htop, sum_traceWord_eq_sum_hasNonzeroLetter hw]

end WordModule

variable {α : Type*} {DA DB : ℕ} {A : MPTensor α (Fin DA)} {B : MPTensor α (Fin DB)}

/-! ### Completely reducible tensors -/

/-- **Completely reducible tensors, the states**. Let the word modules of `A` and `B` be the
internal direct sums of the simple submodules `N j` and `N' k`. Then `A` and `B` have the same
states if and only if a bijection between the nonzero summands (those on which some letter acts as a
nonzero map) pairs isomorphic summands. -/
theorem sameMPV₂Pos_iff_exists_equiv_forall_nonempty_linearEquiv {ι κ : Type*}
    (N : ι → Submodule (WordAlgebra α) A.WordModule)
    (N' : κ → Submodule (WordAlgebra α) B.WordModule)
    (hN : iSupIndep N) (hNtop : ⨆ j, N j = ⊤) (hNsimple : ∀ j, IsSimpleModule (WordAlgebra α) (N j))
    (hN' : iSupIndep N') (hN'top : ⨆ k, N' k = ⊤)
    (hN'simple : ∀ k, IsSimpleModule (WordAlgebra α) (N' k)) :
    SameMPV₂Pos A B ↔
      ∃ e : {j // HasNonzeroLetter α (N j)} ≃ {k // HasNonzeroLetter α (N' k)},
        ∀ j, Nonempty (N j.val ≃ₗ[WordAlgebra α] N' (e j).val) := by
  classical
  have := finite_of_iSupIndep N hN hNsimple
  have := finite_of_iSupIndep N' hN' hN'simple
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have := fun j => finiteDimensional_submodule (N j)
  have := fun k => finiteDimensional_submodule (N' k)
  simp only [sameMPV₂Pos_iff_forall_trace_evalWord_eq, ← traceWord_wordModule]
  constructor
  · intro h
    refine exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
      (M := fun j : {j // HasNonzeroLetter α (N j)} => N j.val)
      (N := fun k : {k // HasNonzeroLetter α (N' k)} => N' k.val)
      (fun j => j.property) (fun k => k.property) fun w hw => ?_
    rw [← traceWord_eq_sum_subtype_of_iSupIndep N hN hNtop hw,
      ← traceWord_eq_sum_subtype_of_iSupIndep N' hN' hN'top hw, h w hw]
  · rintro ⟨e, he⟩ w hw
    rw [traceWord_eq_sum_subtype_of_iSupIndep N hN hNtop hw,
      traceWord_eq_sum_subtype_of_iSupIndep N' hN' hN'top hw]
    exact Fintype.sum_equiv e _ _ fun j => traceWord_congr (he j).some w

/-- **The dimension count**: the bond dimension of a tensor whose word module is the internal
direct sum of simple submodules `L j` is the sum of the dimensions of the summands with `q j`
plus the number of the others, provided these are lines. -/
private theorem natCast_eq_sum_traceWord_nil_add_card {D' : ℕ} (A' : MPTensor α (Fin D'))
    {γ : Type*}
    [Fintype γ] (L : γ → Submodule (WordAlgebra α) A'.WordModule) (q : γ → Prop)
    [DecidablePred q] (hL : iSupIndep L) (hLtop : ⨆ j, L j = ⊤)
    (hLone : ∀ j, ¬ q j → Module.finrank ℂ (L j) = 1) :
    (D' : ℂ) = ∑ j : {j // q j}, traceWord (L j.val) ([] : List α) +
      Fintype.card {j // ¬ q j} := by
  have h1 := traceWord_eq_sum_of_iSupIndep L hL hLtop []
  rw [traceWord_wordModule, ← Fintype.sum_subtype_add_sum_subtype q] at h1
  rw [show (D' : ℂ) = Matrix.trace (Kraus.evalWord A' []) by simp [Kraus.evalWord], h1,
    Fintype.card_eq_sum_ones, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := finiteDimensional_submodule (L j.val)
  rw [traceWord_nil, hLone j.val j.property, Nat.cast_one]

/-- Matched nonzero summands and equal bond dimensions give a gauge. The zero
summands are lines with zero letters, equally many on both sides by the dimension count. -/
private theorem isGaugeRelated_of_exists_equiv_forall_nonempty_linearEquiv {ι κ : Type*}
    (N : ι → Submodule (WordAlgebra α) A.WordModule)
    (N' : κ → Submodule (WordAlgebra α) B.WordModule)
    (hN : iSupIndep N) (hNtop : ⨆ j, N j = ⊤) (hNsimple : ∀ j, IsSimpleModule (WordAlgebra α) (N j))
    (hN' : iSupIndep N') (hN'top : ⨆ k, N' k = ⊤)
    (hN'simple : ∀ k, IsSimpleModule (WordAlgebra α) (N' k)) (hD : DA = DB)
    (e : {j // HasNonzeroLetter α (N j)} ≃ {k // HasNonzeroLetter α (N' k)})
    (he : ∀ j, Nonempty (N j.val ≃ₗ[WordAlgebra α] N' (e j).val)) : IsGaugeRelated A B := by
  classical
  have := finite_of_iSupIndep N hN hNsimple
  have := finite_of_iSupIndep N' hN' hN'simple
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  let p : ι → Prop := fun j => HasNonzeroLetter α (N j)
  let p' : κ → Prop := fun k => HasNonzeroLetter α (N' k)
  have hzero : ∀ j, ¬ p j → ∀ (i : α) (x : N j), (ofWord [i] : WordAlgebra α) • x = 0 :=
    fun j hj i x => by_contra fun hx => hj ⟨i, x, hx⟩
  have hzero' : ∀ k, ¬ p' k → ∀ (i : α)
      (x : N' k), (ofWord [i] : WordAlgebra α) • x = 0 :=
    fun k hk i x => by_contra fun hx => hk ⟨i, x, hx⟩
  have hone : ∀ j, ¬ p j → Module.finrank ℂ (N j) = 1 := fun j hj => by
    have := hNsimple j
    exact finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero (M := N j) (hzero j hj)
  have hone' : ∀ k, ¬ p' k → Module.finrank ℂ (N' k) = 1 := fun k hk => by
    have := hN'simple k
    exact finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero (M := N' k) (hzero' k hk)
  -- the dimension count
  have hcard : Fintype.card {j // ¬ p j} = Fintype.card {k // ¬ p' k} := by
    have hA := natCast_eq_sum_traceWord_nil_add_card A N p hN hNtop hone
    have hB := natCast_eq_sum_traceWord_nil_add_card B N' p' hN' hN'top hone'
    have hsum : ∑ j : {j // p j}, traceWord (N j.val) ([] : List α) =
        ∑ k : {k // p' k}, traceWord (N' k.val) ([] : List α) :=
      Fintype.sum_equiv e _ _ fun j => traceWord_congr (he j).some []
    have hDc : (DA : ℂ) = DB := by rw [hD]
    have hc : (Fintype.card {j // ¬ p j} : ℂ) = Fintype.card {k // ¬ p' k} := by
      linear_combination hB + hDc - hA - hsum
    exact_mod_cast hc
  let eZ : {j // ¬ p j} ≃ {k // ¬ p' k} := Fintype.equivOfCardEq hcard
  let f : ι ≃ κ := (Equiv.sumCompl p).symm.trans ((e.sumCongr eZ).trans (Equiv.sumCompl p'))
  have hf : ∀ j, Nonempty (N j ≃ₗ[WordAlgebra α] N' (f j)) := by
    intro j
    by_cases hj : p j
    · rw [show f j = (e ⟨j, hj⟩).val by simp [f, Equiv.sumCompl_symm_apply_of_pos hj]]
      exact he ⟨j, hj⟩
    · rw [show f j = (eZ ⟨j, hj⟩).val by simp [f, Equiv.sumCompl_symm_apply_of_neg hj]]
      have := finiteDimensional_submodule (N j)
      have := finiteDimensional_submodule (N' (eZ ⟨j, hj⟩).val)
      exact nonempty_linearEquiv_of_forall_smul_eq_zero (M := N j) (N := N' (eZ ⟨j, hj⟩).val)
        (hzero j hj)
        (hzero' _ (eZ ⟨j, hj⟩).property) (by rw [hone j hj, hone' _ (eZ ⟨j, hj⟩).property])
  exact isGaugeRelated_iff_nonempty_linearEquiv_wordModule.2
    (nonempty_linearEquiv_of_iSupIndep N N' hN hNtop hN' hN'top f hf)

/-- **Completely reducible tensors of equal bond dimension**. Two completely reducible tensors of
the same bond dimension have the same states if and only if they are gauge equivalent. -/
theorem sameMPV₂Pos_iff_isGaugeRelated_of_isSemisimpleModule
    (hA : IsSemisimpleModule (WordAlgebra α) A.WordModule)
    (hB : IsSemisimpleModule (WordAlgebra α) B.WordModule) (hD : DA = DB) :
    SameMPV₂Pos A B ↔ IsGaugeRelated A B := by
  refine ⟨fun h => ?_, IsGaugeRelated.sameMPV₂Pos⟩
  obtain ⟨SA, hindA, hsupA, hsimA⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (WordAlgebra α) A.WordModule
  obtain ⟨SB, hindB, hsupB, hsimB⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (WordAlgebra α) B.WordModule
  have hNA := (sSupIndep_iff SA).1 hindA
  have hNB := (sSupIndep_iff SB).1 hindB
  have htopA : ⨆ m : SA, (m : Submodule (WordAlgebra α) A.WordModule) = ⊤ := by
    rw [← sSup_eq_iSup']; exact hsupA
  have htopB : ⨆ m : SB, (m : Submodule (WordAlgebra α) B.WordModule) = ⊤ := by
    rw [← sSup_eq_iSup']; exact hsupB
  obtain ⟨e, he⟩ := (sameMPV₂Pos_iff_exists_equiv_forall_nonempty_linearEquiv _ _ hNA htopA
    (fun m => hsimA m.val m.property) hNB htopB fun m => hsimB m.val m.property).1 h
  exact isGaugeRelated_of_exists_equiv_forall_nonempty_linearEquiv _ _ hNA htopA
    (fun m => hsimA m.val m.property) hNB htopB (fun m => hsimB m.val m.property) hD e he

/-- **Completely reducible tensors without zero summands**. Let the word modules of `A` and `B` be
the internal direct sums of the simple submodules `N j` and `N' k`, on each of which some letter
acts as a nonzero map. Then `A` and `B` have the same states if and only if they are gauge
equivalent. -/
theorem sameMPV₂Pos_iff_isGaugeRelated_of_forall_exists_smul_ne_zero {ι κ : Type*}
    (N : ι → Submodule (WordAlgebra α) A.WordModule)
    (N' : κ → Submodule (WordAlgebra α) B.WordModule)
    (hN : iSupIndep N) (hNtop : ⨆ j, N j = ⊤) (hNsimple : ∀ j, IsSimpleModule (WordAlgebra α) (N j))
    (hN' : iSupIndep N') (hN'top : ⨆ k, N' k = ⊤)
    (hN'simple : ∀ k, IsSimpleModule (WordAlgebra α) (N' k))
    (h0 : ∀ j, HasNonzeroLetter α (N j))
    (h0' : ∀ k, HasNonzeroLetter α (N' k)) :
    SameMPV₂Pos A B ↔ IsGaugeRelated A B := by
  refine ⟨fun h => ?_, IsGaugeRelated.sameMPV₂Pos⟩
  obtain ⟨e, he⟩ := (sameMPV₂Pos_iff_exists_equiv_forall_nonempty_linearEquiv N N' hN hNtop
    hNsimple hN' hN'top hN'simple).1 h
  let f : ι ≃ κ :=
    (Equiv.subtypeUnivEquiv h0).symm.trans (e.trans (Equiv.subtypeUnivEquiv h0'))
  exact isGaugeRelated_iff_nonempty_linearEquiv_wordModule.2
    (nonempty_linearEquiv_of_iSupIndep N N' hN hNtop hN' hN'top f fun j => he ⟨j, h0 j⟩)

/-! ### Unitary gauges -/

variable [Fintype α] {D : ℕ}

/-- **Unitary gauges, existence**. Let `A` and `B` be
irreducible and right-normalized, `∑_i A^i A^{i†} = 1 = ∑_i B^i B^{i†}`. Every gauge `X` with
`B^i = X A^i X⁻¹` is a nonzero scalar times a unitary. -/
theorem exists_ne_zero_and_exists_mem_unitaryGroup_eq_smul {A B : MPTensor α (Fin D)}
    (hA : Matrix.IsIrreducibleAction A) (hB : Matrix.IsIrreducibleAction B)
    (hAu : Kraus.IsUnital A) (hBu : Kraus.IsUnital B) (X : GL (Fin D) ℂ)
    (hX : ∀ i, B i = (X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      (X : Matrix (Fin D) (Fin D) ℂ) = c • U := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, one_ne_zero, 1, one_mem _, Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  -- the adjoint tensors are left-canonical and irreducible
  have hAt : Kraus.IsIrreducibleFamily (fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
      (Kraus.isIrreducibleMap_mapLM_conjTranspose A
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A
          ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily A).1 hA)))
  have hBt : Kraus.IsIrreducibleFamily (fun i => (B i)ᴴ) :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
      (Kraus.isIrreducibleMap_mapLM_conjTranspose B
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B
          ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily B).1 hB)))
  have hAl : IsLeftCanonical (fun i => (A i)ᴴ) := by
    change ∑ i, ((A i)ᴴ)ᴴ * (A i)ᴴ = 1
    simp only [Matrix.conjTranspose_conjTranspose]
    exact hAu
  have hBl : IsLeftCanonical (fun i => (B i)ᴴ) := by
    change ∑ i, ((B i)ᴴ)ᴴ * (B i)ᴴ = 1
    simp only [Matrix.conjTranspose_conjTranspose]
    exact hBu
  -- they are gauge equivalent through `X^{-†}`
  let Y : GL (Fin D) ℂ :=
    ⟨((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)ᴴ, (X : Matrix (Fin D) (Fin D) ℂ)ᴴ,
      by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]⟩
  have hY : ∀ i, (fun i => (B i)ᴴ) i = (1 : ℂ) • ((Y : Matrix (Fin D) (Fin D) ℂ) *
      (fun i => (A i)ᴴ) i * ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    intro i
    change (B i)ᴴ = (1 : ℂ) • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)ᴴ * (A i)ᴴ *
      (X : Matrix (Fin D) (Fin D) ℂ)ᴴ)
    rw [one_smul, hX i, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨U, -, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible Y 1
    one_ne_zero hY hAl hBl hAt hBt
  have hBU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ :=
    fun i => by
      simpa only [one_smul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hU i)
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 U.property
  have hUU' : (U : Matrix (Fin D) (Fin D) ℂ) * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 U.property
  -- `U† X` commutes with every letter of `A`, hence is a scalar (Schur)
  have hcomm : ∀ i, (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X * A i =
      A i * ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X) := by
    intro i
    have hXA : (X : Matrix (Fin D) (Fin D) ℂ) * A i = B i * X := by
      rw [hX i, Matrix.mul_assoc ((X : Matrix (Fin D) (Fin D) ℂ) * A i), Units.inv_mul,
        Matrix.mul_one]
    rw [Matrix.mul_assoc, hXA, hBU i]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_intertwines hA hcomm
  have hXc : (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) := by
    calc (X : Matrix (Fin D) (Fin D) ℂ)
        = U * ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X) := by
          rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = c • (U : Matrix (Fin D) (Fin D) ℂ) := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, fun hc0 => ?_, U, U.property, hXc⟩
  have h1 : (X : Matrix (Fin D) (Fin D) ℂ) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
    1 := Units.mul_inv X
  rw [hXc, hc0, zero_smul, Matrix.zero_mul] at h1
  exact zero_ne_one h1

omit [Fintype α] in
/-- **Unitary gauges, uniqueness up to a phase**. For an
irreducible `A`, two unitaries `U`, `U'` with `B^i = U A^i U† = U' A^i U'†` differ by a phase. In
particular the unitary of `exists_ne_zero_and_exists_mem_unitaryGroup_eq_smul` is unique up to a
phase. -/
theorem exists_norm_eq_one_and_eq_smul_of_mem_unitaryGroup {A B : MPTensor α (Fin D)}
    (hA : Matrix.IsIrreducibleAction A) {U U' : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h : ∀ i, B i = U * A i * Uᴴ) (h' : ∀ i, B i = U' * A i * U'ᴴ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U' = c • U := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, norm_one, Subsingleton.elim _ _⟩
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
  have hU'U' : U'ᴴ * U' = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU'
  have hUU' : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hU
  -- `U'† U` commutes with every letter of `A`, hence is a scalar (Schur)
  have hcomm : ∀ i, U'ᴴ * U * A i = A i * (U'ᴴ * U) := by
    intro i
    calc U'ᴴ * U * A i = U'ᴴ * (U * A i * Uᴴ) * U := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      _ = U'ᴴ * (U' * A i * U'ᴴ) * U := by rw [← h i, h' i]
      _ = A i * (U'ᴴ * U) := by simp only [← Matrix.mul_assoc, hU'U', Matrix.one_mul]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_intertwines hA hcomm
  have hc' : Uᴴ * U' = star c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    have := congrArg Matrix.conjTranspose hc
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] at this
  have hU'eq : U' = star c • U := by
    calc U' = U * (Uᴴ * U') := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = star c • U := by rw [hc', Matrix.mul_smul, Matrix.mul_one]
  have hcc : c * star c = 1 := by
    have h1 : U'ᴴ * U' = (c * star c) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      rw [hU'eq, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, hUU,
        smul_smul]
    rw [hU'U'] at h1
    have h2 := congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
    simpa using h2.symm
  refine ⟨star c, ?_, hU'eq⟩
  have hn : ‖c‖ ^ 2 = 1 := by
    have h3 : (Complex.normSq c : ℂ) = 1 := by rw [← Complex.mul_conj]; exact hcc
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h3
  rw [norm_star]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 hn

end CompletelyReducible

section UnitaryGauges

/-!
## Unitary gauges between left-canonical tensors

Let `A` be irreducible and left-canonical, `B` left-canonical, `ζ ≠ 0` and `X` invertible with
`B^i = ζ X A^i X⁻¹` for every letter. Then `|ζ| = 1` and `X = κ U` with `κ > 0` and `U` unitary.

The tensor `B` is gauge related to `ζ A`, hence irreducible. The Perron–Frobenius argument for the
adjoint transfer map, which has `X†X` and `1` as positive eigenvectors, is
`MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible`; it gives `|ζ| = 1`
and a unitary `U` with `B^i = ζ U A^i U†`. Then `U† X` commutes with every `A^i`, so it is a
nonzero scalar `c` by Schur's lemma, and `X = |c| ((c / |c|) U)`.

### Main results

* `MPSTensor.norm_eq_one_and_exists_pos_mem_unitaryGroup_eq_smul_of_leftCanonical`.
-/

variable {α : Type*} {D : ℕ}

/-- If `B^i = ζ X A^i X⁻¹` with `ζ ≠ 0` and `A` irreducible, then `B` is irreducible: it is gauge
related to `ζ A`, whose word module is simple. -/
private theorem isIrreducibleAction_of_eq_smul_conj [NeZero D] {A B : MPTensor α (Fin D)}
    (hA : Matrix.IsIrreducibleAction A) {ζ : ℂ} (hζ : ζ ≠ 0) (X : GL (Fin D) ℂ)
    (hX : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    Matrix.IsIrreducibleAction B := by
  have hg : IsGaugeRelated B (ζ • A) := by
    refine ⟨X, ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ), Units.mul_inv X,
      Units.inv_mul X, fun i => ?_⟩
    rw [hX i, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc ((X : Matrix (Fin D) (Fin D) ℂ) * A i), Units.inv_mul, Matrix.mul_one]
  have := (isIrreducibleAction_and_pos_iff_isSimpleModule (ζ • A)).1
    ⟨isIrreducibleAction_smul hA hζ, NeZero.pos D⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_wordModule_of_isGaugeRelated hg
  exact ((isIrreducibleAction_and_pos_iff_isSimpleModule B).2 (IsSimpleModule.congr e)).1

/-- **Unitary gauges.** Let `A` be irreducible and left-canonical, `B`
left-canonical, `ζ ≠ 0`, and `X` invertible with `B^i = ζ X A^i X⁻¹` for every letter. Then
`|ζ| = 1` and `X = κ U` with `κ > 0` and `U` unitary. -/
theorem norm_eq_one_and_exists_pos_mem_unitaryGroup_eq_smul_of_leftCanonical [NeZero D]
    [Fintype α] {A B : MPTensor α (Fin D)} (hA : Matrix.IsIrreducibleAction A)
    (hAl : IsLeftCanonical A) (hBl : IsLeftCanonical B) {ζ : ℂ} (hζ : ζ ≠ 0)
    (X : GL (Fin D) ℂ)
    (hX : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ‖ζ‖ = 1 ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      (X : Matrix (Fin D) (Fin D) ℂ) = (κ : ℂ) • U := by
  have hB := isIrreducibleAction_of_eq_smul_conj hA hζ X hX
  obtain ⟨U, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible X ζ
    hζ hX hAl hBl ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily A).1 hA)
    ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily B).1 hB)
  refine ⟨hζ1, ?_⟩
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 U.property
  have hUU' : (U : Matrix (Fin D) (Fin D) ℂ) * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 U.property
  -- `X A^i X⁻¹ = U A^i U†`, cancelling `ζ`
  have hconj : ∀ i, (X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
        (U : Matrix (Fin D) (Fin D) ℂ) * A i * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := fun i =>
    smul_right_injective _ hζ ((hX i).symm.trans (hU i))
  -- `U† X` commutes with every letter of `A`, hence is a scalar (Schur)
  have hcomm : ∀ i, (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X * A i =
      A i * ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X) := by
    intro i
    have hXA : (X : Matrix (Fin D) (Fin D) ℂ) * A i =
        (U : Matrix (Fin D) (Fin D) ℂ) * A i * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X := by
      rw [← hconj i, Matrix.mul_assoc ((X : Matrix (Fin D) (Fin D) ℂ) * A i), Units.inv_mul,
        Matrix.mul_one]
    rw [Matrix.mul_assoc, hXA]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_intertwines hA hcomm
  have hXc : (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) := by
    calc (X : Matrix (Fin D) (Fin D) ℂ)
        = U * ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * X) := by
          rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = c • (U : Matrix (Fin D) (Fin D) ℂ) := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  have hc0 : c ≠ 0 := by
    intro hc0
    have h1 : (X : Matrix (Fin D) (Fin D) ℂ) *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.mul_inv X
    rw [hXc, hc0, zero_smul, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  -- `X = |c| ((c / |c|) U)`, and `(c / |c|) U` is unitary
  have hκ : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hκ0 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hs : ‖(‖c‖ : ℂ)⁻¹ * c‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ.le, inv_mul_cancel₀ hκ.ne']
  have hss : star ((‖c‖ : ℂ)⁻¹ * c) * ((‖c‖ : ℂ)⁻¹ * c) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hs]
    simp
  refine ⟨‖c‖, hκ, ((‖c‖ : ℂ)⁻¹ * c) • (U : Matrix (Fin D) (Fin D) ℂ), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul, hss, one_smul]
  · rw [smul_smul, mul_inv_cancel_left₀ hκ0, hXc]

end UnitaryGauges

end MPSTensor
