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
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Completely reducible tensors

A tensor is *completely reducible* when its word module is semisimple, a direct sum of simple
submodules, its *summands*; the zero summands are the lines on which every letter acts as zero.
Two completely reducible tensors have the same states exactly when their nonzero summands are
isomorphic in pairs; with equal bond dimensions, or without zero summands, exactly when they are
gauge equivalent. A unitary gauge between irreducible tensors is unique up to a phase.

## Main results

* `MPSTensor.sameMPV₂Pos_iff_exists_equiv_forall_nonempty_linearEquiv`,
  `MPSTensor.sameMPV₂Pos_iff_isGaugeRelated_of_isSemisimpleModule`,
  `MPSTensor.sameMPV₂Pos_iff_isGaugeRelated_of_forall_exists_smul_ne_zero`.
* `MPSTensor.exists_norm_eq_one_and_eq_smul_of_mem_unitaryGroup`.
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

/-- **Unitary gauges, uniqueness up to a phase**. For an irreducible `A`, two unitaries `U`, `U'`
with `B^i = U A^i U† = U' A^i U'†` differ by a phase. Between irreducible right-normalized tensors
every gauge is a nonzero scalar times such a unitary, by
`MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible`. -/
theorem exists_norm_eq_one_and_eq_smul_of_mem_unitaryGroup {D : ℕ} {A B : MPTensor α (Fin D)}
    (hA : Matrix.IsIrreducibleAction A) {U U' : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h : ∀ i, B i = U * A i * Uᴴ) (h' : ∀ i, B i = U' * A i * U'ᴴ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U' = c • U := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, norm_one, Subsingleton.elim _ _⟩
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h3 : U'ᴴ * U' = 1 := Matrix.mem_unitaryGroup_iff'.1 hU'
  -- `U† U'` commutes with every letter of `A`, hence is a scalar (Schur)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_intertwines hA (X := Uᴴ * U') fun i => by
    calc Uᴴ * U' * A i = Uᴴ * (U' * A i * U'ᴴ) * U' := by
          simp only [Matrix.mul_assoc, h3, Matrix.mul_one]
      _ = Uᴴ * (U * A i * Uᴴ) * U' := by rw [← h' i, h i]
      _ = A i * (Uᴴ * U') := by simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hU'eq : U' = c • U := by
    rw [← Matrix.one_mul U', ← h2, Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, ?_, hU'eq⟩
  rw [hU'eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul] at h3
  have h4 : star c * c = 1 := by simpa using congrFun (congrFun h3 ⟨0, hD⟩) ⟨0, hD⟩
  rw [Complex.star_def, Complex.conj_mul'] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by exact_mod_cast h4)

end CompletelyReducible

end MPSTensor
