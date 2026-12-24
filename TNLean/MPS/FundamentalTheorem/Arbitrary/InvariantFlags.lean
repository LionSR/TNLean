/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import QICLean.Algebra.Module.Subquotient
public import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
public import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor

/-!
# Invariant flags of an arbitrary tensor

An invariant flag of a tensor `B` is a composition series, from `0` to the whole bond space, of
invariant subspaces. Each step is a simple module over the word algebra; written in a basis it is
a tensor, admissible exactly when some letter acts on the step as a nonzero map. Every invariant
flag is the flag of a reduction of `B` onto the tensors of its nonzero steps. The fundamental
theorem for arbitrary tensors then reads: `B` and `B'` generate the same states exactly when the
nonzero steps of an invariant flag of `B` and of one of `B'` are isomorphic in pairs, and it does
not matter which flags are chosen.

## Main definitions

* `MPSTensor.moduleTensor M`: a finite-dimensional module over the word algebra as a tensor.
* `MPSTensor.nonzeroSteps s`, `MPSTensor.stepTensor s k`: the nonzero steps of a flag, and the
  tensor of a step.

## Main results

* `MPSTensor.exists_multiBlockCompression_flag_eq`: every invariant flag is the flag of a reduction.
* `MPSTensor.sameMPV₂Pos_iff_exists_equiv_nonzeroSteps`: the fundamental theorem for flags.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open WordAlgebra

variable {α : Type*}

/-! ### Modules as tensors -/

section Module

variable (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
  [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M]

/-- The tensor of a finite-dimensional module over the word algebra: its letters are the matrices,
in a basis, of the actions of the letters. -/
noncomputable def moduleTensor : MPTensor α (Fin (Module.finrank ℂ M)) :=
  fun i => LinearMap.toMatrix' ((Module.finBasis ℂ M).equivFun.conj
    (Algebra.lsmul ℂ ℂ M (ofWord [i] : WordAlgebra α)))

/-- A finite-dimensional module is the word module of its tensor. -/
theorem nonempty_linearEquiv_wordModule_moduleTensor :
    Nonempty (M ≃ₗ[WordAlgebra α] (moduleTensor (α := α) M).WordModule) := by
  refine ⟨linearEquivOfLetter ((Module.finBasis ℂ M).equivFun.trans
    (moduleTensor M).wordRep.asModuleEquiv.symm) fun i x => ?_⟩
  apply (moduleTensor (α := α) M).wordRep.asModuleEquiv.injective
  rw [asModuleEquiv_ofWord_smul]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Kraus.evalWord,
    Matrix.mul_one, moduleTensor, LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, Algebra.lsmul_coe]

/-- The word traces of a module are those of its tensor. -/
theorem trace_evalWord_moduleTensor (w : List α) :
    (Kraus.evalWord (moduleTensor (α := α) M) w).trace = traceWord M w := by
  obtain ⟨e⟩ := nonempty_linearEquiv_wordModule_moduleTensor (α := α) M
  rw [traceWord_congr e, traceWord_wordModule]

/-- The tensor of a simple module on which some letter acts as a nonzero map is admissible. -/
theorem isAdmissible_moduleTensor [IsSimpleModule (WordAlgebra α) M]
    (h : HasNonzeroLetter α M) : IsAdmissible (moduleTensor (α := α) M) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_wordModule_moduleTensor (α := α) M
  refine ⟨((isIrreducibleAction_and_pos_iff_isSimpleModule _).2 (IsSimpleModule.congr e.symm)).1,
    ?_⟩
  obtain ⟨i, x, hx⟩ := h
  refine ⟨i, fun h0 => hx (e.injective ?_)⟩
  apply (moduleTensor (α := α) M).wordRep.asModuleEquiv.injective
  rw [map_smul, asModuleEquiv_ofWord_smul]
  simp [Kraus.evalWord, h0]

end Module

/-! ### Invariant flags -/

variable {DB DB' : ℕ} {B : MPTensor α (Fin DB)} {B' : MPTensor α (Fin DB')}

variable (s : CompositionSeries (Submodule (WordAlgebra α) B.WordModule))
  (s' : CompositionSeries (Submodule (WordAlgebra α) B'.WordModule))

open Classical in
/-- The nonzero steps of an invariant flag: those on which some letter acts as a nonzero map. -/
noncomputable def nonzeroSteps : Finset (Fin s.length) :=
  Finset.univ.filter fun k => HasNonzeroLetter α (flagStep s k)

variable {s} in
theorem mem_nonzeroSteps {k : Fin s.length} :
    k ∈ nonzeroSteps s ↔ HasNonzeroLetter α (flagStep s k) := by
  simp [nonzeroSteps]

/-- The tensor of a step of an invariant flag. -/
noncomputable abbrev stepTensor (k : Fin s.length) :
    MPTensor α (Fin (Module.finrank ℂ (flagStep s k))) :=
  moduleTensor (flagStep s k)

variable {s s'}

/-- The tensor of a nonzero step is admissible. -/
theorem isAdmissible_stepTensor {k : Fin s.length} (hk : k ∈ nonzeroSteps s) :
    IsAdmissible (stepTensor s k) :=
  isAdmissible_moduleTensor _ (mem_nonzeroSteps.1 hk)

/-- **Every invariant flag is the flag of a reduction.** For an invariant flag `s` of `B` there is
a reduction `Q` of `B` onto the tensors of the nonzero steps of `s` whose flag is `s`, with the
block of a nonzero step `k` at position `k`; the zero blocks of `Q` sit at the zero steps. -/
theorem exists_multiBlockCompression_flag_eq (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    ∃ (Q : MultiBlockCompression B (nonzeroSteps s) (stepTensor s))
      (hr : s.length = (nonzeroSteps s).card + Q.z),
      (∀ k : Fin (s.length + 1), Q.flag (Fin.cast (congrArg (· + 1) hr) k) = s k) ∧
        ∀ (k : Fin s.length) (hk : k ∈ nonzeroSteps s),
          Q.ord (Sum.inl ⟨k, hk⟩) = Fin.cast hr k := by
  let e : {k // HasNonzeroLetter α (flagStep s k)} ≃ {k // k ∈ nonzeroSteps s} :=
    Equiv.subtypeEquivRight fun _ => mem_nonzeroSteps.symm
  let F : FlagData B.WordModule (nonzeroSteps s) (stepTensor s) := .ofCompositionSeries h0 h1 e
    fun k => by exact nonempty_linearEquiv_wordModule_moduleTensor (α := α) (flagStep s k.val)
  refine ⟨F.toMultiBlockCompression, F.r_eq, F.toMultiBlockCompression_flag, fun k hk => ?_⟩
  change finCongr F.r_eq (F.labelEquiv.symm (Sum.inl ⟨k, hk⟩)) = Fin.cast F.r_eq k
  rw [show F.labelEquiv.symm (Sum.inl ⟨k, hk⟩) = k from F.labelEquiv.symm_apply_eq.2
    (flagLabel_of_hasNonzeroLetter e (mem_nonzeroSteps.1 hk)).symm]
  rfl

/-- **The fundamental theorem for invariant flags.** Let `s` and `s'` be invariant flags of `B` and
`B'`, any whatsoever. The two tensors generate the same states at every positive length if and only
if a bijection between the nonzero steps of `s` and of `s'` pairs isomorphic modules. -/
theorem sameMPV₂Pos_iff_exists_equiv_nonzeroSteps (h0 : s.head = ⊥) (h1 : s.last = ⊤)
    (h0' : s'.head = ⊥) (h1' : s'.last = ⊤) :
    SameMPV₂Pos B B' ↔ ∃ e : {k // k ∈ nonzeroSteps s} ≃ {k // k ∈ nonzeroSteps s'},
      ∀ k, Nonempty (flagStep s k.val ≃ₗ[WordAlgebra α] flagStep s' (e k).val) := by
  classical
  have key {D : ℕ} {A : MPTensor α (Fin D)}
      {t : CompositionSeries (Submodule (WordAlgebra α) A.WordModule)} (ht : t.head = ⊥)
      (ht' : t.last = ⊤) (w : List α) (hw : w ≠ []) : (Kraus.evalWord A w).trace =
        ∑ k : {k // k ∈ nonzeroSteps t}, traceWord (flagStep t k.val) w := by
    rw [← traceWord_wordModule, traceWord_eq_sum_flagStep ht ht',
      sum_traceWord_eq_sum_hasNonzeroLetter hw]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_nonzeroSteps.symm) _ _
      fun _ => rfl
  rw [sameMPV₂Pos_iff_forall_trace_evalWord_eq]
  constructor
  · intro h
    exact exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
      (fun k => mem_nonzeroSteps.1 k.property) (fun k => mem_nonzeroSteps.1 k.property)
      fun w hw => by rw [← key h0 h1 w hw, ← key h0' h1' w hw, h w hw]
  · rintro ⟨e, he⟩ w hw
    rw [key h0 h1 w hw, key h0' h1' w hw]
    exact Fintype.sum_equiv e _ _ fun k => traceWord_congr (he k).some w

end MPSTensor
