/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.FiniteLength
public import QICLean.Algebra.Module.Subquotient
public import TNLean.MPS.FundamentalTheorem.WordModule.FlagData
public import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
public import QICLean.Spectral.Eigenvalue.WordAlgebra

/-!
# The composition-series flag of the asymmetric compression theorem

Let `M` be a finite-dimensional module over the word algebra whose word traces are the sums of
the word traces of a finite family of normal blocks `C s`, `s ∈ S`, of positive bond dimension
(`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.5, hypothesis
eq:p5-main-hypothesis through eq:p5-main-word-traces). Then `M` carries a labelled invariant flag
`MPSTensor.FlagData`: a composition series whose factors are the blocks, each exactly once, and
one-dimensional zero modules. This is the module-theoretic core of Theorem 7.7, clauses (i)–(iii)
and (vii), obtained here from any composition series of `M`: since word traces count simple modules,
the steps on which some letter acts as a nonzero map are the blocks, up to a permutation.

## Main results

* `WordAlgebra.traceWord_congr`, `WordAlgebra.traceWord_eq_add_quotient`: word traces are
  invariant under isomorphism and additive over an invariant submodule.
* `WordAlgebra.traceWord_eq_sum_subquot`, `MPSTensor.trace_evalWord_eq_sum_traceWord_subquot`:
  word traces are the sums of the word traces on the steps of an invariant flag.
* `MPSTensor.FlagData.ofCompositionSeries`: a composition series with its nonzero steps matched
  with the blocks is a labelled invariant flag.
* `MPSTensor.exists_flagData_of_isSimpleModule`, `MPSTensor.exists_flagData`: the flag theorem for
  simple blocks with nontrivial letter actions, and its normal-block corollary.

## References

Blueprint chapter *The Multi-Block Asymmetric Fundamental Theorem* (`ch:asymmetric_ft`):
`def:asym_flag_data`, *Labelled invariant flag*, and `thm:asym_flag_theorem`, *The flag theorem*.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open WordAlgebra

variable {α : Type*} {D : ℕ} {ι : Type*}

/-- **Traces along an arbitrary invariant flag** (*The asymmetric fundamental theorem of matrix
product states*, Lemma 4.1): for a flag `0 = M_0 ⊆ M_1 ⊆ ⋯ ⊆ M_r = ℂ^{D_B}` of subspaces invariant
under every letter of `B` and every word `w`, the empty word included, `tr B^w` is the sum of the
traces induced on the steps `M_k / M_{k-1}`. -/
theorem trace_evalWord_eq_sum_traceWord_subquot {DB : ℕ} (B : MPTensor α (Fin DB)) {r : ℕ}
    (M : Fin (r + 1) → Submodule (WordAlgebra α) B.WordModule) (h0 : M 0 = ⊥)
    (hlast : M (Fin.last r) = ⊤) (hmono : Monotone M) (w : List α) :
    (Kraus.evalWord B w).trace =
      ∑ k : Fin r, traceWord (Submodule.subquot (M k.castSucc) (M k.succ)) w := by
  rw [← traceWord_wordModule, ← traceWord_eq_sum_subquot M h0 hmono w, hlast]
  exact traceWord_congr Submodule.topEquiv.symm w

/-- A tensor with a nonzero letter has a letter acting as a nonzero map on its word module. -/
lemma exists_ofWord_smul_ne_zero_of_exists_ne_zero {C : MPTensor α (Fin D)} (h : ∃ i, C i ≠ 0) :
    HasNonzeroLetter α C.WordModule := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, Matrix.mulVec (C i) u ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Matrix.ext fun r k => by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single k 1)) r)
  refine ⟨i, C.wordRep.asModuleEquiv.symm u, fun h => hu ?_⟩
  have := congrArg C.wordRep.asModuleEquiv h
  rw [asModuleEquiv_ofWord_smul, map_zero, LinearEquiv.apply_symm_apply] at this
  simpa [Kraus.evalWord] using this

/-- On a normal tensor of positive bond dimension some generator acts nontrivially. -/
lemma exists_ofWord_smul_ne_zero_of_isNormal (B : MPTensor α (Fin D)) (hB : Kraus.IsNormal B)
    (hD : 0 < D) : HasNonzeroLetter α B.WordModule := by
  refine exists_ofWord_smul_ne_zero_of_exists_ne_zero ?_
  by_contra h
  push Not at h
  obtain ⟨L, hL, hspan⟩ := hB
  have hbot : Kraus.wordSpan B L = ⊥ := by
    rw [Kraus.wordSpan, Submodule.span_eq_bot]
    rintro _ ⟨σ, rfl⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    dsimp only
    rw [List.ofFn_succ, Kraus.evalWord, h, zero_mul]
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  exact (bot_ne_top (α := Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))) (hbot.symm.trans hspan)

/-! ### Composition series -/

section CompositionSeries

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]

/-- A finite-dimensional module over the word algebra has a composition series from `0` to the
whole module. -/
theorem _root_.WordAlgebra.exists_compositionSeries (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (WordAlgebra α) M] [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M] :
    ∃ s : CompositionSeries (Submodule (WordAlgebra α) M), s.head = ⊥ ∧ s.last = ⊤ := by
  have : IsNoetherian (WordAlgebra α) M := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian (WordAlgebra α) M := isArtinian_of_tower ℂ inferInstance
  exact exists_compositionSeries_of_isNoetherian_isArtinian _ _

variable (s : CompositionSeries (Submodule (WordAlgebra α) M))

/-- The step `s_k / s_{k-1}` of a composition series. -/
abbrev flagStep (k : Fin s.length) : Type _ := Submodule.subquot (s k.castSucc) (s k.succ)

/-- A step of a composition series is a simple module. -/
instance isSimpleModule_flagStep (k : Fin s.length) :
    IsSimpleModule (WordAlgebra α) (flagStep s k) :=
  (covBy_iff_quot_is_simple (s.lt_succ k).le).1 (s.step k)

variable [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M]

/-- A step of a composition series of a finite-dimensional module is finite dimensional. -/
instance finiteDimensional_flagStep (k : Fin s.length) : FiniteDimensional ℂ (flagStep s k) := by
  have : FiniteDimensional ℂ (s k.succ) :=
    Module.Finite.of_injective ((s k.succ).subtype.restrictScalars ℂ) (s k.succ).subtype_injective
  exact LinearEquiv.finiteDimensional
    (Submodule.Quotient.restrictScalarsEquiv ℂ ((s k.castSucc).comap (s k.succ).subtype))

variable {s}

/-- The trace of a word is the sum of its traces on the steps of a composition series. -/
theorem traceWord_eq_sum_flagStep (h0 : s.head = ⊥) (h1 : s.last = ⊤) (w : List α) :
    traceWord M w = ∑ k, traceWord (flagStep s k) w := by
  rw [← traceWord_eq_sum_subquot s h0 s.strictMono.monotone w,
    show s (Fin.last s.length) = ⊤ from h1]
  exact traceWord_congr Submodule.topEquiv.symm w

variable {S : Finset ι} {D : ι → ℕ} {C : ∀ t, MPTensor α (Fin (D t))}

open Classical in
/-- The labels of the steps of a composition series: a step with a nonzero letter is labelled by the
block matched with it, the others are numbered. -/
noncomputable def flagLabel (e : {k // HasNonzeroLetter α (flagStep s k)} ≃ {t // t ∈ S}) :
    Fin s.length ≃ {t // t ∈ S} ⊕ Fin (Fintype.card {k // ¬ HasNonzeroLetter α (flagStep s k)}) :=
  (Equiv.sumCompl _).symm.trans (e.sumCongr (Fintype.equivFin _))

omit [Module ℂ M] [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M] in
theorem flagLabel_of_hasNonzeroLetter
    (e : {k // HasNonzeroLetter α (flagStep s k)} ≃ {t // t ∈ S}) {k : Fin s.length}
    (hk : HasNonzeroLetter α (flagStep s k)) : flagLabel e k = Sum.inl (e ⟨k, hk⟩) := by
  classical
  have h : (Equiv.sumCompl fun k => HasNonzeroLetter α (flagStep s k)).symm k = .inl ⟨k, hk⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [flagLabel, h]

/-- A composition series whose steps with a nonzero letter are matched with the blocks is a
labelled invariant flag; the other steps are one-dimensional. -/
noncomputable def FlagData.ofCompositionSeries (h0 : s.head = ⊥) (h1 : s.last = ⊤)
    (e : {k // HasNonzeroLetter α (flagStep s k)} ≃ {t // t ∈ S})
    (he : ∀ k, Nonempty (flagStep s k.val ≃ₗ[WordAlgebra α] (C (e k)).WordModule)) :
    FlagData M S C :=
  have hzero {k t} (hk : flagLabel e k = Sum.inr t) (i : α) (x : flagStep s k) :
      (ofWord [i] : WordAlgebra α) • x = 0 := by_contra fun hx =>
    Sum.inl_ne_inr ((flagLabel_of_hasNonzeroLetter e ⟨i, x, hx⟩).symm.trans hk)
  { r := s.length
    z := _
    H := s
    H_zero := h0
    H_last := h1
    H_mono := s.strictMono.monotone
    label := flagLabel e
    label_bijective := (flagLabel e).bijective
    matched := fun k t hk => by
      obtain ⟨k', rfl⟩ := e.surjective t
      obtain rfl : k = k'.val := (flagLabel e).injective
        (hk.trans (flagLabel_of_hasNonzeroLetter e k'.property).symm)
      exact he k'
    unmatched_finrank := fun _ _ hk =>
      finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero (hzero hk)
    unmatched_smul := fun _ _ hk => hzero hk }

end CompositionSeries

/-- **Flag theorem for simple word-module blocks**: a finite-dimensional module whose word traces
are the sums of the word traces of a finite family of blocks with simple word modules and
nontrivial letter actions carries a labelled invariant flag whose factors are the blocks, each
once, and one-dimensional zero modules. Any composition series will do: its steps with a nonzero
letter and the blocks have equal sums of word traces, so a bijection pairs isomorphic modules. -/
theorem exists_flagData_of_isSimpleModule {S : Finset ι} {D : ι → ℕ}
    (C : ∀ s, MPTensor α (Fin (D s)))
    (hsimple : ∀ s ∈ S, IsSimpleModule (WordAlgebra α) (C s).WordModule)
    (hact : ∀ s ∈ S, HasNonzeroLetter α (C s).WordModule)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
    [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M]
    (htr : ∀ w : List α, w ≠ [] →
      traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) :
    Nonempty (FlagData M S C) := by
  classical
  obtain ⟨s, h0, h1⟩ := WordAlgebra.exists_compositionSeries (α := α) M
  have (t : {t // t ∈ S}) := hsimple t t.property
  obtain ⟨e, he⟩ := exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
    (M := fun k : {k // HasNonzeroLetter α (flagStep s k)} => flagStep s k.val)
    (N := fun t : {t // t ∈ S} => (C t).WordModule) (fun k => k.property)
    (fun t => hact t t.property)
    fun w hw => by
      rw [← sum_traceWord_eq_sum_hasNonzeroLetter hw, ← traceWord_eq_sum_flagStep h0 h1, htr w hw,
        ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun t _ => (traceWord_wordModule _ w).symm
  exact ⟨.ofCompositionSeries h0 h1 e he⟩

/-- The flag theorem: a finite-dimensional module whose word traces are the sums of the word
traces of a family of normal blocks of positive bond dimension carries a labelled invariant flag
whose factors are the blocks, each once, and one-dimensional zero modules (Theorem 7.7 (i)–(iii),
(vii) of the P5 note, at the level of the word-algebra module). -/
theorem exists_flagData {S : Finset ι} {D : ι → ℕ} (C : ∀ s, MPTensor α (Fin (D s)))
    (hC : ∀ s ∈ S, Kraus.IsNormal (C s)) (hD : ∀ s ∈ S, 0 < D s)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
    [IsScalarTower ℂ (WordAlgebra α) M] [FiniteDimensional ℂ M]
    (htr : ∀ w : List α, w ≠ [] →
      traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) :
    Nonempty (FlagData M S C) :=
  exists_flagData_of_isSimpleModule C
    (fun s hs => isSimpleModule_wordModule_of_isNormal (C s) (hC s hs) (hD s hs))
    (fun s hs => exists_ofWord_smul_ne_zero_of_isNormal (C s) (hC s hs) (hD s hs)) M htr

end MPSTensor
