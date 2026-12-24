/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.WordModule.Flag
public import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
import TNLean.MPS.Tensor.Words.TracePairing
import Mathlib.RingTheory.FiniteLength
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The positive-word character lemma

For the word algebra `F = WordAlgebra ι` over `ℂ` and its positive ideal `F₊ = ker aug`, this file
proves the positive-word character lemma (blueprint `lem:asym_character` in
`blueprint/src/chapter/ch25_asymmetric_ft_algebra.tex`): if two finite-dimensional `F`-modules `U`
and `V` satisfy `tr (ρ_U p) = tr (ρ_V p)` for every `p ∈ F₊` (equivalently, equal traces on all
nonempty words), then every finite-dimensional simple `F`-module other than the one-dimensional
zero module `WordAlgebra.ZeroModule ι` occurs with the same multiplicity in their composition
series, so there exist integers `a, b : ℕ` and a finite-dimensional semisimple `F`-module `M`
without a `ZeroModule ι` summand such that `U^{\mathrm{ss}} ≃ M × (Fin a → ZeroModule ι)` and
`V^{\mathrm{ss}} ≃ M × (Fin b → ZeroModule ι)`.

The word traces of a module are the sums of those of its composition factors, and word traces count
the simple modules on which some letter acts as a nonzero map (`SimpleSeparation.lean`).

## Main definitions

* `WordAlgebra.ZeroModule`: the one-dimensional `WordAlgebra ι`-module on which every generator
  acts as zero (acting through `WordAlgebra.aug`).
* `WordAlgebra.Semisimplification`: the semisimplification `U^{\mathrm{ss}}` of a
  finite-dimensional `WordAlgebra ι`-module `U`, formed as the direct sum of the simple factors of
  a composition series of `U`.
* `WordAlgebra.compositionMultiplicity`: the multiplicity of a `WordAlgebra ι`-module `Q` among
  the composition factors of `U`.

## Main results

* `WordAlgebra.nonempty_linearEquiv_zeroModule_iff`: a finite-dimensional simple module is
  isomorphic to `ZeroModule ι` if and only if every generator acts as zero.
* `WordAlgebra.nonempty_linearEquiv_semisimplification`,
  `WordAlgebra.traceChar_semisimplification`,
  `WordAlgebra.card_subquot_equiv_eq_compositionMultiplicity`: existence, Jordan–Hölder uniqueness,
  and trace preservation of the semisimplification and composition multiplicities.
* `WordAlgebra.compositionMultiplicity_eq_of_traceChar_eq_on_ker_aug`,
  `WordAlgebra.exists_semisimplification_equiv_prod_zeroModule`,
  `WordAlgebra.exists_semisimplification_equiv_prod_zeroModule_of_traceWord_eq`: the positive-word
  character lemma.
* `MPSTensor.exists_semisimplification_equiv_prod_zeroModule_of_sameMPV₂Pos`: tensor corollary for
  tensors with equal periodic vectors at every positive length.
-/

@[expose] public section

universe u v w

namespace WordAlgebra

open MPSTensor (flagStep)

section ZeroModule

variable {ι : Type*}

/-- The one-dimensional `WordAlgebra ι`-module on which every generator acts as zero, realized as
`ℂ` with `WordAlgebra ι` acting through the augmentation `WordAlgebra.aug`. -/
def ZeroModule (_ : Type*) : Type := ℂ

instance : AddCommGroup (ZeroModule ι) := inferInstanceAs (AddCommGroup ℂ)

instance : Module ℂ (ZeroModule ι) := inferInstanceAs (Module ℂ ℂ)

noncomputable instance : Module (WordAlgebra ι) (ZeroModule ι) :=
  RingHom.toModule (aug (ι := ι)).toRingHom

instance : IsScalarTower ℂ (WordAlgebra ι) (ZeroModule ι) :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    let x' : ℂ := x
    change aug (algebraMap ℂ (WordAlgebra ι) c) * x' = c * x'
    rw [AlgHom.commutes]
    rfl

instance : FiniteDimensional ℂ (ZeroModule ι) := inferInstanceAs (FiniteDimensional ℂ ℂ)

instance : IsSimpleModule (WordAlgebra ι) (ZeroModule ι) := by
  have hfin : Module.finrank ℂ (ZeroModule ι) = 1 := Module.finrank_self ℂ
  have : IsSimpleModule ℂ (ZeroModule ι) := isSimpleModule_iff_finrank_eq_one.2 hfin
  have : Nontrivial (ZeroModule ι) := IsSimpleModule.nontrivial ℂ _
  rw [isSimpleModule_iff]
  refine ⟨fun K => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top (K.restrictScalars ℂ) with h | h
  · left
    exact (Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 h
  · right
    exact (Submodule.restrictScalars_eq_top_iff ℂ _ _).1 h

/-- Every one-letter generator acts as zero on `ZeroModule ι`. -/
private lemma ofWord_smul_zeroModule (i : ι) (x : ZeroModule ι) :
    (ofWord [i] : WordAlgebra ι) • x = 0 := by
  let x' : ℂ := x
  change aug (ofWord [i]) * x' = 0
  simp [aug_ofWord]

/-- A finite-dimensional simple `WordAlgebra ι`-module is isomorphic to `ZeroModule ι` if and only
if every generator acts on it as zero (blueprint `lem:asym_zero_module`). -/
theorem nonempty_linearEquiv_zeroModule_iff {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    [Module (WordAlgebra ι) Q] [IsScalarTower ℂ (WordAlgebra ι) Q] [FiniteDimensional ℂ Q]
    [IsSimpleModule (WordAlgebra ι) Q] :
    Nonempty (Q ≃ₗ[WordAlgebra ι] ZeroModule ι) ↔
      ∀ (i : ι) (q : Q), (ofWord [i] : WordAlgebra ι) • q = 0 := by
  constructor
  · rintro ⟨e⟩ i q
    apply e.injective
    rw [map_smul, map_zero, ofWord_smul_zeroModule]
  · intro h0
    have hfin : Module.finrank ℂ Q = Module.finrank ℂ (ZeroModule ι) := by
      rw [finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero h0]
      exact (Module.finrank_self ℂ).symm
    let eℂ : Q ≃ₗ[ℂ] ZeroModule ι := LinearEquiv.ofFinrankEq Q (ZeroModule ι) hfin
    refine ⟨linearEquivOfLetter eℂ fun i q => ?_⟩
    rw [h0 i q, map_zero, ofWord_smul_zeroModule]

/-- A finite-dimensional simple `WordAlgebra ι`-module is non-isomorphic to `ZeroModule ι` if and
only if some generator acts on it nontrivially. -/
private lemma isEmpty_linearEquiv_zeroModule_iff {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    [Module (WordAlgebra ι) Q] [IsScalarTower ℂ (WordAlgebra ι) Q] [FiniteDimensional ℂ Q]
    [IsSimpleModule (WordAlgebra ι) Q] :
    IsEmpty (Q ≃ₗ[WordAlgebra ι] ZeroModule ι) ↔
      ∃ (i : ι) (q : Q), (ofWord [i] : WordAlgebra ι) • q ≠ 0 := by
  rw [← not_nonempty_iff, nonempty_linearEquiv_zeroModule_iff]
  push Not
  rfl

end ZeroModule

section Semisimplification

variable {ι : Type*}

/-- View a composition series from `⊥` to `⊤` as a `CoveringMatching.CoveringChain`. -/
private def toCoveringChain {U : Type*} [AddCommGroup U] [Module (WordAlgebra ι) U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    CoveringMatching.CoveringChain (Submodule (WordAlgebra ι) U) s.length where
  toFun := s
  toFun_zero := h0
  toFun_last := h1
  covBy := s.step

/-- The trace character of a finite product of finite-dimensional word-algebra modules is the sum
of the trace characters of the factors. -/
private theorem traceChar_pi {α : Type*} [Fintype α] (F : α → Type*)
    [∀ a, AddCommGroup (F a)] [∀ a, Module ℂ (F a)] [∀ a, Module (WordAlgebra ι) (F a)]
    [∀ a, IsScalarTower ℂ (WordAlgebra ι) (F a)] [∀ a, FiniteDimensional ℂ (F a)]
    (p : WordAlgebra ι) :
    traceChar (∀ a, F a) p = ∑ a, traceChar (F a) p := by
  classical
  let b : ∀ a, Module.Basis (Fin (Module.finrank ℂ (F a))) ℂ (F a) := fun a =>
    Module.finBasis ℂ (F a)
  let B := Pi.basis b
  rw [traceChar_apply, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [traceChar_apply, LinearMap.trace_eq_matrix_trace ℂ (b a), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.lsmul_apply, B, Pi.basis_apply,
    Pi.basis_repr, Pi.smul_apply, Pi.single_eq_same]

/-- Along any composition series from `⊥` to `⊤`, the trace character of `U` is the sum of the
trace characters of its composition factors (extending `lem:asym_trace_additivity` by linearity). -/
private theorem traceChar_eq_sum_subquot {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤)
    (p : WordAlgebra ι) :
    traceChar U p =
      ∑ k : Fin s.length, traceChar (flagStep s k) p := by
  induction p using MonoidAlgebra.induction_on with
  | of g => exact MPSTensor.traceWord_eq_sum_flagStep h0 h1 (FreeMonoid.toList g)
  | add f g hf hg => simp only [map_add, hf, hg, Finset.sum_add_distrib]
  | smul c f hf => simp only [map_smul, hf, Finset.smul_sum]

/-- A chosen composition series from `⊥` to `⊤` for a finite-dimensional `WordAlgebra ι`-module. -/
noncomputable def chosenSeries (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    CompositionSeries (Submodule (WordAlgebra ι) U) :=
  Classical.choose (exists_compositionSeries (α := ι) U)

private lemma chosenSeries_head (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    (chosenSeries ι U).head = ⊥ :=
  (Classical.choose_spec (exists_compositionSeries (α := ι) U)).1

private lemma chosenSeries_last (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    (chosenSeries ι U).last = ⊤ :=
  (Classical.choose_spec (exists_compositionSeries (α := ι) U)).2

/-- The semisimplification `U^{\mathrm{ss}}` of a finite-dimensional `WordAlgebra ι`-module `U`,
formed as the direct sum of the simple composition factors of a chosen composition series. Up to
`WordAlgebra ι`-linear equivalence it does not depend on the choice of series
(`WordAlgebra.nonempty_linearEquiv_semisimplification`). -/
noncomputable def Semisimplification (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    Type _ :=
  ∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k

section SemisimplificationInstances

variable (U : Type*) [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
  [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]

noncomputable instance : AddCommGroup (Semisimplification ι U) :=
  inferInstanceAs <| AddCommGroup (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

noncomputable instance : Module ℂ (Semisimplification ι U) :=
  inferInstanceAs <| Module ℂ (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

noncomputable instance : Module (WordAlgebra ι) (Semisimplification ι U) :=
  inferInstanceAs <| Module (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

instance : IsScalarTower ℂ (WordAlgebra ι) (Semisimplification ι U) :=
  inferInstanceAs <| IsScalarTower ℂ (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

instance : FiniteDimensional ℂ (Semisimplification ι U) := by
  exact inferInstanceAs <| FiniteDimensional ℂ (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

instance : IsSemisimpleModule (WordAlgebra ι) (Semisimplification ι U) := by
  exact inferInstanceAs <| IsSemisimpleModule (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    flagStep (chosenSeries ι U) k)

/-- Identification of `Semisimplification ι U` with the underlying product of factors. -/
private noncomputable def semisimplificationEquivPi :
    Semisimplification ι U ≃ₗ[WordAlgebra ι]
      (∀ k : Fin (chosenSeries ι U).length,
        flagStep (chosenSeries ι U) k) :=
  LinearEquiv.refl (WordAlgebra ι) _

end SemisimplificationInstances

/-- Jordan–Hölder uniqueness of the semisimplification: for any composition series `s` of `U` from
`⊥` to `⊤`, the direct sum of its composition factors is isomorphic to `Semisimplification ι U`. -/
theorem nonempty_linearEquiv_semisimplification {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    Nonempty ((∀ k : Fin s.length, flagStep s k) ≃ₗ[WordAlgebra ι]
      Semisimplification ι U) := by
  let c := toCoveringChain s h0 h1
  let c₀ := toCoveringChain (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U)
  let e : Fin s.length ≃ Fin (chosenSeries ι U).length := c.jumpEquiv c₀
  have he := c.nonempty_subquotEquiv_jumpEquiv c₀
  let e₁ := LinearEquiv.piCongrRight fun k => (he k).some
  let e₂ := LinearEquiv.piCongrLeft (WordAlgebra ι)
    (fun l => flagStep (chosenSeries ι U) l) e
  let e₃ := (semisimplificationEquivPi (ι := ι) U).symm
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- The trace character of the semisimplification `U^{\mathrm{ss}}` agrees with the trace character
of `U` on every element of the word algebra. -/
theorem traceChar_semisimplification (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (p : WordAlgebra ι) :
    traceChar (Semisimplification ι U) p = traceChar U p := by
  rw [traceChar_congr (semisimplificationEquivPi U) p, traceChar_pi,
    ← traceChar_eq_sum_subquot (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U) p]

/-- The multiplicity of a `WordAlgebra ι`-module `Q` among the composition factors of a
finite-dimensional module `U` (independent of the choice of composition series by
`WordAlgebra.card_subquot_equiv_eq_compositionMultiplicity`). -/
noncomputable def compositionMultiplicity (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (Q : Type*) [AddCommGroup Q] [Module (WordAlgebra ι) Q] : ℕ :=
  Nat.card {k : Fin (chosenSeries ι U).length //
    Nonempty (flagStep (chosenSeries ι U) k ≃ₗ[WordAlgebra ι] Q)}

/-- Jordan–Hölder invariance of composition multiplicities: every composition series of `U` from
`⊥` to `⊤` has `compositionMultiplicity ι U Q` factors isomorphic to `Q`. -/
theorem card_subquot_equiv_eq_compositionMultiplicity {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤)
    (Q : Type*) [AddCommGroup Q] [Module (WordAlgebra ι) Q] :
    Nat.card {k : Fin s.length //
        Nonempty (flagStep s k ≃ₗ[WordAlgebra ι] Q)} =
      compositionMultiplicity ι U Q := by
  let c := toCoveringChain s h0 h1
  let c₀ := toCoveringChain (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U)
  let e : Fin s.length ≃ Fin (chosenSeries ι U).length := c.jumpEquiv c₀
  have he := c.nonempty_subquotEquiv_jumpEquiv c₀
  exact Nat.card_congr <| Equiv.subtypeEquiv e fun k =>
    ⟨fun ⟨f⟩ => ⟨(he k).some.symm.trans f⟩, fun ⟨f⟩ => ⟨(he k).some.trans f⟩⟩

end Semisimplification

section PositiveWordCharacter

variable {ι : Type*}

/-- Modules with equal trace characters on `F₊` have equal sums of word traces over the steps of
their composition series. -/
private theorem sum_traceWord_flagStep_eq
    {U : Type u} [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
    [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (WordAlgebra ι) V]
    [IsScalarTower ℂ (WordAlgebra ι) V] [FiniteDimensional ℂ V]
    (h : ∀ p : WordAlgebra ι, aug p = 0 → traceChar U p = traceChar V p) (w : List ι)
    (hw : w ≠ []) : ∑ k, traceWord (flagStep (chosenSeries ι U) k) w =
      ∑ l, traceWord (flagStep (chosenSeries ι V) l) w := by
  rw [← MPSTensor.traceWord_eq_sum_flagStep (chosenSeries_head U) (chosenSeries_last U),
    ← MPSTensor.traceWord_eq_sum_flagStep (chosenSeries_head V) (chosenSeries_last V)]
  exact h _ (by simp [aug_ofWord, hw])

/-- **Positive-word character lemma (multiplicity form)** (blueprint `lem:asym_character`).
If two finite-dimensional `WordAlgebra ι`-modules `U` and `V` satisfy
`traceChar U p = traceChar V p` for every `p ∈ F₊` (`aug p = 0`), then every finite-dimensional
simple `WordAlgebra ι`-module not isomorphic to `ZeroModule ι` occurs with the same multiplicity
in their composition series. -/
theorem compositionMultiplicity_eq_of_traceChar_eq_on_ker_aug
    {U : Type u} [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
    [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (WordAlgebra ι) V]
    [IsScalarTower ℂ (WordAlgebra ι) V] [FiniteDimensional ℂ V]
    (h : ∀ p : WordAlgebra ι, aug p = 0 → traceChar U p = traceChar V p)
    (Q : Type w) [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra ι) Q]
    [IsScalarTower ℂ (WordAlgebra ι) Q] [FiniteDimensional ℂ Q] [IsSimpleModule (WordAlgebra ι) Q]
    (hQ : IsEmpty (Q ≃ₗ[WordAlgebra ι] ZeroModule ι)) :
    compositionMultiplicity ι U Q = compositionMultiplicity ι V Q :=
  card_nonempty_linearEquiv_eq (M := flagStep (chosenSeries ι U))
    (N := flagStep (chosenSeries ι V)) Q (sum_traceWord_flagStep_eq h)
    (isEmpty_linearEquiv_zeroModule_iff.1 hQ)

/-- Split a dependent product over an index type according to a decidable predicate. -/
private noncomputable def piEquivProdSubtype {R α : Type*} [Ring R] (P : α → Prop)
    [DecidablePred P] (F : α → Type*) [∀ a, AddCommGroup (F a)] [∀ a, Module R (F a)] :
    (∀ a, F a) ≃ₗ[R] (∀ a : {x // P x}, F a.val) × (∀ a : {x // ¬ P x}, F a.val) where
  toFun f := (fun a => f a.val, fun a => f a.val)
  invFun g a := if h : P a then g.1 ⟨a, h⟩ else g.2 ⟨a, h⟩
  left_inv f := funext fun a => by dsimp only; split_ifs <;> rfl
  right_inv g := Prod.ext (funext fun ⟨a, ha⟩ => by simp [ha]) (funext fun ⟨a, ha⟩ => by simp [ha])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A product of simple modules none of which is isomorphic to `ZeroModule ι` has no submodule
isomorphic to `ZeroModule ι`. -/
private theorem isEmpty_submodule_equiv_zeroModule_of_forall_isEmpty {α : Type*}
    (F : α → Type*) [∀ a, AddCommGroup (F a)] [∀ a, Module (WordAlgebra ι) (F a)]
    [∀ a, IsSimpleModule (WordAlgebra ι) (F a)]
    (hne : ∀ a, IsEmpty (F a ≃ₗ[WordAlgebra ι] ZeroModule ι))
    (K : Submodule (WordAlgebra ι) (∀ a, F a)) :
    IsEmpty (K ≃ₗ[WordAlgebra ι] ZeroModule ι) := by
  refine ⟨fun e => ?_⟩
  let f : ZeroModule ι →ₗ[WordAlgebra ι] (∀ a, F a) := K.subtype.comp e.symm.toLinearMap
  have hf0 : ∀ x : ZeroModule ι, f x = 0 := by
    intro x
    funext a
    let g : ZeroModule ι →ₗ[WordAlgebra ι] F a := (LinearMap.proj a).comp f
    rcases LinearMap.bijective_or_eq_zero g with hbij | hzero
    · exact ((hne a).false (LinearEquiv.ofBijective g hbij).symm).elim
    · exact LinearMap.congr_fun hzero x
  let oneZ : ZeroModule ι := (1 : ℂ)
  have h1 : e.symm oneZ = 0 := Subtype.ext (hf0 oneZ)
  have h2 : oneZ = 0 := by
    have h := congrArg e h1
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at h
  exact one_ne_zero (show (1 : ℂ) = 0 from h2)

/-- **Positive-word character lemma** (blueprint `lem:asym_character`).
If two finite-dimensional `WordAlgebra ι`-modules `U` and `V` satisfy
`traceChar U p = traceChar V p` for every `p ∈ F₊` (`aug p = 0`), then there exist integers
`a, b : ℕ` and a finite-dimensional semisimple `WordAlgebra ι`-module `M` without a `ZeroModule ι`
summand such that `Semisimplification ι U ≃ M × (Fin a → ZeroModule ι)` and
`Semisimplification ι V ≃ M × (Fin b → ZeroModule ι)`. -/
theorem exists_semisimplification_equiv_prod_zeroModule
    (U : Type u) [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
    [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (WordAlgebra ι) V]
    [IsScalarTower ℂ (WordAlgebra ι) V] [FiniteDimensional ℂ V]
    (h : ∀ p : WordAlgebra ι, aug p = 0 → traceChar U p = traceChar V p) :
    ∃ (a b : ℕ) (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
      (_ : Module (WordAlgebra ι) M) (_ : IsScalarTower ℂ (WordAlgebra ι) M)
      (_ : FiniteDimensional ℂ M) (_ : IsSemisimpleModule (WordAlgebra ι) M),
      (∀ K : Submodule (WordAlgebra ι) M, IsEmpty (K ≃ₗ[WordAlgebra ι] ZeroModule ι)) ∧
      Nonempty (Semisimplification ι U ≃ₗ[WordAlgebra ι] M × (Fin a → ZeroModule ι)) ∧
      Nonempty (Semisimplification ι V ≃ₗ[WordAlgebra ι] M × (Fin b → ZeroModule ι)) := by
  classical
  let FU : Fin (chosenSeries ι U).length → Type u := fun k =>
    flagStep (chosenSeries ι U) k
  let FV : Fin (chosenSeries ι V).length → Type v := fun l =>
    flagStep (chosenSeries ι V) l
  let PU : Fin (chosenSeries ι U).length → Prop :=
    fun k => HasNonzeroLetter ι (FU k)
  let PV : Fin (chosenSeries ι V).length → Prop :=
    fun l => HasNonzeroLetter ι (FV l)
  let α := {k : Fin (chosenSeries ι U).length // PU k}
  let β := {l : Fin (chosenSeries ι V).length // PV l}
  -- Match the nontrivial composition factors of `U` with those of `V`.
  obtain ⟨τ, hτ⟩ := exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
    (M := fun k : α => FU k.val) (N := fun l : β => FV l.val) (fun k => k.property)
    (fun l => l.property) fun w hw => by
      rw [← sum_traceWord_eq_sum_hasNonzeroLetter hw, ← sum_traceWord_eq_sum_hasNonzeroLetter hw]
      exact sum_traceWord_flagStep_eq h w hw
  -- Assemble the `ZeroModule ι`-free semisimple module `M` and the two decompositions.
  let M : Type u := ∀ k : α, FU k.val
  let a := Fintype.card {k : Fin (chosenSeries ι U).length // ¬ PU k}
  let b := Fintype.card {l : Fin (chosenSeries ι V).length // ¬ PV l}
  have hUzero : ∀ k : {k : Fin (chosenSeries ι U).length // ¬ PU k},
      Nonempty (FU k.val ≃ₗ[WordAlgebra ι] ZeroModule ι) := fun k =>
    not_isEmpty_iff.1 fun h0 => k.property (isEmpty_linearEquiv_zeroModule_iff.1 h0)
  have hVzero : ∀ l : {l : Fin (chosenSeries ι V).length // ¬ PV l},
      Nonempty (FV l.val ≃ₗ[WordAlgebra ι] ZeroModule ι) := fun l =>
    not_isEmpty_iff.1 fun h0 => l.property (isEmpty_linearEquiv_zeroModule_iff.1 h0)
  let eU : Semisimplification ι U ≃ₗ[WordAlgebra ι] M × (Fin a → ZeroModule ι) :=
    (semisimplificationEquivPi U).trans
      ((piEquivProdSubtype (R := WordAlgebra ι) PU FU).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
          ((LinearEquiv.piCongrRight fun k => (hUzero k).some).trans
            (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun _ => ZeroModule ι)
              (Fintype.equivFin {k : Fin (chosenSeries ι U).length // ¬ PU k})))))
  let eVnon : (∀ l : β, FV l.val) ≃ₗ[WordAlgebra ι] M :=
    (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun l : β => FV l.val) τ).symm.trans
      (LinearEquiv.piCongrRight fun k => (hτ k).some.symm)
  let eV : Semisimplification ι V ≃ₗ[WordAlgebra ι] M × (Fin b → ZeroModule ι) :=
    (semisimplificationEquivPi V).trans
      ((piEquivProdSubtype (R := WordAlgebra ι) PV FV).trans
        (LinearEquiv.prodCongr eVnon
          ((LinearEquiv.piCongrRight fun l => (hVzero l).some).trans
            (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun _ => ZeroModule ι)
              (Fintype.equivFin {l : Fin (chosenSeries ι V).length // ¬ PV l})))))
  exact ⟨a, b, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isEmpty_submodule_equiv_zeroModule_of_forall_isEmpty (fun k : α => FU k.val)
      (fun k => isEmpty_linearEquiv_zeroModule_iff.2 k.property), ⟨eU⟩, ⟨eV⟩⟩

/-- **Positive-word character lemma (nonempty-word form)** (blueprint `lem:asym_character`).
If two finite-dimensional `WordAlgebra ι`-modules have equal word traces on every nonempty word,
then their semisimplifications agree up to copies of `ZeroModule ι`. -/
theorem exists_semisimplification_equiv_prod_zeroModule_of_traceWord_eq
    (U : Type u) [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
    [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (WordAlgebra ι) V]
    [IsScalarTower ℂ (WordAlgebra ι) V] [FiniteDimensional ℂ V]
    (h : ∀ w : List ι, w ≠ [] → traceWord U w = traceWord V w) :
    ∃ (a b : ℕ) (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
      (_ : Module (WordAlgebra ι) M) (_ : IsScalarTower ℂ (WordAlgebra ι) M)
      (_ : FiniteDimensional ℂ M) (_ : IsSemisimpleModule (WordAlgebra ι) M),
      (∀ K : Submodule (WordAlgebra ι) M, IsEmpty (K ≃ₗ[WordAlgebra ι] ZeroModule ι)) ∧
      Nonempty (Semisimplification ι U ≃ₗ[WordAlgebra ι] M × (Fin a → ZeroModule ι)) ∧
      Nonempty (Semisimplification ι V ≃ₗ[WordAlgebra ι] M × (Fin b → ZeroModule ι)) :=
  exists_semisimplification_equiv_prod_zeroModule U V fun _ hp =>
    linearMap_eq_on_ker_aug (χ₁ := traceChar U) (χ₂ := traceChar V) h hp

end PositiveWordCharacter

end WordAlgebra

namespace MPSTensor

open WordAlgebra

/-- **Positive-word character lemma for tensors** (blueprint `lem:asym_character`): if two
tensors generate equal periodic vectors at every positive length, then the semisimplifications of
their word-algebra modules agree up to copies of `ZeroModule (Fin d)`. -/
theorem exists_semisimplification_equiv_prod_zeroModule_of_sameMPV₂Pos {d D₁ D₂ : ℕ}
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} (h : MPTensor.SameMPV₂Pos A B) :
    ∃ (a b : ℕ) (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (_ : Module (WordAlgebra (Fin d)) M) (_ : IsScalarTower ℂ (WordAlgebra (Fin d)) M)
      (_ : FiniteDimensional ℂ M) (_ : IsSemisimpleModule (WordAlgebra (Fin d)) M),
      (∀ K : Submodule (WordAlgebra (Fin d)) M,
        IsEmpty (K ≃ₗ[WordAlgebra (Fin d)] ZeroModule (Fin d))) ∧
      Nonempty (Semisimplification (Fin d) A.WordModule ≃ₗ[WordAlgebra (Fin d)]
        M × (Fin a → ZeroModule (Fin d))) ∧
      Nonempty (Semisimplification (Fin d) B.WordModule ≃ₗ[WordAlgebra (Fin d)]
        M × (Fin b → ZeroModule (Fin d))) :=
  exists_semisimplification_equiv_prod_zeroModule_of_traceWord_eq A.WordModule B.WordModule
    fun w hw => by
      rw [traceWord_wordModule, traceWord_wordModule]
      exact h.trace_evalWord w hw

end MPSTensor
