/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.FiniteLength
import QICLean.Algebra.Module.Subquotient
import QICLean.Spectral.Eigenvalue.WordAlgebra
import TNLean.MPS.FundamentalTheorem.WordModule.WordModule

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

The proof avoids a matrix-level Artin–Wedderburn reduction: it lifts simple-module separation by
elements of `F₊` from tensor modules to arbitrary finite families of finite-dimensional simple
`F`-modules, evaluates the trace character on a positive-ideal separator for each nontrivial simple
module `Q`, and matches the nontrivial composition factors via Jordan–Hölder uniqueness of the
semisimplification.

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
* `WordAlgebra.exists_aug_eq_zero_of_forall_isEmpty_linearEquiv`: separation of a simple module
  with nontrivial generator action from any finite family of non-isomorphic simple modules by an
  element of `F₊`.
* `WordAlgebra.exists_compositionSeries`, `WordAlgebra.nonempty_linearEquiv_semisimplification`,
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

universe u v w

namespace WordAlgebra

section ZeroModule

variable {ι : Type*}

/-- The one-dimensional `WordAlgebra ι`-module on which every generator acts as zero, realized as
`ℂ` with `WordAlgebra ι` acting through the augmentation `WordAlgebra.aug`. -/
structure ZeroModule (ι : Type*) where
  /-- The underlying complex scalar. -/
  val : ℂ

instance : AddCommGroup (ZeroModule ι) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ZeroModule.mk (add_assoc a b c)
  zero_add := fun ⟨a⟩ => congrArg ZeroModule.mk (zero_add a)
  add_zero := fun ⟨a⟩ => congrArg ZeroModule.mk (add_zero a)
  nsmul_zero := fun ⟨a⟩ => congrArg ZeroModule.mk (zero_nsmul a)
  nsmul_succ := fun n ⟨a⟩ => congrArg ZeroModule.mk (succ_nsmul a n)
  zsmul_zero' := fun ⟨a⟩ => congrArg ZeroModule.mk (zero_zsmul a)
  zsmul_succ' := fun n ⟨a⟩ => congrArg ZeroModule.mk (by
    change ((n + 1 : ℕ) : ℤ) • a = (n : ℤ) • a + a
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' := fun n ⟨a⟩ => congrArg ZeroModule.mk (by
    change (Int.negSucc n) • a = -(((n + 1 : ℕ) : ℤ) • a)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel := fun ⟨a⟩ => congrArg ZeroModule.mk (neg_add_cancel a)
  add_comm := fun ⟨a⟩ ⟨b⟩ => congrArg ZeroModule.mk (add_comm a b)
  sub_eq_add_neg := fun ⟨a⟩ ⟨b⟩ => congrArg ZeroModule.mk (sub_eq_add_neg a b)

instance : Module ℂ (ZeroModule ι) where
  smul c x := ⟨c * x.val⟩
  one_smul := fun ⟨a⟩ => congrArg ZeroModule.mk (one_mul a)
  mul_smul := fun c d ⟨a⟩ => congrArg ZeroModule.mk (mul_assoc c d a)
  smul_zero := fun c => congrArg ZeroModule.mk (mul_zero c)
  smul_add := fun c ⟨a⟩ ⟨b⟩ => congrArg ZeroModule.mk (mul_add c a b)
  add_smul := fun c d ⟨a⟩ => congrArg ZeroModule.mk (add_mul c d a)
  zero_smul := fun ⟨a⟩ => congrArg ZeroModule.mk (zero_mul a)

noncomputable instance : Module (WordAlgebra ι) (ZeroModule ι) where
  smul p x := ⟨aug p * x.val⟩
  one_smul := fun ⟨a⟩ => congrArg ZeroModule.mk (by rw [map_one, one_mul])
  mul_smul := fun p q ⟨a⟩ => congrArg ZeroModule.mk (by
    change aug (p * q) * a = aug p * (aug q * a)
    rw [map_mul, mul_assoc])
  smul_zero := fun p => congrArg ZeroModule.mk (mul_zero _)
  smul_add := fun p ⟨a⟩ ⟨b⟩ => congrArg ZeroModule.mk (mul_add _ a b)
  add_smul := fun p q ⟨a⟩ => congrArg ZeroModule.mk (by
    change aug (p + q) * a = aug p * a + aug q * a
    rw [map_add, add_mul])
  zero_smul := fun ⟨a⟩ => congrArg ZeroModule.mk (by rw [map_zero, zero_mul])

instance : IsScalarTower ℂ (WordAlgebra ι) (ZeroModule ι) where
  smul_assoc := fun c p ⟨a⟩ => congrArg ZeroModule.mk (by
    change aug (c • p) * a = c * (aug p * a)
    rw [map_smul, smul_eq_mul, mul_assoc])

/-- The `ℂ`-linear identification of `ZeroModule ι` with `ℂ`. -/
private def zeroModuleEquivℂ : ZeroModule ι ≃ₗ[ℂ] ℂ where
  toFun := ZeroModule.val
  invFun := ZeroModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (ZeroModule ι) :=
  (zeroModuleEquivℂ (ι := ι)).symm.finiteDimensional

instance : IsSimpleModule (WordAlgebra ι) (ZeroModule ι) := by
  have hfin : Module.finrank ℂ (ZeroModule ι) = 1 := by
    rw [(zeroModuleEquivℂ (ι := ι)).finrank_eq, Module.finrank_self]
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
  cases x
  change ZeroModule.mk (aug (ofWord [i]) * _) = ZeroModule.mk 0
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
      rw [finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero h0,
        (zeroModuleEquivℂ (ι := ι)).finrank_eq, Module.finrank_self]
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

section Separation

variable {ι : Type*}

/-- Separation of a finite-dimensional simple `WordAlgebra ι`-module with nontrivial generator
action from any finite family of non-isomorphic finite-dimensional simple modules, by an element
of the positive ideal `F₊` (`aug p = 0`) acting as the identity on `Q` and as zero on every
member of the family (blueprint `thm:asym_separation`). -/
theorem exists_aug_eq_zero_of_forall_isEmpty_linearEquiv {κ : Type*}
    (Q : Type*) [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra ι) Q]
    [IsScalarTower ℂ (WordAlgebra ι) Q] [FiniteDimensional ℂ Q] [IsSimpleModule (WordAlgebra ι) Q]
    (hQ : ∃ (i : ι) (q : Q), (ofWord [i] : WordAlgebra ι) • q ≠ 0)
    (S : Finset κ) (T : κ → Type*) [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
    [∀ s, Module (WordAlgebra ι) (T s)] [∀ s, IsScalarTower ℂ (WordAlgebra ι) (T s)]
    [∀ s, FiniteDimensional ℂ (T s)]
    (hT : ∀ s ∈ S, IsSimpleModule (WordAlgebra ι) (T s))
    (hne : ∀ s ∈ S, IsEmpty (Q ≃ₗ[WordAlgebra ι] T s)) :
    ∃ p : WordAlgebra ι, aug p = 0 ∧ (∀ q : Q, p • q = q) ∧
      ∀ s ∈ S, ∀ v : T s, p • v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hu'⟩ := exists_aug_eq_zero_smul_eq_self Q hQ
    exact ⟨u, hu, hu', fun s hs => (Finset.notMem_empty s hs).elim⟩
  | insert t S ht ih =>
    obtain ⟨p₁, hp₁, hp₁Q, hp₁S⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      (fun s hs => hne s (Finset.mem_insert_of_mem hs))
    have := hT t (Finset.mem_insert_self t S)
    obtain ⟨p₂, hp₂, hp₂Q, hp₂T⟩ := exists_aug_eq_zero_smul_eq_self_smul_eq_zero Q (T t) hQ
      (hne t (Finset.mem_insert_self t S))
    refine ⟨p₂ * p₁, aug_mul_right hp₂ p₁, fun q => by rw [mul_smul, hp₁Q, hp₂Q], ?_⟩
    intro s hs v
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [mul_smul, hp₂T]
    · rw [mul_smul, hp₁S s hs, smul_zero]

end Separation

section Semisimplification

variable {ι : Type*}

/-- Every step of a composition series of submodules is a simple module. -/
private theorem isSimpleModule_subquot {U : Type*} [AddCommGroup U] [Module (WordAlgebra ι) U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (k : Fin s.length) :
    IsSimpleModule (WordAlgebra ι) (Submodule.subquot (s k.castSucc) (s k.succ)) :=
  (covBy_iff_quot_is_simple (s.lt_succ k).le).1 (s.step k)

/-- Every subquotient of a finite-dimensional `WordAlgebra ι`-module is finite-dimensional over
`ℂ`. -/
private theorem finiteDimensional_subquot {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (A B : Submodule (WordAlgebra ι) U) :
    FiniteDimensional ℂ (Submodule.subquot A B) := by
  have : FiniteDimensional ℂ B :=
    Module.Finite.of_injective (B.subtype.restrictScalars ℂ) B.subtype_injective
  exact LinearEquiv.finiteDimensional
    (Submodule.Quotient.restrictScalarsEquiv ℂ (A.comap B.subtype))

/-- View a composition series from `⊥` to `⊤` as a `CoveringMatching.CoveringChain`. -/
private def toCoveringChain {U : Type*} [AddCommGroup U] [Module (WordAlgebra ι) U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    CoveringMatching.CoveringChain (Submodule (WordAlgebra ι) U) s.length where
  toFun := s
  toFun_zero := h0
  toFun_last := h1
  covBy := s.step

/-- Trace characters are invariant under isomorphism of word-algebra modules. -/
private theorem traceChar_congr {U : Type u} {V : Type v} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [AddCommGroup V] [Module ℂ V]
    [Module (WordAlgebra ι) V] [IsScalarTower ℂ (WordAlgebra ι) V]
    (e : U ≃ₗ[WordAlgebra ι] V) (p : WordAlgebra ι) :
    traceChar U p = traceChar V p := by
  have : Algebra.lsmul ℂ ℂ V p = (e.restrictScalars ℂ).conj (Algebra.lsmul ℂ ℂ U p) := by
    ext v
    simp [LinearEquiv.conj_apply, map_smul]
  rw [traceChar_apply, traceChar_apply, this, LinearMap.trace_conj']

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
      ∑ k : Fin s.length, traceChar (Submodule.subquot (s k.castSucc) (s k.succ)) p := by
  have h : (traceChar (ι := ι) U) =
      ∑ k : Fin s.length, traceChar (ι := ι) (Submodule.subquot (s k.castSucc) (s k.succ)) := by
    refine LinearMap.ext fun q => ?_
    induction q using MonoidAlgebra.induction_on with
    | of g =>
      rw [LinearMap.sum_apply]
      change traceWord (ι := ι) U (FreeMonoid.toList g) =
        ∑ k : Fin s.length,
          traceWord (ι := ι) (Submodule.subquot (s k.castSucc) (s k.succ)) (FreeMonoid.toList g)
      rw [← traceWord_eq_sum_subquot s.toFun h0 s.strictMono.monotone]
      have hlast : s.toFun (Fin.last s.length) = ⊤ := h1
      rw [hlast]
      exact traceWord_congr Submodule.topEquiv.symm _
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | smul c f hf => rw [map_smul, map_smul, hf]
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun h p

/-- Every finite-dimensional `WordAlgebra ι`-module over `ℂ` admits a composition series from `⊥`
to `⊤`. -/
theorem exists_compositionSeries (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    ∃ s : CompositionSeries (Submodule (WordAlgebra ι) U), s.head = ⊥ ∧ s.last = ⊤ := by
  have : IsNoetherian (WordAlgebra ι) U := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian (WordAlgebra ι) U := isArtinian_of_tower ℂ inferInstance
  exact exists_compositionSeries_of_isNoetherian_isArtinian _ _

/-- A chosen composition series from `⊥` to `⊤` for a finite-dimensional `WordAlgebra ι`-module. -/
private noncomputable def chosenSeries (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    CompositionSeries (Submodule (WordAlgebra ι) U) :=
  Classical.choose (exists_compositionSeries (ι := ι) U)

private lemma chosenSeries_head (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    (chosenSeries ι U).head = ⊥ :=
  (Classical.choose_spec (exists_compositionSeries (ι := ι) U)).1

private lemma chosenSeries_last (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    (chosenSeries ι U).last = ⊤ :=
  (Classical.choose_spec (exists_compositionSeries (ι := ι) U)).2

/-- The semisimplification `U^{\mathrm{ss}}` of a finite-dimensional `WordAlgebra ι`-module `U`,
formed as the direct sum of the simple composition factors of a chosen composition series. Up to
`WordAlgebra ι`-linear equivalence it does not depend on the choice of series
(`WordAlgebra.nonempty_linearEquiv_semisimplification`). -/
noncomputable def Semisimplification (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U] :
    Type _ :=
  ∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)

section SemisimplificationInstances

variable (U : Type*) [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
  [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]

noncomputable instance : AddCommGroup (Semisimplification ι U) :=
  inferInstanceAs <| AddCommGroup (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

noncomputable instance : Module ℂ (Semisimplification ι U) :=
  inferInstanceAs <| Module ℂ (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

noncomputable instance : Module (WordAlgebra ι) (Semisimplification ι U) :=
  inferInstanceAs <| Module (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

instance : IsScalarTower ℂ (WordAlgebra ι) (Semisimplification ι U) :=
  inferInstanceAs <| IsScalarTower ℂ (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

instance : FiniteDimensional ℂ (Semisimplification ι U) := by
  have : ∀ k : Fin (chosenSeries ι U).length,
      FiniteDimensional ℂ
        (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
    fun k => finiteDimensional_subquot _ _
  exact inferInstanceAs <| FiniteDimensional ℂ (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

instance : IsSemisimpleModule (WordAlgebra ι) (Semisimplification ι U) := by
  have : ∀ k : Fin (chosenSeries ι U).length,
      IsSimpleModule (WordAlgebra ι)
        (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
    fun k => isSimpleModule_subquot (chosenSeries ι U) k
  exact inferInstanceAs <| IsSemisimpleModule (WordAlgebra ι) (∀ k : Fin (chosenSeries ι U).length,
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))

/-- Identification of `Semisimplification ι U` with the underlying product of factors. -/
private noncomputable def semisimplificationEquivPi :
    Semisimplification ι U ≃ₗ[WordAlgebra ι]
      (∀ k : Fin (chosenSeries ι U).length,
        Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
  LinearEquiv.refl (WordAlgebra ι) _

end SemisimplificationInstances

/-- Jordan–Hölder uniqueness of the semisimplification: for any composition series `s` of `U` from
`⊥` to `⊤`, the direct sum of its composition factors is isomorphic to `Semisimplification ι U`. -/
theorem nonempty_linearEquiv_semisimplification {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    Nonempty ((∀ k : Fin s.length, Submodule.subquot (s k.castSucc) (s k.succ)) ≃ₗ[WordAlgebra ι]
      Semisimplification ι U) := by
  let c := toCoveringChain s h0 h1
  let c₀ := toCoveringChain (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U)
  let e : Fin s.length ≃ Fin (chosenSeries ι U).length := c.jumpEquiv c₀
  have he := c.nonempty_subquotEquiv_jumpEquiv c₀
  exact ⟨((LinearEquiv.piCongrRight fun k => (he k).some).trans
    (LinearEquiv.piCongrLeft (WordAlgebra ι)
      (fun l => Submodule.subquot ((chosenSeries ι U) l.castSucc) ((chosenSeries ι U) l.succ))
      e)).trans (semisimplificationEquivPi U).symm⟩

/-- The trace character of the semisimplification `U^{\mathrm{ss}}` agrees with the trace character
of `U` on every element of the word algebra. -/
theorem traceChar_semisimplification (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (p : WordAlgebra ι) :
    traceChar (Semisimplification ι U) p = traceChar U p := by
  have : ∀ k : Fin (chosenSeries ι U).length,
      FiniteDimensional ℂ
        (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
    fun k => finiteDimensional_subquot _ _
  rw [traceChar_congr (semisimplificationEquivPi U) p, traceChar_pi,
    ← traceChar_eq_sum_subquot (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U) p]

/-- The multiplicity of a `WordAlgebra ι`-module `Q` among the composition factors of a
finite-dimensional module `U` (independent of the choice of composition series by
`WordAlgebra.card_subquot_equiv_eq_compositionMultiplicity`). -/
noncomputable def compositionMultiplicity (ι : Type*) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (Q : Type*) [AddCommGroup Q] [Module (WordAlgebra ι) Q] : ℕ :=
  Nat.card {k : Fin (chosenSeries ι U).length //
    Nonempty (Submodule.subquot
      ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ) ≃ₗ[WordAlgebra ι] Q)}

/-- Jordan–Hölder invariance of composition multiplicities: every composition series of `U` from
`⊥` to `⊤` has `compositionMultiplicity ι U Q` factors isomorphic to `Q`. -/
theorem card_subquot_equiv_eq_compositionMultiplicity {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra ι) U] [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    (s : CompositionSeries (Submodule (WordAlgebra ι) U)) (h0 : s.head = ⊥) (h1 : s.last = ⊤)
    (Q : Type*) [AddCommGroup Q] [Module (WordAlgebra ι) Q] :
    Nat.card {k : Fin s.length //
        Nonempty (Submodule.subquot (s k.castSucc) (s k.succ) ≃ₗ[WordAlgebra ι] Q)} =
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

/-- Evaluating the trace character of `U` on an element `p` acting as the identity on `Q` and as
zero on every composition factor of `U` not isomorphic to `Q` yields
`(compositionMultiplicity ι U Q) * finrank ℂ Q`. -/
private theorem traceChar_eq_compositionMultiplicity_mul_finrank
    {U : Type u} [AddCommGroup U] [Module ℂ U] [Module (WordAlgebra ι) U]
    [IsScalarTower ℂ (WordAlgebra ι) U] [FiniteDimensional ℂ U]
    {Q : Type w} [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra ι) Q]
    [IsScalarTower ℂ (WordAlgebra ι) Q] [FiniteDimensional ℂ Q]
    {p : WordAlgebra ι} (hpQ : ∀ q : Q, p • q = q)
    (hpNe : ∀ k : Fin (chosenSeries ι U).length,
      IsEmpty (Q ≃ₗ[WordAlgebra ι]
        Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) →
      ∀ x : Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ),
        p • x = 0) :
    traceChar U p = (compositionMultiplicity ι U Q : ℂ) * (Module.finrank ℂ Q : ℂ) := by
  classical
  have hQtr : traceChar Q p = (Module.finrank ℂ Q : ℂ) := by
    have hid : Algebra.lsmul ℂ ℂ Q p = LinearMap.id := LinearMap.ext fun q => hpQ q
    rw [traceChar_apply, hid, LinearMap.trace_id]
  rw [traceChar_eq_sum_subquot (chosenSeries ι U) (chosenSeries_head U) (chosenSeries_last U) p]
  have hterm : ∀ k : Fin (chosenSeries ι U).length,
      traceChar
          (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) p =
        if Nonempty (Submodule.subquot ((chosenSeries ι U) k.castSucc)
            ((chosenSeries ι U) k.succ) ≃ₗ[WordAlgebra ι] Q) then
          (Module.finrank ℂ Q : ℂ)
        else 0 := by
    intro k
    split_ifs with hk
    · rw [traceChar_congr hk.some p, hQtr]
    · have hne : IsEmpty (Q ≃ₗ[WordAlgebra ι]
          Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
        ⟨fun e => hk ⟨e.symm⟩⟩
      have hzero : Algebra.lsmul ℂ ℂ
          (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) p = 0 :=
        LinearMap.ext fun x => hpNe k hne x
      rw [traceChar_apply, hzero, map_zero]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [compositionMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]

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
    compositionMultiplicity ι U Q = compositionMultiplicity ι V Q := by
  classical
  have : ∀ k : Fin (chosenSeries ι U).length,
      FiniteDimensional ℂ
        (Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)) :=
    fun k => finiteDimensional_subquot _ _
  have : ∀ l : Fin (chosenSeries ι V).length,
      FiniteDimensional ℂ
        (Submodule.subquot ((chosenSeries ι V) l.castSucc) ((chosenSeries ι V) l.succ)) :=
    fun l => finiteDimensional_subquot _ _
  have hQgen := isEmpty_linearEquiv_zeroModule_iff.1 hQ
  let SU : Finset (Fin (chosenSeries ι U).length) := Finset.univ.filter fun k =>
    IsEmpty (Q ≃ₗ[WordAlgebra ι]
      Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))
  let SV : Finset (Fin (chosenSeries ι V).length) := Finset.univ.filter fun l =>
    IsEmpty (Q ≃ₗ[WordAlgebra ι]
      Submodule.subquot ((chosenSeries ι V) l.castSucc) ((chosenSeries ι V) l.succ))
  obtain ⟨p₁, hp₁, hp₁Q, hp₁S⟩ := exists_aug_eq_zero_of_forall_isEmpty_linearEquiv Q hQgen SU
    (fun k => Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ))
    (fun k _ => isSimpleModule_subquot (chosenSeries ι U) k)
    (fun k hk => (Finset.mem_filter.1 hk).2)
  obtain ⟨p₂, hp₂, hp₂Q, hp₂S⟩ := exists_aug_eq_zero_of_forall_isEmpty_linearEquiv Q hQgen SV
    (fun l => Submodule.subquot ((chosenSeries ι V) l.castSucc) ((chosenSeries ι V) l.succ))
    (fun l _ => isSimpleModule_subquot (chosenSeries ι V) l)
    (fun l hl => (Finset.mem_filter.1 hl).2)
  have hpQ : ∀ q : Q, (p₂ * p₁) • q = q := fun q => by rw [mul_smul, hp₁Q, hp₂Q]
  have htrU := traceChar_eq_compositionMultiplicity_mul_finrank (U := U) (Q := Q) hpQ
    (fun k hk x => by
      rw [mul_smul, hp₁S k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) x, smul_zero])
  have htrV := traceChar_eq_compositionMultiplicity_mul_finrank (U := V) (Q := Q) hpQ
    (fun l hl x => by
      rw [mul_smul, hp₂S l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩) (p₁ • x)])
  have heq : (compositionMultiplicity ι U Q : ℂ) * (Module.finrank ℂ Q : ℂ) =
      (compositionMultiplicity ι V Q : ℂ) * (Module.finrank ℂ Q : ℂ) := by
    rw [← htrU, ← htrV, h (p₂ * p₁) (aug_mul_right hp₂ p₁)]
  have : Nontrivial Q := IsSimpleModule.nontrivial (WordAlgebra ι) Q
  have hdim : (Module.finrank ℂ Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  exact_mod_cast mul_right_cancel₀ hdim heq

/-- Split a dependent product over an index type according to a decidable predicate. -/
private noncomputable def piEquivProdSubtype {R α : Type*} [Ring R] (P : α → Prop)
    [DecidablePred P] (F : α → Type*) [∀ a, AddCommGroup (F a)] [∀ a, Module R (F a)] :
    (∀ a, F a) ≃ₗ[R] (∀ a : {x // P x}, F a.1) × (∀ a : {x // ¬ P x}, F a.1) where
  toFun f := (fun a => f a.1, fun a => f a.1)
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
  have h1 : e.symm ⟨1⟩ = 0 := Subtype.ext (hf0 ⟨1⟩)
  have h2 : (⟨1⟩ : ZeroModule ι) = 0 := by
    have := congrArg e h1
    simpa using this
  exact one_ne_zero (congrArg ZeroModule.val h2)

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
    Submodule.subquot ((chosenSeries ι U) k.castSucc) ((chosenSeries ι U) k.succ)
  let FV : Fin (chosenSeries ι V).length → Type v := fun l =>
    Submodule.subquot ((chosenSeries ι V) l.castSucc) ((chosenSeries ι V) l.succ)
  have : ∀ k, FiniteDimensional ℂ (FU k) := fun k => finiteDimensional_subquot _ _
  have : ∀ l, FiniteDimensional ℂ (FV l) := fun l => finiteDimensional_subquot _ _
  have : ∀ k, IsSimpleModule (WordAlgebra ι) (FU k) := fun k =>
    isSimpleModule_subquot (chosenSeries ι U) k
  have : ∀ l, IsSimpleModule (WordAlgebra ι) (FV l) := fun l =>
    isSimpleModule_subquot (chosenSeries ι V) l
  let PU : Fin (chosenSeries ι U).length → Prop :=
    fun k => IsEmpty (FU k ≃ₗ[WordAlgebra ι] ZeroModule ι)
  let PV : Fin (chosenSeries ι V).length → Prop :=
    fun l => IsEmpty (FV l ≃ₗ[WordAlgebra ι] ZeroModule ι)
  let α := {k : Fin (chosenSeries ι U).length // PU k}
  let β := {l : Fin (chosenSeries ι V).length // PV l}
  -- Group nontrivial composition factors of `U` by isomorphism class and match each fiber with `V`.
  let r : Setoid α :=
    ⟨fun k₁ k₂ => Nonempty (FU k₁.1 ≃ₗ[WordAlgebra ι] FU k₂.1),
      ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩⟩
  let Qt := Quotient r
  let : Fintype Qt := Fintype.ofFinite Qt
  have hmatchV : ∀ l : β, ∃ k : α, Nonempty (FU k.1 ≃ₗ[WordAlgebra ι] FV l.1) := by
    intro l
    have hposV : 0 < compositionMultiplicity ι V (FV l.1) := by
      rw [compositionMultiplicity, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
      exact ⟨⟨l.1, ⟨LinearEquiv.refl _ _⟩⟩⟩
    have hposU : 0 < compositionMultiplicity ι U (FV l.1) := by
      rwa [compositionMultiplicity_eq_of_traceChar_eq_on_ker_aug h (FV l.1) l.2]
    rw [compositionMultiplicity, Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hposU
    obtain ⟨⟨k, ⟨e⟩⟩⟩ := hposU
    exact ⟨⟨k, ⟨fun ez => l.2.false (e.symm.trans ez)⟩⟩, ⟨e⟩⟩
  let f : α → Qt := Quotient.mk r
  let g : β → Qt := fun l => Quotient.mk r (Classical.choose (hmatchV l))
  have hg_spec : ∀ l : β,
      Nonempty (FU (Classical.choose (hmatchV l)).1 ≃ₗ[WordAlgebra ι] FV l.1) :=
    fun l => Classical.choose_spec (hmatchV l)
  have hfiber : ∀ q : Qt,
      Fintype.card {k : α // f k = q} = Fintype.card {l : β // g l = q} := by
    intro q
    let k₀ : α := q.out
    have hk₀ : Quotient.mk r k₀ = q := Quotient.out_eq q
    have hUeq : Fintype.card {k : α // f k = q} = compositionMultiplicity ι U (FU k₀.1) := by
      rw [compositionMultiplicity, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun ⟨k, hk⟩ => ⟨k.1, Quotient.exact (hk.trans hk₀.symm)⟩
          invFun := fun ⟨k, hk⟩ =>
            ⟨⟨k, ⟨fun ez => k₀.2.false (hk.some.symm.trans ez)⟩⟩,
              (Quotient.sound hk).trans hk₀⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hVeq : Fintype.card {l : β // g l = q} = compositionMultiplicity ι V (FU k₀.1) := by
      rw [compositionMultiplicity, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun ⟨l, hl⟩ =>
            ⟨l.1, ⟨(hg_spec l).some.symm.trans (Quotient.exact (hl.trans hk₀.symm)).some⟩⟩
          invFun := fun ⟨l, hl⟩ =>
            let l' : β := ⟨l, ⟨fun ez => k₀.2.false (hl.some.symm.trans ez)⟩⟩
            ⟨l', (Quotient.sound (s := r) ⟨(hg_spec l').some.trans hl.some⟩).trans hk₀⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hUeq, hVeq]
    exact compositionMultiplicity_eq_of_traceChar_eq_on_ker_aug h (FU k₀.1) k₀.2
  let E : ∀ q : Qt, {k : α // f k = q} ≃ {l : β // g l = q} :=
    fun q => Fintype.equivOfCardEq (hfiber q)
  let τ : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  have hτ : ∀ k : α, Nonempty (FU k.1 ≃ₗ[WordAlgebra ι] FV (τ k).1) := by
    intro k
    have hq : g (τ k) = f k := (E (f k) ⟨k, rfl⟩).2
    have h1 : Nonempty (FU (Classical.choose (hmatchV (τ k))).1 ≃ₗ[WordAlgebra ι] FU k.1) :=
      Quotient.exact hq
    exact ⟨h1.some.symm.trans (hg_spec (τ k)).some⟩
  -- Assemble the `ZeroModule ι`-free semisimple module `M` and the two decompositions.
  let M : Type u := ∀ k : α, FU k.1
  let a := Fintype.card {k : Fin (chosenSeries ι U).length // ¬ PU k}
  let b := Fintype.card {l : Fin (chosenSeries ι V).length // ¬ PV l}
  have hUzero : ∀ k : {k : Fin (chosenSeries ι U).length // ¬ PU k},
      Nonempty (FU k.1 ≃ₗ[WordAlgebra ι] ZeroModule ι) := fun k => not_isEmpty_iff.1 k.2
  have hVzero : ∀ l : {l : Fin (chosenSeries ι V).length // ¬ PV l},
      Nonempty (FV l.1 ≃ₗ[WordAlgebra ι] ZeroModule ι) := fun l => not_isEmpty_iff.1 l.2
  let eU : Semisimplification ι U ≃ₗ[WordAlgebra ι] M × (Fin a → ZeroModule ι) :=
    (semisimplificationEquivPi U).trans
      ((piEquivProdSubtype (R := WordAlgebra ι) PU FU).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
          ((LinearEquiv.piCongrRight fun k => (hUzero k).some).trans
            (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun _ => ZeroModule ι)
              (Fintype.equivFin {k : Fin (chosenSeries ι U).length // ¬ PU k})))))
  let eVnon : (∀ l : β, FV l.1) ≃ₗ[WordAlgebra ι] M :=
    (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun l : β => FV l.1) τ).symm.trans
      (LinearEquiv.piCongrRight fun k => (hτ k).some.symm)
  let eV : Semisimplification ι V ≃ₗ[WordAlgebra ι] M × (Fin b → ZeroModule ι) :=
    (semisimplificationEquivPi V).trans
      ((piEquivProdSubtype (R := WordAlgebra ι) PV FV).trans
        (LinearEquiv.prodCongr eVnon
          ((LinearEquiv.piCongrRight fun l => (hVzero l).some).trans
            (LinearEquiv.piCongrLeft (WordAlgebra ι) (fun _ => ZeroModule ι)
              (Fintype.equivFin {l : Fin (chosenSeries ι V).length // ¬ PV l})))))
  exact ⟨a, b, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isEmpty_submodule_equiv_zeroModule_of_forall_isEmpty (fun k : α => FU k.1)
      (fun k => k.2), ⟨eU⟩, ⟨eV⟩⟩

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
