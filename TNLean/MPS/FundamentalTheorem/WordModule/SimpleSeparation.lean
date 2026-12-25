/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import QICLean.Spectral.Eigenvalue.WordAlgebra

/-!
# Word traces count simple modules

Let `F = WordAlgebra α` be the word algebra and `F₊` its positive ideal, the span of the nonempty
words. A simple module `Q` on which some letter acts as a nonzero map is separated from a finite
family of simple modules not isomorphic to it by an element of `F₊` that acts as the identity on
`Q` and as zero on the family (the Jacobson density theorem and Schur's lemma; Lemma 7.5 of
`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`). The trace of that element
on a finite family of simple modules is `dim Q` times the number of members isomorphic to `Q`. So
the word traces on nonempty words determine how often every such `Q` occurs, and two families with
equal sums of word traces are matched by a bijection.

## Main results

* `WordAlgebra.exists_aug_eq_zero_of_forall_isEmpty_linearEquiv`: separation from a finite family.
* `WordAlgebra.sum_nonempty_linearEquiv_eq_zero`: in a linear relation between word traces of
  simple modules the coefficients of every isomorphism class sum to zero.
* `WordAlgebra.card_nonempty_linearEquiv_eq`: equal sums of word traces give equal multiplicities.
* `WordAlgebra.exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq`: the bijection.
-/

@[expose] public section

namespace WordAlgebra

variable {α : Type*}

variable (α) in
/-- Some letter acts on the module `M` as a nonzero map. -/
abbrev HasNonzeroLetter (M : Type*) [AddCommGroup M] [Module (WordAlgebra α) M] : Prop :=
  ∃ (i : α) (x : M), (ofWord [i] : WordAlgebra α) • x ≠ 0

/-- Separation of a finite-dimensional simple module on which some letter acts as a nonzero map
from a finite family of simple modules not isomorphic to it, by an element of the positive ideal
acting as the identity on `Q` and as zero on every member of the family. -/
theorem exists_aug_eq_zero_of_forall_isEmpty_linearEquiv {κ : Type*}
    (Q : Type*) [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra α) Q]
    [IsScalarTower ℂ (WordAlgebra α) Q] [FiniteDimensional ℂ Q] [IsSimpleModule (WordAlgebra α) Q]
    (hQ : HasNonzeroLetter α Q)
    (S : Finset κ) (T : κ → Type*) [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
    [∀ s, Module (WordAlgebra α) (T s)] [∀ s, IsScalarTower ℂ (WordAlgebra α) (T s)]
    [∀ s, FiniteDimensional ℂ (T s)]
    (hT : ∀ s ∈ S, IsSimpleModule (WordAlgebra α) (T s))
    (hne : ∀ s ∈ S, IsEmpty (Q ≃ₗ[WordAlgebra α] T s)) :
    ∃ p : WordAlgebra α, aug p = 0 ∧ (∀ q : Q, p • q = q) ∧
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

/-- Trace characters are invariant under isomorphism. -/
theorem traceChar_congr {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (WordAlgebra α) U] [IsScalarTower ℂ (WordAlgebra α) U] [AddCommGroup V] [Module ℂ V]
    [Module (WordAlgebra α) V] [IsScalarTower ℂ (WordAlgebra α) V]
    (e : U ≃ₗ[WordAlgebra α] V) (p : WordAlgebra α) : traceChar U p = traceChar V p := by
  have : Algebra.lsmul ℂ ℂ V p = (e.restrictScalars ℂ).conj (Algebra.lsmul ℂ ℂ U p) := by
    ext v
    simp [LinearEquiv.conj_apply, map_smul]
  rw [traceChar_apply, traceChar_apply, this, LinearMap.trace_conj']

section Family

variable {I J : Type*} [Fintype I] [Fintype J]
  {M : I → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
  [∀ a, Module (WordAlgebra α) (M a)] [∀ a, IsScalarTower ℂ (WordAlgebra α) (M a)]
  {N : J → Type*} [∀ b, AddCommGroup (N b)] [∀ b, Module ℂ (N b)]
  [∀ b, Module (WordAlgebra α) (N b)] [∀ b, IsScalarTower ℂ (WordAlgebra α) (N b)]

/-- On a nonempty word only the members with a nonzero letter contribute to a sum of word traces. -/
theorem sum_traceWord_eq_sum_hasNonzeroLetter [Fintype {a // HasNonzeroLetter α (M a)}]
    {w : List α} (hw : w ≠ []) :
    ∑ a, traceWord (M a) w = ∑ a : {a // HasNonzeroLetter α (M a)}, traceWord (M a.val) w := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun a => HasNonzeroLetter α (M a)) fun a _ ha => ?_]
  · exact Finset.sum_subtype _ (fun a => by simp) _
  · by_contra h
    refine ha (traceWord_eq_zero_of_forall_ofWord_smul_eq_zero (n := 1) (fun v hv x => ?_) hw)
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hv
    exact by_contra fun hx => h ⟨i, x, hx⟩

variable [∀ a, FiniteDimensional ℂ (M a)] [∀ a, IsSimpleModule (WordAlgebra α) (M a)]
  [∀ b, FiniteDimensional ℂ (N b)] [∀ b, IsSimpleModule (WordAlgebra α) (N b)]

section Multiplicity

variable (Q : Type*) [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra α) Q]
  [IsScalarTower ℂ (WordAlgebra α) Q] [FiniteDimensional ℂ Q] [IsSimpleModule (WordAlgebra α) Q]

omit [Fintype I] in
variable (M) in
/-- Some element of the positive ideal acts as the identity on `Q` and as zero on every member of
the family not isomorphic to `Q`. -/
private theorem exists_separating [Finite I] (hQ : HasNonzeroLetter α Q) :
    ∃ p : WordAlgebra α, aug p = 0 ∧ (∀ q : Q, p • q = q) ∧
      ∀ a, ¬ Nonempty (M a ≃ₗ[WordAlgebra α] Q) → ∀ v : M a, p • v = 0 := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨p, hp, hpQ, hpM⟩ := exists_aug_eq_zero_of_forall_isEmpty_linearEquiv Q hQ
    (Finset.univ.filter fun a => ¬ Nonempty (M a ≃ₗ[WordAlgebra α] Q)) M (fun _ _ => inferInstance)
    fun a ha => ⟨fun e => (Finset.mem_filter.1 ha).2 ⟨e.symm⟩⟩
  exact ⟨p, hp, hpQ, fun a ha => hpM a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)⟩

omit [∀ a, FiniteDimensional ℂ (M a)] [∀ a, IsSimpleModule (WordAlgebra α) (M a)]
  [IsSimpleModule (WordAlgebra α) Q] in
variable {Q} in
/-- The trace of a separating element counts the members isomorphic to `Q`. -/
private theorem sum_mul_traceChar_eq {p : WordAlgebra α} (hpQ : ∀ q : Q, p • q = q)
    (hpM : ∀ a, ¬ Nonempty (M a ≃ₗ[WordAlgebra α] Q) → ∀ v : M a, p • v = 0) (c : I → ℂ)
    [DecidablePred fun a => Nonempty (M a ≃ₗ[WordAlgebra α] Q)] :
    ∑ a, c a * traceChar (M a) p =
      (∑ a with Nonempty (M a ≃ₗ[WordAlgebra α] Q), c a) * Module.finrank ℂ Q := by
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [traceChar_congr ha.some, traceChar_apply,
      show Algebra.lsmul ℂ ℂ Q p = 1 from LinearMap.ext hpQ, LinearMap.trace_one]
  · rw [traceChar_apply, show Algebra.lsmul ℂ ℂ (M a) p = 0 from LinearMap.ext (hpM a ha),
      map_zero, mul_zero]

/-- **Word traces determine the weight of every isomorphism class.** If `∑_a c_a tr_{M a} w = 0`
for every nonempty word `w`, the weights of the members isomorphic to a simple module `Q` on which
some letter acts as a nonzero map sum to zero. -/
theorem sum_nonempty_linearEquiv_eq_zero {c : I → ℂ}
    (h : ∀ w : List α, w ≠ [] → ∑ a, c a * traceWord (M a) w = 0) (hQ : HasNonzeroLetter α Q)
    [DecidablePred fun a => Nonempty (M a ≃ₗ[WordAlgebra α] Q)] :
    ∑ a with Nonempty (M a ≃ₗ[WordAlgebra α] Q), c a = 0 := by
  obtain ⟨p, hp, hpQ, hpM⟩ := exists_separating M Q hQ
  have hχ : ∑ a, c a * traceChar (M a) p = 0 := by
    simpa using linearMap_eq_on_ker_aug (χ₁ := ∑ a, c a • traceChar (M a)) (χ₂ := 0)
      (fun w hw => by simpa [traceWord] using h w hw) hp
  have : Nontrivial Q := IsSimpleModule.nontrivial (WordAlgebra α) Q
  rw [sum_mul_traceChar_eq hpQ hpM] at hχ
  exact (mul_eq_zero.1 hχ).resolve_right (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

/-- **Equal word traces give equal multiplicities.** If the word traces of two finite families of
simple modules have equal sums on every nonempty word, every simple module on which some letter
acts as a nonzero map is isomorphic to equally many members of both. -/
theorem card_nonempty_linearEquiv_eq
    (h : ∀ w : List α, w ≠ [] → ∑ a, traceWord (M a) w = ∑ b, traceWord (N b) w)
    (hQ : HasNonzeroLetter α Q) :
    Nat.card {a // Nonempty (M a ≃ₗ[WordAlgebra α] Q)} =
      Nat.card {b // Nonempty (N b ≃ₗ[WordAlgebra α] Q)} := by
  classical
  obtain ⟨p, hp, hpQ, hpM⟩ := exists_separating M Q hQ
  obtain ⟨p', -, hpQ', hpN⟩ := exists_separating N Q hQ
  have hid : ∀ q : Q, (p * p') • q = q := fun q => by rw [mul_smul, hpQ', hpQ]
  have hχ : ∑ a, 1 * traceChar (M a) (p * p') = ∑ b, 1 * traceChar (N b) (p * p') := by
    simpa using linearMap_eq_on_ker_aug (χ₁ := ∑ a, traceChar (M a)) (χ₂ := ∑ b, traceChar (N b))
      (fun w hw => by simpa [traceWord] using h w hw) (aug_mul_right hp p')
  have : Nontrivial Q := IsSimpleModule.nontrivial (WordAlgebra α) Q
  rw [sum_mul_traceChar_eq hid (fun a ha v => by rw [mul_smul, hpM a ha]) fun _ => 1,
    sum_mul_traceChar_eq hid (fun b hb v => by rw [mul_smul, hpN b hb, smul_zero]) fun _ => 1] at hχ
  have key := mul_right_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne') hχ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at key
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]

end Multiplicity

/-- **Equal word traces match simple modules.** Two finite families of finite-dimensional simple
modules, on each of which some letter acts as a nonzero map, whose word traces have equal
sums on every nonempty word are related by a bijection pairing isomorphic modules. -/
theorem exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
    (hM : ∀ a, HasNonzeroLetter α (M a)) (hN : ∀ b, HasNonzeroLetter α (N b))
    (h : ∀ w : List α, w ≠ [] → ∑ a, traceWord (M a) w = ∑ b, traceWord (N b) w) :
    ∃ e : I ≃ J, ∀ a, Nonempty (M a ≃ₗ[WordAlgebra α] N (e a)) := by
  classical
  -- every `N b` is isomorphic to some `M (m b)`
  have hNM (b) : ∃ a, Nonempty (M a ≃ₗ[WordAlgebra α] N b) := by
    have : Nonempty {b' // Nonempty (N b' ≃ₗ[WordAlgebra α] N b)} := ⟨b, ⟨.refl _ _⟩⟩
    have hpos := card_nonempty_linearEquiv_eq (N b) h (hN b) ▸ Nat.card_pos (α := {b' // Nonempty
      (N b' ≃ₗ[WordAlgebra α] N b)})
    exact (Nat.card_pos_iff.1 hpos).1.elim fun a => ⟨a.val, a.property⟩
  choose m hm using hNM
  let r : Setoid I := ⟨fun a a' => Nonempty (M a ≃ₗ[WordAlgebra α] M a'),
    fun _ => ⟨.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
  let f : I → Quotient r := Quotient.mk r
  let g : J → Quotient r := fun b => f (m b)
  have hf (a a₀) : f a = f a₀ ↔ Nonempty (M a ≃ₗ[WordAlgebra α] M a₀) := Quotient.eq (r := r)
  have hg (b a₀) : g b = f a₀ ↔ Nonempty (N b ≃ₗ[WordAlgebra α] M a₀) :=
    (hf _ _).trans ⟨fun ⟨e⟩ => ⟨(hm b).some.symm.trans e⟩, fun ⟨e⟩ => ⟨(hm b).some.trans e⟩⟩
  have hcard (q) : Nat.card {a // f a = q} = Nat.card {b // g b = q} := by
    obtain ⟨a₀, rfl⟩ := Quotient.exists_rep q
    change Nat.card {a // f a = f a₀} = Nat.card {b // g b = f a₀}
    simpa only [hf, hg] using card_nonempty_linearEquiv_eq (M a₀) h (hM a₀)
  let E (q) : {a // f a = q} ≃ {b // g b = q} := (Finite.card_eq.1 (hcard q)).some
  let e : I ≃ J := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => ⟨((hg _ a).1 (E (f a) ⟨a, rfl⟩).property).some.symm⟩⟩

end Family

end WordAlgebra
