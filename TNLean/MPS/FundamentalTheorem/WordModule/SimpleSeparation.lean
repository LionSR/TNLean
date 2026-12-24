/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import QICLean.Spectral.Eigenvalue.WordAlgebra
public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import QICLean.Spectral.Eigenvalue.ConstantTracePowers

/-!
# Separating simple word-algebra modules

For the multi-block asymmetric compression theorem
(`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.4–7.5) one needs to
tell a simple module `Q` apart from a finite family of simple modules not isomorphic to it, by an
element of the positive ideal `F₊` that acts as the identity on `Q` and as zero on the family.
This is the finite-dimensional content of the Jacobson density theorem combined with Schur's
lemma, and it replaces the Artin–Wedderburn bookkeeping of Lemma 7.5 in the note.

## Main results

* `WordAlgebra.exists_smul_eq_of_isSimpleModule`: Burnside's theorem at module level: every
  `ℂ`-linear endomorphism of a finite-dimensional simple module is the action of some element.
* `WordAlgebra.exists_aug_eq_zero_smul_eq_self`: on a simple module with a nonzero generator
  action, some element of `F₊` acts as the identity.
* `WordAlgebra.exists_aug_eq_zero_smul_eq_self_smul_eq_zero`: two non-isomorphic simple modules
  are separated by an element of `F₊`.
* `MPSTensor.exists_aug_eq_zero_of_forall_isEmpty_linearEquiv`: separation from a finite family
  of tensor modules.
* `TNLean.MPS.FundamentalTheorem.traceChar_eq_sum_of_traceWord_eq`,
  `MPSTensor.exists_linearEquiv_wordModule_of_isSimpleModule_quotient`: identifying a simple
  quotient with a target block.
-/

@[expose] public section

section SimpleSeparation

namespace MPSTensor

open WordAlgebra

variable {d : ℕ} {ι : Type*}

/-- Separation of a simple module from a finite family of non-isomorphic tensor modules: an
element of the positive ideal acting as the identity on `Q` and as zero on every member. -/
theorem exists_aug_eq_zero_of_forall_isEmpty_linearEquiv
    (Q : Type*) [AddCommGroup Q] [Module ℂ Q] [Module (WordAlgebra (Fin d)) Q]
    [IsScalarTower ℂ (WordAlgebra (Fin d)) Q] [FiniteDimensional ℂ Q]
    [IsSimpleModule (WordAlgebra (Fin d)) Q]
    (hQ : ∃ (i : Fin d) (q : Q), (ofWord [i] : WordAlgebra (Fin d)) • q ≠ 0)
    (S : Finset ι) {D : ι → ℕ} (C : ∀ s, MPSTensor d (D s))
    (hC : ∀ s ∈ S, IsSimpleModule (WordAlgebra (Fin d)) (C s).WordModule)
    (hne : ∀ s ∈ S, IsEmpty (Q ≃ₗ[WordAlgebra (Fin d)] (C s).WordModule)) :
    ∃ p : WordAlgebra (Fin d), aug p = 0 ∧ (∀ q : Q, p • q = q) ∧
      ∀ s ∈ S, ∀ v : (C s).WordModule, p • v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hu'⟩ := exists_aug_eq_zero_smul_eq_self Q hQ
    exact ⟨u, hu, hu', fun s hs => (Finset.notMem_empty s hs).elim⟩
  | insert t S ht ih =>
    obtain ⟨p₁, hp₁, hp₁Q, hp₁S⟩ := ih (fun s hs => hC s (Finset.mem_insert_of_mem hs))
      (fun s hs => hne s (Finset.mem_insert_of_mem hs))
    have := hC t (Finset.mem_insert_self t S)
    obtain ⟨p₂, hp₂, hp₂Q, hp₂T⟩ :=
      exists_aug_eq_zero_smul_eq_self_smul_eq_zero Q (C t).WordModule hQ
        (hne t (Finset.mem_insert_self t S))
    refine ⟨p₂ * p₁, aug_mul_right hp₂ p₁, fun q => by rw [mul_smul, hp₁Q, hp₂Q], ?_⟩
    intro s hs v
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [mul_smul, hp₂T]
    · rw [mul_smul, hp₁S s hs, smul_zero]

end MPSTensor

end SimpleSeparation

section Identification

/-!
## Identifying a simple quotient with a target block

The inductive proof of the multi-block asymmetric compression theorem
(`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.5) peels a simple
quotient `M ⧸ K` off a module `M` whose word traces are the sum of the word traces of a family
of normal blocks. This file proves that such a quotient, when some generator acts on it
nontrivially, is isomorphic to one of the blocks: otherwise a positive element separating the
quotient from the blocks would act on `M` with vanishing trace powers, hence nilpotently, while
acting as the identity on the quotient.

### Main results

* `TNLean.MPS.FundamentalTheorem.traceChar_eq_sum_of_traceWord_eq`: the trace character of `M` on
  the positive
  ideal is the sum of the characters of the blocks.
* `MPSTensor.exists_linearEquiv_wordModule_of_isSimpleModule_quotient`: the identification.
-/

namespace TNLean.MPS.FundamentalTheorem

open WordAlgebra

variable {d : ℕ} {ι : Type*}

/-- On the positive ideal, the trace character of `M` is the sum of the trace characters of a
family of tensor modules whose word traces sum to those of `M`. -/
lemma traceChar_eq_sum_of_traceWord_eq (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (WordAlgebra (Fin d)) M] [IsScalarTower ℂ (WordAlgebra (Fin d)) M]
    (S : Finset ι) {D : ι → ℕ} (C : ∀ s, MPSTensor d (D s))
    (htr : ∀ w : List (Fin d), w ≠ [] →
      traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w))
    {p : WordAlgebra (Fin d)} (hp : aug p = 0) :
    traceChar M p = ∑ s ∈ S, traceChar (C s).WordModule p := by
  have h : ∀ w : List (Fin d), w ≠ [] →
      traceWord M w = (∑ s ∈ S, traceChar (C s).WordModule) (ofWord w) := by
    intro w hw
    rw [htr w hw, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => (MPSTensor.traceChar_wordModule_ofWord (C s) w).symm
  rw [linearMap_eq_on_ker_aug (χ₁ := traceChar M) h hp, LinearMap.sum_apply]

end TNLean.MPS.FundamentalTheorem

namespace MPSTensor

open WordAlgebra

variable {d : ℕ} {ι : Type*}

/-- Identification of a simple quotient. Let `M` be a finite-dimensional module whose word
traces are the sums of the word traces of the tensor modules of a finite family of blocks `C s`
each of which is simple, and let `K` be a submodule with simple quotient on which some
generator acts nontrivially. Then the quotient is isomorphic to one of the blocks. -/
theorem exists_linearEquiv_wordModule_of_isSimpleModule_quotient
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra (Fin d)) M]
    [IsScalarTower ℂ (WordAlgebra (Fin d)) M] [FiniteDimensional ℂ M]
    (K : Submodule (WordAlgebra (Fin d)) M) [IsSimpleModule (WordAlgebra (Fin d)) (M ⧸ K)]
    (hQ : ∃ (i : Fin d) (q : M ⧸ K), (ofWord [i] : WordAlgebra (Fin d)) • q ≠ 0)
    (S : Finset ι) {D : ι → ℕ} (C : ∀ s, MPSTensor d (D s))
    (hC : ∀ s ∈ S, IsSimpleModule (WordAlgebra (Fin d)) (C s).WordModule)
    (htr : ∀ w : List (Fin d), w ≠ [] →
      traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) :
    ∃ s ∈ S, Nonempty ((M ⧸ K) ≃ₗ[WordAlgebra (Fin d)] (C s).WordModule) := by
  by_contra hcon
  have hne : ∀ s ∈ S, IsEmpty ((M ⧸ K) ≃ₗ[WordAlgebra (Fin d)] (C s).WordModule) := by
    intro s hs
    refine ⟨fun e => hcon ⟨s, hs, ⟨e⟩⟩⟩
  obtain ⟨p, hp, hpQ, hpS⟩ :=
    exists_aug_eq_zero_of_forall_isEmpty_linearEquiv (M ⧸ K) hQ S C hC hne
  -- `p` acts as zero on every block, so all its trace powers on `M` vanish.
  have hzero : ∀ k : ℕ, 0 < k → LinearMap.trace ℂ M ((Algebra.lsmul ℂ ℂ M p) ^ k) = 0 := by
    intro k hk
    rw [← map_pow, ← traceChar_apply, TNLean.MPS.FundamentalTheorem.traceChar_eq_sum_of_traceWord_eq
        M S C htr (aug_pow hp hk)]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h0 : Algebra.lsmul ℂ ℂ (C s).WordModule p = 0 := by
      ext v
      simp [hpS s hs v]
    rw [traceChar_apply, map_pow, h0, zero_pow hk.ne', map_zero]
  obtain ⟨n, hn⟩ := LinearMap.isNilpotent_of_forall_trace_pow_eq_zero (Algebra.lsmul ℂ ℂ M p) hzero
  -- `p ^ n` acts as zero on `M`, hence on the quotient, where `p` acts as the identity.
  have hpow : ∀ m : M, (p ^ n) • m = 0 := by
    intro m
    have := LinearMap.congr_fun hn m
    simpa [← map_pow] using this
  have hpowQ : ∀ (k : ℕ) (q : M ⧸ K), (p ^ k) • q = q := by
    intro k q
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hpQ, ih]
  have : Subsingleton (M ⧸ K) := by
    refine ⟨fun q q' => ?_⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective K q'
    rw [← hpowQ n (Submodule.Quotient.mk m), ← hpowQ n (Submodule.Quotient.mk m'),
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, hpow, hpow]
  exact not_subsingleton_iff_nontrivial.2
    (IsSimpleModule.nontrivial (WordAlgebra (Fin d)) (M ⧸ K)) this

end MPSTensor

end Identification
