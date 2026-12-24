/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugating roots of unity over a finitely generated field

Let `S` be a finite set of complex numbers. All but finitely many roots of unity of order a power
of two are moved by field endomorphisms of `ℂ` that fix `S`, and they can be moved in many ways:
there is an exponent `m` such that for every `n ≥ m` and every `u` with `u ^ 2 ^ (n - m) = 1` some
endomorphism of `ℂ` fixes `S` and sends `exp (2πi / 2 ^ n)` to `exp (2πi / 2 ^ n) u`.

The algebraic numbers in a finitely generated field `E` form a finite extension of `ℚ`, so `E` does
not contain all roots of unity of `2`-power order. If
`i ∈ E` and `a ∈ E` is not a square, then `X ^ 2 ^ j - a` is irreducible over `E`.

## Main results

* `finiteDimensional_algebraicClosure_of_essFiniteType`: in a finitely generated field, the
  numbers algebraic over the base field form a finite extension.
* `irreducible_X_pow_two_pow_sub_C`.
* `Complex.exists_ringHom_map_dyadicRoot`.
* `Complex.exists_rat_eq_of_forall_ringHom`: an algebraic number fixed by every endomorphism of
  `ℂ` is rational.
-/

@[expose] public section

open Polynomial

open scoped IntermediateField.algebraAdjoinAdjoin

/-- If `-1` is a square in `K` and `a` is not, then `X ^ 2 ^ j - a` is irreducible. -/
theorem irreducible_X_pow_two_pow_sub_C (j : ℕ) {K : Type*} [Field K] {i a : K} (hi : i ^ 2 = -1)
    (ha : ∀ b : K, b ^ 2 ≠ a) : Irreducible (X ^ 2 ^ j - C a) := by
  induction j generalizing K with
  | zero => simpa using irreducible_X_sub_C a
  | succ j ih =>
    have irred := irreducible_X_pow_sub_C_of_prime Nat.prime_two ha
    have := Fact.mk irred
    rw [pow_succ]
    refine irreducible_X_pow_mul_sub_C irred
      (ih (i := algebraMap K _ i) (by rw [← map_pow, hi]; simp) fun b hb => ?_)
    refine ha (i * Algebra.norm K b) ?_
    rw [mul_pow, ← map_pow, hb, norm_root_X_pow_sub_C two_ne_zero, hi]
    ring

/-- Two injective ring homomorphisms from a domain `R`, one of them into a field that is algebraic
over the image of `R` and the other into an algebraically closed field, are related by a
homomorphism of the fields. -/
theorem exists_ringHom_comp_eq {R S M : Type*} [CommRing R] [IsDomain R] [Field S] [Field M]
    [IsAlgClosed M] (f : R →+* S) (g : R →+* M) (hf : Function.Injective f)
    (hg : Function.Injective g) (halg : ∀ x : S, ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f x = 0) :
    ∃ h : S →+* M, h.comp f = g := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hf
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hg
  have : Algebra.IsAlgebraic R S := ⟨halg⟩
  exact ⟨(IsAlgClosed.lift (R := R) (S := S) (M := M)).toRingHom,
    RingHom.ext fun x => (IsAlgClosed.lift (R := R) (S := S) (M := M)).commutes x⟩

/-- An automorphism of the algebraic closure of a subfield `E` in an algebraically closed field `F`
extends to an endomorphism of `F`. -/
theorem exists_ringHom_extending {E F : Type*} [Field E] [Field F] [Algebra E F] [IsAlgClosed F]
    (τ : algebraicClosure E F ≃ₐ[E] algebraicClosure E F) :
    ∃ σ : F →+* F, ∀ x : algebraicClosure E F, σ x = τ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure E F) F
  let τ' : algebraicClosure E F →+* algebraicClosure E F := τ
  let g : Algebra.adjoin (algebraicClosure E F) (Set.range ((↑) : t → F)) →+* F :=
    ((MvPolynomial.aeval ((↑) : t → F) : _ →ₐ[algebraicClosure E F] F) : _ →+* F).comp
      ((MvPolynomial.map τ').comp ht.1.aevalEquiv.symm.toRingEquiv.toRingHom)
  obtain ⟨σ, hσ⟩ := exists_ringHom_comp_eq
    (algebraMap (Algebra.adjoin (algebraicClosure E F) (Set.range ((↑) : t → F))) F) g
    Subtype.val_injective
    ((show Function.Injective (MvPolynomial.aeval ((↑) : t → F)) from ht.1).comp
      ((MvPolynomial.map_injective _ τ.injective).comp ht.1.aevalEquiv.symm.injective))
        ht.isAlgebraic.isAlgebraic
  refine ⟨σ, fun x => ?_⟩
  have h := RingHom.congr_fun hσ (algebraMap (algebraicClosure E F) _ x)
  have h2 : g (algebraMap (algebraicClosure E F) _ x) = τ x := by
    simp only [g, RingHom.comp_apply, RingHom.coe_coe]
    simp [τ', MvPolynomial.algebraMap_eq]
  exact h.trans h2

/-- **Algebraic numbers in a finitely generated field.** The elements of a finitely generated field
`E` that are algebraic over `F` form a finite extension of `F`. If `x` is a transcendence basis
of `E`, elements linearly independent over `F` stay linearly independent over `F(x)`, and
`E` is finite over `F(x)`. -/
theorem finiteDimensional_algebraicClosure_of_essFiniteType (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.EssFiniteType F E] : FiniteDimensional F (algebraicClosure F E) := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  set K := IntermediateField.adjoin F (Set.range ((↑) : t → E))
  have : Algebra.EssFiniteType K E := .of_comp F K E
  have : Algebra.IsAlgebraic K E := ht.isAlgebraic_field
  have : Module.Finite K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis F (algebraicClosure F E)
  have hli : LinearIndependent (Algebra.adjoin F (Set.range ((↑) : t → E)))
      (fun i => (b i : E)) := by
    rw [linearIndependent_iff']
    intro s r hr i hi
    obtain ⟨P, hP⟩ : ∃ P : _ → MvPolynomial t F,
        ∀ i, MvPolynomial.aeval ((↑) : t → E) (P i) = (r i : E) :=
      ⟨fun i => ht.1.aevalEquiv.symm (r i), fun i => by
        rw [← ht.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]; rfl⟩
    have hQ : ∑ i ∈ s, MvPolynomial.C (b i) *
        MvPolynomial.map (algebraMap F (algebraicClosure F E)) (P i) = 0 := by
      refine (injective_iff_map_eq_zero _).1 ht.1.algebraicClosure _ ?_
      rw [map_sum, ← hr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq, ← MvPolynomial.aeval_def, hP, mul_comm]
      rfl
    have hPi : P i = 0 := by
      ext m
      have h := congrArg (fun q => q.coeff m) hQ
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        mul_comm (b _), ← Algebra.smul_def] at h
      simpa using linearIndependent_iff'.1 b.linearIndependent s _ (h.trans (by simp)) i hi
    exact Subtype.ext (by rw [← hP, hPi, map_zero]; rfl)
  have := ((LinearIndependent.iff_fractionRing _ K).1 hli).finite
  exact Module.Finite.of_basis b

namespace Complex

/-- The root of unity `exp (2πi / 2 ^ n)`. -/
noncomputable def dyadicRoot (n : ℕ) : ℂ := exp (2 * Real.pi * I / (2 ^ n : ℕ))

theorem isPrimitiveRoot_dyadicRoot (n : ℕ) : IsPrimitiveRoot (dyadicRoot n) (2 ^ n) :=
  isPrimitiveRoot_exp _ (by positivity)

theorem dyadicRoot_pow {m n : ℕ} (h : m ≤ n) : dyadicRoot n ^ 2 ^ (n - m) = dyadicRoot m := by
  rw [dyadicRoot, dyadicRoot, ← exp_natCast_mul]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  push_cast
  field_simp
  ring

/-- **Conjugates of roots of unity over a finitely generated field.** For a finite set `S` of
complex numbers there is `m` such that, for every `n ≥ m` and every `u` with
`u ^ 2 ^ (n - m) = 1`, some field endomorphism of `ℂ` fixes `S` and sends `exp (2πi / 2 ^ n)` to
`exp (2πi / 2 ^ n) u`. -/
theorem exists_ringHom_map_dyadicRoot {S : Set ℂ} (hS : S.Finite) :
    ∃ m, ∀ n, m ≤ n → ∀ u : ℂ, u ^ 2 ^ (n - m) = 1 →
      ∃ σ : ℂ →+* ℂ, (∀ x ∈ S, σ x = x) ∧ σ (dyadicRoot n) = dyadicRoot n * u := by
  set E := IntermediateField.adjoin ℚ (S ∪ {I})
  have hSE : S ⊆ E := (Set.subset_union_left).trans (IntermediateField.subset_adjoin _ _)
  have hIE : I ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ rfl)
  have : Finite (S ∪ {I} : Set ℂ) := (hS.union (Set.finite_singleton I)).to_subtype
  have hfin : FiniteDimensional ℚ (algebraicClosure ℚ E) :=
    finiteDimensional_algebraicClosure_of_essFiniteType ℚ E
  -- `E` does not contain all roots of unity of `2`-power order
  have hex : ∃ n, dyadicRoot n ∉ E := by
    by_contra! hall
    set k := Module.finrank ℚ (algebraicClosure ℚ E)
    have hr := isPrimitiveRoot_dyadicRoot (k + 1)
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    have hint : IsIntegral ℚ (dyadicRoot (k + 1)) := (hr.isIntegral hpos).tower_top
    have hintE : IsIntegral ℚ (⟨_, hall (k + 1)⟩ : E) :=
      (isIntegral_algHom_iff E.val Subtype.val_injective).1 hint
    let z : algebraicClosure ℚ E :=
      ⟨⟨_, hall (k + 1)⟩, mem_algebraicClosure_iff.2 hintE.isAlgebraic⟩
    have hdeg : (minpoly ℚ (dyadicRoot (k + 1))).natDegree ≤ k := by
      have h1 : minpoly ℚ (dyadicRoot (k + 1)) = minpoly ℚ z := by
        rw [← minpoly.algHom_eq (algebraicClosure ℚ E).val Subtype.val_injective z,
          ← minpoly.algHom_eq E.val Subtype.val_injective]
        rfl
      exact h1 ▸ minpoly.natDegree_le z
    rw [← cyclotomic_eq_minpoly_rat hr hpos, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ Nat.prime_two] at hdeg
    simp only [Nat.add_one_sub_one, mul_one] at hdeg
    exact absurd (Nat.lt_two_pow_self (n := k)) (not_lt.2 hdeg)
  classical
  obtain ⟨m, hm⟩ : ∃ m, dyadicRoot m ∈ E ∧ dyadicRoot (m + 1) ∉ E := by
    by_contra! h
    obtain ⟨n, hn⟩ := hex
    refine hn (Nat.rec ?_ h n)
    simp [dyadicRoot, E.one_mem]
  refine ⟨m, fun n hn u hu => ?_⟩
  -- `X ^ 2 ^ (n - m) - exp (2πi / 2 ^ m)` is irreducible over `E`
  have hirr : Irreducible (X ^ 2 ^ (n - m) - C (⟨_, hm.1⟩ : E)) := by
    refine irreducible_X_pow_two_pow_sub_C _ (i := ⟨I, hIE⟩) (Subtype.ext (by simp)) ?_
    intro b hb
    have hb' : (b : ℂ) ^ 2 = dyadicRoot (m + 1) ^ 2 := by
      have := dyadicRoot_pow (Nat.le_succ m)
      rw [Nat.succ_sub (le_refl m), Nat.sub_self, pow_one] at this
      rw [this]
      exact congrArg Subtype.val hb
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb' with h | h
    · exact hm.2 (h ▸ b.property)
    · exact hm.2 (by rw [← neg_neg (dyadicRoot (m + 1)), ← h]; exact E.neg_mem b.property)
  have hmin : ∀ x : ℂ, x ^ 2 ^ (n - m) = dyadicRoot m →
      minpoly E x = X ^ 2 ^ (n - m) - C (⟨_, hm.1⟩ : E) := fun x hx =>
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hx])
      (monic_X_pow_sub_C _ (by positivity))).symm
  have h1 := hmin (dyadicRoot n) (dyadicRoot_pow hn)
  have h2 := hmin (dyadicRoot n * u) (by rw [mul_pow, dyadicRoot_pow hn, hu, mul_one])
  have halg : ∀ x : ℂ, x ^ 2 ^ (n - m) = dyadicRoot m → x ∈ algebraicClosure E ℂ := fun x hx => by
    rw [mem_algebraicClosure_iff]
    exact (minpoly.ne_zero_iff.1 (hmin x hx ▸ hirr.ne_zero)).isAlgebraic
  let x : algebraicClosure E ℂ := ⟨_, halg _ (dyadicRoot_pow hn)⟩
  let y : algebraicClosure E ℂ :=
    ⟨dyadicRoot n * u, halg _ (by rw [mul_pow, dyadicRoot_pow hn, hu, mul_one])⟩
  have hconj : IsConjRoot E y x := by
    rw [IsConjRoot, ← minpoly.algHom_eq (algebraicClosure E ℂ).val Subtype.val_injective y,
      ← minpoly.algHom_eq (algebraicClosure E ℂ).val Subtype.val_injective x]
    exact h2.trans h1.symm
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 hconj
  obtain ⟨σ, hσ⟩ := exists_ringHom_extending τ
  refine ⟨σ, fun s hs => ?_, (hσ x).trans (congrArg Subtype.val hτ)⟩
  have h := hσ (algebraMap E _ ⟨s, hSE hs⟩)
  rw [τ.commutes] at h
  exact h

/-- An algebraic number fixed by every field endomorphism of `ℂ` is rational. -/
theorem exists_rat_eq_of_forall_ringHom {y : ℂ} (hy : IsAlgebraic ℚ y)
    (h : ∀ σ : ℂ →+* ℂ, σ y = y) : ∃ q : ℚ, y = q := by
  have hfix : ∀ τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
      τ ⟨y, mem_algebraicClosure_iff.2 hy⟩ = ⟨y, mem_algebraicClosure_iff.2 hy⟩ := fun τ => by
    obtain ⟨σ, hσ⟩ := exists_ringHom_extending τ
    exact Subtype.ext ((hσ _).symm.trans (h σ))
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 hfix)
  exact ⟨q, by simpa using (congrArg Subtype.val hq).symm⟩

end Complex
