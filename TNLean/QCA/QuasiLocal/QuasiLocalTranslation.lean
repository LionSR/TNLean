/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.AlgebraicTranslation
import TNLean.QCA.QuasiLocal.QuasiLocal
import TNLean.QCA.LocalAlgebra.LocalAlgebra

/-!
# Translations of quasi-local observables

Operator-norm isometries of the algebraic local algebra extend continuously to its completion.
Thus lattice translations induce an additive action on the quasi-local observable algebra by
star-algebra equivalences. The extension agrees with algebraic-local and finite-region translation
on the dense local subalgebra and preserves the operator norm.

This file concerns translations of quasi-local observables only. It does not define finite support
in the completion, finite propagation, translation covariance, or quantum cellular automata.

## Main definitions

* `SpinChain.quasiLocalTranslation` — quasi-local translation as a star-algebra equivalence.

## Main results

* `SpinChain.quasiLocalTranslation_algebraicToQuasiLocal` — evaluation on the dense algebraic
  subalgebra.
* `SpinChain.quasiLocalTranslation_quasiLocalObservable` — evaluation on a finite-region
  representative.
* `SpinChain.quasiLocalTranslation_zero`, `SpinChain.quasiLocalTranslation_add`, and
  `SpinChain.quasiLocalTranslation_symm` — the additive action in composition form.
* `SpinChain.quasiLocalTranslation_one`, `SpinChain.quasiLocalTranslation_mul`, and
  `SpinChain.quasiLocalTranslation_inv` — the same action in automorphism-group form.
* `SpinChain.norm_quasiLocalTranslation` and `SpinChain.quasiLocalTranslation_isometry` — norm
  and distance preservation.
* `SpinChain.quasiLocalTranslation_consecutivePair`: translation in ordered physical pair
  coordinates.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2306.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

section QuasiLocalTranslation

open scoped ComplexOrder

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- Translation by a lattice displacement extends from algebraic-local observables to a
star-algebra equivalence of the quasi-local algebra.

Source context: arXiv:1703.09188, Appendix, lines 2292--2296 construct the quasi-local
completion, while line 2298 invokes its translation operator in the definition of a QCA and line
2306 invokes translation covariance. The extension below supplies that background operator; it is
not stated separately in the appendix. -/
noncomputable def quasiLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) :
    QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  UniformSpace.Completion.mapStarAlgEquiv
    (algebraicLocalTranslation α a)
    (algebraicLocalTranslation_isometry α a).continuous
    (by
      rw [algebraicLocalTranslation_symm]
      exact (algebraicLocalTranslation_isometry α (-a)).continuous)

/-- Quasi-local translation acts by the completion map of algebraic-local translation. -/
lemma quasiLocalTranslation_apply (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ)
    (A : QuasiLocalAlgebra α) :
    quasiLocalTranslation α a A =
      UniformSpace.Completion.map (algebraicLocalTranslation α a) A :=
  rfl

/-- Quasi-local translation agrees with algebraic-local translation on the dense algebraic
subalgebra.

Source context: this is the dense-subalgebra formula underlying the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; the formula is not displayed separately there. -/
@[simp]
lemma quasiLocalTranslation_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (a : ℤ) (A : AlgebraicLocalAlgebra α) :
    quasiLocalTranslation α a (algebraicToQuasiLocal α A) =
      algebraicToQuasiLocal α (algebraicLocalTranslation α a A) :=
  UniformSpace.Completion.mapStarAlgEquiv_coe _ _ _ A

/-- Quasi-local translation sends a finite-region representative to its translated
representative.

Source context: this is the finite-region formula underlying the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; the formula is not displayed separately there. -/
lemma quasiLocalTranslation_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (a : ℤ) (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    quasiLocalTranslation α a (quasiLocalObservable α Λ A) =
      quasiLocalObservable α (translateRegion a Λ) (localTranslation α a Λ A) := by
  rw [quasiLocalObservable, quasiLocalObservable, StarAlgHom.comp_apply,
    StarAlgHom.comp_apply, quasiLocalTranslation_algebraicToQuasiLocal,
    algebraicLocalTranslation_localObservable]

/-- Translation by zero is the identity on the quasi-local algebra.

Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
@[simp]
lemma quasiLocalTranslation_zero (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    quasiLocalTranslation α 0 = StarAlgEquiv.refl ℂ (QuasiLocalAlgebra α) := by
  apply DFunLike.coe_injective
  refine UniformSpace.Completion.ext
    (StarAlgEquiv.isometry _).continuous (StarAlgEquiv.isometry _).continuous ?_
  intro A
  change quasiLocalTranslation α 0 (algebraicToQuasiLocal α A) =
    algebraicToQuasiLocal α A
  simp

/-- Successive quasi-local translations compose by adding their displacements.

Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
lemma quasiLocalTranslation_add (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a b : ℤ) :
    (quasiLocalTranslation α a).trans (quasiLocalTranslation α b) =
      quasiLocalTranslation α (a + b) := by
  apply DFunLike.coe_injective
  refine UniformSpace.Completion.ext
    (StarAlgEquiv.isometry _).continuous (StarAlgEquiv.isometry _).continuous ?_
  intro A
  change quasiLocalTranslation α b
      (quasiLocalTranslation α a (algebraicToQuasiLocal α A)) =
    quasiLocalTranslation α (a + b) (algebraicToQuasiLocal α A)
  simp only [quasiLocalTranslation_algebraicToQuasiLocal]
  rw [← StarAlgEquiv.trans_apply, algebraicLocalTranslation_add]

/-- The inverse of quasi-local translation by `a` is translation by `-a`.

Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
@[simp]
lemma quasiLocalTranslation_symm (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ) :
    (quasiLocalTranslation α a).symm = quasiLocalTranslation α (-a) := by
  apply StarAlgEquiv.ext
  intro A
  apply (quasiLocalTranslation α a).symm_apply_eq.mpr
  rw [← StarAlgEquiv.trans_apply, quasiLocalTranslation_add, neg_add_cancel,
    quasiLocalTranslation_zero]
  rfl

/-- The product of quasi-local translations is translation by the displacements in reversed
order.

The reversal comes from automorphism multiplication: `ω * η` first applies `η` and then `ω`.
Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
@[simp]
lemma quasiLocalTranslation_mul (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a b : ℤ) :
    quasiLocalTranslation α a * quasiLocalTranslation α b =
      quasiLocalTranslation α (b + a) := by
  simpa only [StarAlgEquiv.aut_mul] using quasiLocalTranslation_add α b a

/-- The group inverse of quasi-local translation by `a` is translation by `-a`.

Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
@[simp]
lemma quasiLocalTranslation_inv (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ) :
    (quasiLocalTranslation α a)⁻¹ = quasiLocalTranslation α (-a) := by
  rw [StarAlgEquiv.aut_inv, quasiLocalTranslation_symm]

/-- The identity automorphism is quasi-local translation by zero.

Source context: the group-action laws are implicit in the translation operator invoked in
arXiv:1703.09188, Appendix, line 2298; they are not stated separately there. -/
lemma quasiLocalTranslation_one (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (1 : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) = quasiLocalTranslation α 0 := by
  rw [StarAlgEquiv.aut_one, quasiLocalTranslation_zero]

/-- Quasi-local translation preserves the operator norm.

Source context: the appendix invokes translation as an automorphism of the quasi-local algebra at
line 2298; norm preservation is a standard C-star algebra consequence, not a separate claim
there. -/
@[simp]
lemma norm_quasiLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ)
    (A : QuasiLocalAlgebra α) :
    ‖quasiLocalTranslation α a A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (quasiLocalTranslation α a) A

/-- Quasi-local translation is an operator-norm isometry.

Source context: the appendix invokes translation as an automorphism of the quasi-local algebra at
line 2298; isometry is a standard C-star algebra consequence, not a separate claim there. -/
lemma quasiLocalTranslation_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) :
    Isometry (quasiLocalTranslation α a) :=
  StarAlgEquiv.isometry (quasiLocalTranslation α a)

end SpinChain

end QuasiLocalTranslation

section ConsecutivePairObservables

/-!
## Translation in ordered physical pair coordinates

An observable on two consecutive sites keeps its ordered matrix when
translated. Both site coordinates are transported through the actual
finite-region inclusion; no equality of independently selected factor
coordinates is used.

Source: Schumacher--Werner, bruleU/bruleV and translation compatibility,
quant-ph/0405174, lines 980--1001 and 1033--1041; CPSV17, Appendix,
arXiv:1703.09188, lines 2292--2306.
-/

namespace SpinChain

/-- Actual translation preserves the ordered physical matrix of a
consecutive pair, including at negative anchors.
Source: Schumacher--Werner, translation compatibility, lines 1033--1041. -/
theorem quasiLocalTranslation_consecutivePair (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (t a : ℤ) (A : Matrix (α × α) (α × α) ℂ) :
    quasiLocalTranslation α t
        (matrixToQuasiLocalObservable α ({a, a + 1} : Finset ℤ)
          (Matrix.reindex (consecutivePairConfigEquiv α a)
            (consecutivePairConfigEquiv α a) A)) =
      matrixToQuasiLocalObservable α ({a + t, a + t + 1} : Finset ℤ)
        (Matrix.reindex (consecutivePairConfigEquiv α (a + t))
          (consecutivePairConfigEquiv α (a + t)) A) := by
  classical
  have hregion : translateRegion t ({a, a + 1} : Finset ℤ) =
      ({a + t, a + t + 1} : Finset ℤ) := by
    ext z
    simp only [mem_translateRegion, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp only [matrixToQuasiLocalObservable, StarAlgHom.comp_apply]
  rw [quasiLocalTranslation_quasiLocalObservable,
    ← quasiLocalObservable_localInclusion α hregion.le]
  apply congrArg (quasiLocalObservable α ({a + t, a + t + 1} : Finset ℤ))
  apply CStarMatrix.ext
  intro x y
  have hcomp : (Config.splitEquiv hregion.le x).2 =
      (Config.splitEquiv hregion.le y).2 := by
    funext z
    exact False.elim ((Finset.mem_sdiff.mp z.2).2
      (hregion.ge (Finset.mem_sdiff.mp z.2).1))
  rw [localInclusion_apply, ite_eq_left hcomp, mul_one, localTranslation_apply]
  change A ((consecutivePairConfigEquiv α a).symm
      ((Config.translation α t _).symm (Config.restrict hregion.le x)))
    ((consecutivePairConfigEquiv α a).symm
      ((Config.translation α t _).symm (Config.restrict hregion.le y))) =
    A ((consecutivePairConfigEquiv α (a + t)).symm x)
      ((consecutivePairConfigEquiv α (a + t)).symm y)
  have hcoords (z : Config α ({a + t, a + t + 1} : Finset ℤ)) :
      (consecutivePairConfigEquiv α a).symm
        ((Config.translation α t _).symm (Config.restrict hregion.le z)) =
          (consecutivePairConfigEquiv α (a + t)).symm z := by
    apply Prod.ext
    · change z _ = z _
      congr 1
    · change z _ = z _
      congr 1
      apply Subtype.ext
      simp only [siteTranslation_apply_val]
      omega
  rw [hcoords, hcoords]

end SpinChain

end ConsecutivePairObservables
