/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Parameter counting for polynomial families

A polynomial map with dense image in an affine space needs at least as
many parameters as coordinates.
The result applies to limits of contractions even if the entries of all
the local tensors are unbounded.
-/

@[expose] public section

namespace TNLean.Network.Routing
open MvPolynomial

variable {I P R X : Type*} [CommRing R] [IsDomain R] [Infinite R]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- Every parametrization through polynomial evaluation with dense image
forces algebraic independence of the coordinate polynomials. -/
theorem independent_of_dense (F : I → MvPolynomial P R) (u : X → P → R)
    (h : DenseRange (fun x i ↦ eval (u x) (F i))) :
    AlgebraicIndependent R F := by
  intro p q hpq
  apply MvPolynomial.funext
  suffices (fun y ↦ eval y p) = (fun y ↦ eval y q) from congrFun this
  refine h.equalizer p.continuous_eval q.continuous_eval ?_
  funext x
  have he := congrArg (aeval (R := R) (u x)) hpq
  rw [comp_aeval_apply, comp_aeval_apply] at he
  simpa only [aeval_eq_eval, Function.comp_apply] using he

theorem dimension_le_parameters [Fintype I] [Fintype P]
    (F : I → MvPolynomial P R) (u : X → P → R)
    (h : DenseRange (fun x i ↦ eval (u x) (F i))) :
    Fintype.card I ≤ Fintype.card P := by
  have hc := (independent_of_dense F u h).lift_cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast] at hc
  exact_mod_cast hc

end TNLean.Network.Routing
