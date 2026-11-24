/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import TNLean.Wielandt.Shitov.Quadratic

/-!
# The quadratic quantum Wielandt bound for matrices

Over any field, if the products of some fixed positive length of a family
of square matrices span the full matrix algebra, then so do the products
of each length at least `D² + 2D - 3`, where `D` is the matrix size.

This is the bound of Yaroslav Shitov, *Growth in Matrix Algebras and a
Conjecture of Pérez-García, Verstraete, Wolf and Cirac*, Annales Henri
Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

namespace Wielandt

open scoped Pointwise

variable {F V : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

private theorem one_eq_top_of_finrank_le_one (hD : Module.finrank F V ≤ 1) :
    (1 : Submodule F (Module.End F V)) = ⊤ := by
  by_cases h : Nontrivial (Module.End F V)
  · let := h
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [Submodule.one_eq_span_one_set]
    change Module.finrank F (⊤ : Submodule F (Module.End F V)) ≤
      Module.finrank F (F ∙ (1 : Module.End F V))
    rw [finrank_span_singleton one_ne_zero, finrank_top, Module.finrank_linearMap]
    exact Nat.mul_le_mul hD hD
  · let := not_nontrivial_iff_subsingleton.mp h
    exact Subsingleton.elim _ _

/-- The quadratic bound for powers of a subspace of endomorphisms. -/
theorem endSubmodule_pow_eq_top_of_shitov_bound (S : Submodule F (Module.End F V))
    {N k : ℕ} (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : Module.finrank F V ^ 2 + 2 * Module.finrank F V - 3 ≤ k) :
    S ^ k = ⊤ := by
  by_cases hD : 2 ≤ Module.finrank F V
  · let b := Module.finBasis F S
    let A := S.subtype ∘ b
    have hS : Submodule.span F (Set.range A) = S := by
      rw [show A = S.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
        b.span_eq, Submodule.map_top, Submodule.range_subtype]
    simpa only [hS] using wordSpan_eq_top_of_shitov_bound A hD hN (by rwa [hS]) hk
  · have hone := one_eq_top_of_finrank_le_one (F := F) (V := V) (by omega)
    have htop : (⊤ : Submodule F (Module.End F V)) * S = ⊤ := by
      apply top_unique
      calc
        ⊤ = S ^ N := hfull.symm
        _ = S ^ (N - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ ⊤ * S := Submodule.smul_mono_left le_top
    rw [← hone, one_mul] at htop
    rw [htop, one_pow, hone]

/-- The quadratic bound for powers of a subspace of square matrices. -/
theorem matrixSubmodule_pow_eq_top_of_shitov_bound {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule F (Matrix I I F)) {N k : ℕ} (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : Fintype.card I ^ 2 + 2 * Fintype.card I - 3 ≤ k) :
    S ^ k = ⊤ := by
  let e : Matrix I I F ≃ₐ[F] Module.End F (I → F) := Matrix.toLinAlgEquiv'
  let T := S.map e.toLinearMap
  have hpow (n : ℕ) : (S ^ n).map e.toLinearMap = T ^ n :=
    Submodule.map_pow S e.toAlgHom n
  have ht : T ^ N = ⊤ := by
    rw [← hpow, hfull, Submodule.map_top, LinearEquiv.range]
  have hTk : T ^ k = ⊤ := endSubmodule_pow_eq_top_of_shitov_bound T hN ht
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hk)
  have htop : (⊤ : Submodule F (Matrix I I F)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  exact Submodule.map_injective_of_injective e.injective
    ((hpow k).trans (hTk.trans htop.symm))

/-- Shitov's quadratic quantum Wielandt inequality. If the products of
some positive length of a set of matrices span the full matrix algebra,
the products of every length at least `D² + 2D - 3` do so as well. -/
theorem matrixSpan_pow_eq_top_of_shitov_bound {I : Type*} [Fintype I] [DecidableEq I]
    (S : Set (Matrix I I F)) {N k : ℕ} (hN : 0 < N)
    (hfull : Submodule.span F (S ^ N) = ⊤)
    (hk : Fintype.card I ^ 2 + 2 * Fintype.card I - 3 ≤ k) :
    Submodule.span F (S ^ k) = ⊤ := by
  rw [← Submodule.span_pow] at hfull ⊢
  exact matrixSubmodule_pow_eq_top_of_shitov_bound _ hN hfull hk

end Wielandt
