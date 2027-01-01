/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ReplicaSeam
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Uniqueness descends through a replica construction

A linear operation on `k` copies of a vector induces a homogeneous polynomial map.
If it never annihilates a nonzero vector of a subspace and all outputs lie on a line,
the subspace has dimension at most one. Indeed, restrict a nonzero output coordinate
to an affine line and take a complex root.

This is useful for passing uniqueness from a large square to a rectangle repeated
in each direction. The operation of joining many copies need not be linear in the
original vector.
-/

@[expose] public section

open Matrix Finset Module

namespace TNLean.PEPS.CommutingTorus

variable {V α Y : Type*} [Fintype V] [DecidableEq V] [Fintype α] {k : ℕ} [NeZero k]

open Polynomial in
private theorem exists_zero_on_line (A : Matrix Y (Fin k × V → α) ℂ)
    (u v : (V → α) → ℂ) (i : Y) (hi : (A *ᵥ copies k u) i ≠ 0) :
    ∃ z : ℂ, (A *ᵥ copies k (v + z • u)) i = 0 := by
  let f (σ : Fin k × V → α) (j : Fin k) :=
    C (v fun x ↦ σ (j, x)) + C (u fun x ↦ σ (j, x)) * X
  let p := ∑ σ, C (A i σ) * ∏ j, f σ j
  have hprod (σ : Fin k × V → α) : (∏ j, f σ j).coeff k = copies k u σ := by
    have hd (j : Fin k) (_ : j ∈ univ) : (f σ j).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    simpa [f, copies] using coeff_prod_of_natDegree_le univ (f σ) 1 hd
  have hp : p.coeff k = (A *ᵥ copies k u) i := by
    simp only [p, finsetSum_coeff, coeff_C_mul, hprod, mulVec, dotProduct]
  have hdeg : p.degree ≠ 0 := by
    intro hz
    exact hi (hp.symm.trans (by rw [eq_C_of_degree_eq_zero hz, coeff_C, ite_eq_right
      (NeZero.ne k)]))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨z, ?_⟩
  simpa only [IsRoot, p, eval_finsetSum, eval_mul, eval_C, eval_prod, f, eval_add,
    eval_X, mulVec, dotProduct, copies, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm _ z] using hz

/-- If the image of a homogeneous replica map has dimension at most one, and its only
zero on `S` is zero, then `S` has dimension at most one. -/
theorem finrank_le_one_of_copies [Finite Y]
    {S : Submodule ℂ ((V → α) → ℂ)} {T : Submodule ℂ (Y → ℂ)}
    (A : Matrix Y (Fin k × V → α) ℂ)
    (hA : ∀ u ∈ S, u ≠ 0 → A *ᵥ copies k u ∈ T ∧ A *ᵥ copies k u ≠ 0)
    (hT : finrank ℂ T ≤ 1) : finrank ℂ S ≤ 1 := by
  by_cases hS : S = ⊥
  · subst S; simp
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff S).mp hS
  obtain ⟨hmem, hne⟩ := hA u hu hu0
  have hdim : finrank ℂ T = 1 := le_antisymm hT (by
    rw [← finrank_span_singleton (K := ℂ) hne]
    exact Submodule.finrank_mono (by simpa using hmem))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change (A *ᵥ copies k u) i ≠ 0 at hi
  refine finrank_le_one (⟨u, hu⟩ : S) fun v ↦ ?_
  obtain ⟨z, hz⟩ := exists_zero_on_line A u v i hi
  have hv : v.val + z • u = 0 := by
    by_contra h
    obtain ⟨hm, hn⟩ := hA _ (S.add_mem v.property (S.smul_mem z hu)) h
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim hmem hne] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hc, Pi.smul_apply, smul_eq_mul] at hz
    exact hn (hc.symm.trans (by rw [(mul_eq_zero.mp hz).resolve_right hi, zero_smul]))
  exact ⟨-z, Subtype.ext (by
    change -z • u = v.val
    rw [neg_smul, ← eq_neg_of_add_eq_zero_left hv])⟩

end TNLean.PEPS.CommutingTorus
