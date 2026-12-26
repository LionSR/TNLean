/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Idempotents

/-!
# Central idempotents from one generic element

Let `e i` be a complete family of nonzero orthogonal idempotents of an algebra, for example the
minimal central idempotents of a finite-dimensional C*-algebra, and let `b k` be a finite family
with the same span, for example a basis of the centre computed from the structure constants.
Multiplication by a linear combination `x = ∑ t k • b k` is diagonalizable, and for `t` outside the
zero set of one nonzero polynomial its eigenspaces are the ideals `e i * A`. Then each `e i` is a
polynomial in `x`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III, line 1638]
-/

@[expose] public section

open Finset

namespace CompleteOrthogonalIdempotents

variable {K A ι κ : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι]
  {e : ι → A}

/-- Multiplication by `∑ c i • e i` with different `c i` has the eigenspace `e i * A` at `c i`. -/
theorem mem_eigenspace_mulLeft_iff (he : CompleteOrthogonalIdempotents e) {c : ι → K}
    (hc : Function.Injective c) (i : ι) (a : A) :
    a ∈ Module.End.eigenspace (LinearMap.mulLeft K (∑ j, c j • e j)) (c i) ↔ e i * a = a := by
  have hmul (j : ι) : e j * ((∑ l, c l • e l) * a) = c j • (e j * a) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_eq_single j, mul_smul_comm, (he.idem j).eq,
      smul_mul_assoc]
    · intro l _ hl
      rw [mul_smul_comm, he.ortho hl.symm, smul_zero]
    · simp
  rw [Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
  constructor
  · intro h
    have h0 (j : ι) (hj : j ≠ i) : e j * a = 0 := by
      have h1 := hmul j
      rw [h, mul_smul_comm, ← sub_eq_zero, ← sub_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr fun h2 ↦ hj (hc h2).symm)
    calc e i * a = ∑ j, e j * a := (Finset.sum_eq_single i (fun j _ hj ↦ h0 j hj) (by simp)).symm
      _ = a := by rw [← Finset.sum_mul, he.complete, one_mul]
  · intro h
    rw [← h, ← mul_assoc, Finset.sum_mul, Finset.sum_eq_single i, smul_mul_assoc, (he.idem i).eq,
      smul_mul_assoc]
    · intro l _ hl
      rw [smul_mul_assoc, he.ortho hl, smul_zero]
    · simp

/-- Each idempotent is the Lagrange polynomial of `∑ c i • e i`. -/
theorem eq_aeval_lagrange_basis [DecidableEq ι] (he : CompleteOrthogonalIdempotents e) {c : ι → K}
    (hc : Function.Injective c) (i : ι) :
    e i = Polynomial.aeval (∑ j, c j • e j) (Lagrange.basis univ c i) := by
  have h (p : Polynomial K) : Polynomial.aeval (∑ j, c j • e j) p = ∑ j, p.eval (c j) • e j := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add, add_smul,
        Finset.sum_add_distrib]
    | monomial n r =>
      have hn : (∑ j, c j • e j) ^ n = ∑ j, c j ^ n • e j := by
        induction n with
        | zero => simp [he.complete]
        | succ n ih =>
          rw [pow_succ, ih, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · rw [smul_mul_smul_comm, (he.idem j).eq, pow_succ]
          · intro l _ hl
            rw [smul_mul_smul_comm, he.ortho hl.symm, smul_zero]
          · simp
      rw [Polynomial.aeval_monomial, hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_monomial, mul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
  rw [h, Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hc.injOn (mem_univ i), one_smul]
  · intro j _ hj
    rw [Lagrange.eval_basis_of_ne hj.symm (mem_univ j), zero_smul]
  · simp

/-- **A generic combination separates the idempotents.** Let the family `b` have the same span as
the nonzero idempotents `e`. There is a nonzero polynomial `p` such that for every `t` with
`p t ≠ 0` the element `x = ∑ t k • b k` is `∑ c i • e i` with different `c i`. So the ideals
`e i * A` are the eigenspaces of the multiplication by `x`, by `mem_eigenspace_mulLeft_iff`.
Source: CPGSV21, line 1638. -/
theorem exists_mvPolynomial_separating [Fintype κ]
    (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0) {b : κ → A}
    (hb : Submodule.span K (Set.range b) = Submodule.span K (Set.range e)) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ ∀ t : κ → K, MvPolynomial.eval t p ≠ 0 →
      ∃ c : ι → K, Function.Injective c ∧ ∑ k, t k • b k = ∑ i, c i • e i := by
  classical
  have hβ (k : κ) : ∃ β : ι → K, ∑ i, β i • e i = b k :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hb ▸ Submodule.subset_span ⟨k, rfl⟩)
  choose β hβ using hβ
  have hind : LinearIndependent K e := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h := congrArg (e i * ·) hg
    simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at h
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [he.ortho hj.symm, smul_zero]) (by simp),
      (he.idem i).eq] at h
    exact (smul_eq_zero.mp h).resolve_right (hne i)
  have hx (t : κ → K) : ∑ k, t k • b k = ∑ i, (∑ k, t k * β k i) • e i := by
    simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  let f (q : ι × ι) : MvPolynomial κ K :=
    ∑ k, MvPolynomial.C (β k q.1 - β k q.2) * MvPolynomial.X k
  have hf (t : κ → K) (q : ι × ι) : MvPolynomial.eval t (f q) =
      ∑ k, t k * β k q.1 - ∑ k, t k * β k q.2 := by
    simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨∏ q ∈ (univ : Finset ι).offDiag, f q, Finset.prod_ne_zero_iff.mpr fun q hq h0 ↦ ?_,
    fun t ht ↦ ⟨fun i ↦ ∑ k, t k * β k i, fun i j hij ↦ ?_, hx t⟩⟩
  · obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (hb ▸ Submodule.subset_span ⟨q.1, rfl⟩ : e q.1 ∈ Submodule.span K (Set.range b))
    have h1 : (fun i ↦ ∑ k, t k * β k i) = Pi.single q.1 1 := by
      refine funext (Fintype.linearIndependent_iffₛ.mp hind _ _ ?_)
      rw [← hx, ht]
      simp [Pi.single_apply]
    have h2 := hf t q
    rw [h0, map_zero, congrFun h1 q.1, congrFun h1 q.2, Pi.single_eq_same,
      Pi.single_eq_of_ne (Finset.mem_offDiag.mp hq).2.2.symm, sub_zero] at h2
    exact zero_ne_one h2
  · by_contra hne'
    refine ht ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (i := (i, j)) (by simp [hne']) (by rw [hf]; exact sub_eq_zero.mpr hij)

end CompleteOrthogonalIdempotents
