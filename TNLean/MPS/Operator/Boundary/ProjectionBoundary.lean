/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryPowers
public import QICLean.Algebra.Hermitian.OrthogonalProjection
import Mathlib.LinearAlgebra.Lagrange

/-!
# A fixed insertion for each spectral projection

If the scaled operator has a common finite list of nonzero spectral
values, interpolate once on that list and at zero. The same tensor and
boundary select the corresponding projection at every applicable length.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 6.
-/

@[expose] public section

open Matrix

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d D : ℕ}

private theorem pow_weighted_sum {s : Finset ℝ} {Q : Matrix ι ι ℂ}
    {P : ℝ → Matrix ι ι ℂ} (hp : ∀ t, IsOrthogonalProjection (P t))
    (ho : ∀ t u, t ≠ u → P t * P u = 0)
    (he : Q = ∑ t ∈ s, (t : ℂ) • P t) (j : ℕ) :
    Q ^ (j + 1) = ∑ t ∈ s, (t : ℂ) ^ (j + 1) • P t := by
  induction j with
  | zero => simpa only [zero_add, pow_one] using he
  | succ j ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have h : P t * Q = (t : ℂ) • P t := by
      rw [he, Finset.mul_sum, Finset.sum_eq_single_of_mem t ht, Matrix.mul_smul, (hp t).2]
      intro u _ hut
      rw [Matrix.mul_smul, ho _ _ hut.symm, smul_zero]
    rw [Matrix.smul_mul, h, smul_smul, ← pow_succ]

/-- A scaled periodic MPO with nonzero spectrum in a fixed finite set
has uniform MPO spectral projections. The displayed dimension counts
one stack for each positive power through the size of the set. -/
theorem exists_mpoWithBoundary_projection (M : MPOTensor d D) (z : ℂ)
    {s : Finset ℝ} {t : ℝ} (ht : t ∈ s) (ht0 : t ≠ 0) :
    ∃ (T : MPOTensor d (∑ j ∈ Finset.range s.card, D ^ (j + 1)))
      (X : Matrix (Fin (∑ j ∈ Finset.range s.card, D ^ (j + 1)))
        (Fin (∑ j ∈ Finset.range s.card, D ^ (j + 1))) ℂ),
      ∀ (N : ℕ) (P : ℝ → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ),
        (∀ u, IsOrthogonalProjection (P u)) →
        (∀ u v, u ≠ v → P u * P v = 0) →
        z • mpo M N = ∑ u ∈ s, (u : ℂ) • P u →
        mpoWithBoundary T X N = P t := by
  let p := Lagrange.basis s Complex.ofReal t
  have hi : Set.InjOn Complex.ofReal s := Complex.ofReal_injective.injOn
  have hd : p.natDegree < s.card := by
    unfold p
    rw [Lagrange.natDegree_basis hi ht]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨t, ht⟩) one_pos
  obtain ⟨T, X, h⟩ := exists_mpoWithBoundary_sum_powers M
    (fun j ↦ p.coeff j * (t : ℂ)⁻¹ * z ^ (j + 1)) s.card
  refine ⟨T, X, fun N P hp ho he ↦ ?_⟩
  rw [h]
  simp_rw [mul_smul, ← smul_pow, pow_weighted_sum hp ho he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hev (u : ℝ) :
      ∑ j ∈ Finset.range s.card, p.coeff j * ((t : ℂ)⁻¹ * (u : ℂ) ^ (j + 1)) =
        p.eval (u : ℂ) * ((t : ℂ)⁻¹ * u) := by
    rw [Polynomial.eval_eq_sum_range' hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  simp_rw [← Finset.sum_smul, hev]
  rw [Finset.sum_eq_single_of_mem t ht]
  · have hh : p.eval (t : ℂ) = 1 := Lagrange.eval_basis_self hi ht
    rw [hh, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht0), one_mul, one_smul]
  intro u hu hut
  have hh : p.eval (u : ℂ) = 0 := Lagrange.eval_basis_of_ne hut.symm hu
  rw [hh, zero_mul, zero_smul]

end MPOTensor
