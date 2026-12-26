/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Algebra.Combinatorics.IndexInduction

/-!
# The off-diagonal structure of a periodic block

An irreducible block of spectral radius one and period \(m\) is off-diagonal with respect to
\(m\) idempotents \(P_u\) of its bond space. Its matrix product vector is therefore the sum of
the \(m\) terms with coefficients \(\operatorname{tr}(P_uA^{\sigma})\), and the translation by
one site permutes these terms cyclically.

## Main results

* `MPSTensor.IsSpectrallyPeriodic.exists_cyclic_idempotents`.
* `MPSTensor.mpv_eq_sum_trace_mul_evalWord`, `MPSTensor.trace_mul_evalWord_comp_finRotate`.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 336--357.
-/

public section

open MPTensor
open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- **Off-diagonal structure of a periodic block.** An irreducible block of spectral radius one and
period `m` has `m` nonzero idempotents `P u` with `P u * P v = 0` for `u ≠ v`, `∑ u, P u = 1` and
`P u * A i = A i * P (u + 1)`, hence `A i = ∑ u, P u * A i * P (u + 1)`. They need not be Hermitian;
for a trace-preserving block they are, `exists_paper_cyclic_projectors_of_isPeriodic`.

Source: arXiv:1708.00029, `eq:Aoffdiag`, line 339. -/
theorem IsSpectrallyPeriodic.exists_cyclic_idempotents {D m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) :
    let _ : NeZero m := ⟨hA.period_pos.ne'⟩
    ∃ P : Fin m → Matrix (Fin D) (Fin D) ℂ,
      (∀ u v, P u * P v = if u = v then P u else 0) ∧ (∑ u, P u = 1) ∧ (∀ u, P u ≠ 0) ∧
      (∀ u i, P u * A i = A i * P (u + 1)) ∧ ∀ i, A i = ∑ u, P u * A i * P (u + 1) := by
  let : NeZero m := ⟨hA.period_pos.ne'⟩
  obtain ⟨σ, -, -, ⟨X, hX⟩, hB⟩ := hA.exists_isPeriodic_tpGauge
  obtain ⟨Q, hQ, hsum, hne, hshift⟩ := exists_paper_cyclic_projectors_of_isPeriodic _ hB
  have hinv : X.val * X⁻¹.val = 1 := X.mul_inv
  have hinv' : X⁻¹.val * X.val = 1 := X.inv_mul
  have hmul (M N : Matrix (Fin D) (Fin D) ℂ) :
      X⁻¹.val * M * X.val * (X⁻¹.val * N * X.val) = X⁻¹.val * (M * N) * X.val := by
    calc _ = X⁻¹.val * M * (X.val * X⁻¹.val) * N * X.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one, Matrix.mul_assoc X⁻¹.val]
  have hAi (i : α) : A i = X⁻¹.val * Kraus.tpGauge A σ i * X.val := by
    rw [hX]
    calc A i = X⁻¹.val * X.val * A i * (X⁻¹.val * X.val) := by
          rw [hinv', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hmulP (u v) : X⁻¹.val * Q u * X.val * (X⁻¹.val * Q v * X.val) =
      if u = v then X⁻¹.val * Q u * X.val else 0 := by
    rw [hmul]
    split_ifs with h
    · rw [← h, (hQ u).2]
    · rw [orthogonalProjection_mul_eq_zero_of_sum_eq_one Q hQ hsum h, Matrix.mul_zero,
        Matrix.zero_mul]
  have hsumP : ∑ u, X⁻¹.val * Q u * X.val = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, hinv']
  have hshiftP (u i) : X⁻¹.val * Q u * X.val * A i = A i * (X⁻¹.val * Q (u + 1) * X.val) := by
    rw [hAi, hmul, hmul, hshift]
  refine ⟨fun u ↦ X⁻¹.val * Q u * X.val, hmulP, hsumP, fun u h ↦ hne u ?_, hshiftP, fun i ↦ ?_⟩
  · calc Q u = X.val * (X⁻¹.val * Q u * X.val) * X⁻¹.val := by
          simp only [Matrix.mul_assoc, hinv, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = 0 := by
          rw [show X⁻¹.val * Q u * X.val = 0 from h, Matrix.mul_zero, Matrix.zero_mul]
  · simp only [Matrix.mul_assoc _ (A i), ← hshiftP]
    simp only [← Matrix.mul_assoc _ _ (A i), hmulP, ite_true, ← Finset.sum_mul, hsumP,
      Matrix.one_mul]

omit [Fintype α] in
/-- A resolution of the identity splits the matrix product vector into the terms
`σ ↦ tr (P u A^σ)`. Source: arXiv:1708.00029, lines 347--356. -/
theorem mpv_eq_sum_trace_mul_evalWord {ι : Type*} [Fintype ι] {D N : ℕ} (A : MPTensor α (Fin D))
    {P : ι → Matrix (Fin D) (Fin D) ℂ} (hP : ∑ u, P u = 1) (σ : Fin N → α) :
    mpv A σ = ∑ u, (P u * Kraus.evalWord A (List.ofFn σ)).trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hP, Matrix.one_mul, mpv, coeff]

omit [Fintype α] in
/-- **Translation permutes the terms of a periodic vector.** If `P u * A i = A i * P (u + 1)`, then
the translation by one site takes the term `σ ↦ tr (P u A^σ)` of the matrix product vector to the
term of `u + 1`.

Source: arXiv:1708.00029, line 357. -/
theorem trace_mul_evalWord_comp_finRotate {D m N : ℕ} [NeZero m] {A : MPTensor α (Fin D)}
    {P : Fin m → Matrix (Fin D) (Fin D) ℂ} (hP : ∀ u i, P u * A i = A i * P (u + 1))
    (u : Fin m) (σ : Fin (N + 1) → α) :
    (P (u + 1) * Kraus.evalWord A (List.ofFn (σ ∘ finRotate (N + 1)))).trace =
      (P u * Kraus.evalWord A (List.ofFn σ)).trace := by
  rw [ofFn_comp_finRotate, List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero,
    Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_cons, Kraus.evalWord_nil,
    Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.trace_mul_cycle]

end MPSTensor
