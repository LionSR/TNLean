/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import QICLean.Algebra.Polynomial.NewtonGirard
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traces on the common words of two tensors with the same matrix product vectors

Two tensors `A` and `B` on the same physical alphabet define two representations of the words
in the alphabet.  The span of the pairs \((A_w, B_w)\) over the nonempty words \(w\) is closed
under multiplication, and when `A` and `B` have the same matrix product vectors at every
positive length the two components of every element of the span have the same trace.  Since
the traces of the powers of a complex matrix determine its characteristic polynomial, an
element whose second component vanishes has a nilpotent first component.  Hence the trace of
the first component, cut down by any matrix commuting with `A`, depends on the second component
only; and it is a natural number when the second component is idempotent.

This is the part of the comparison of two tensors with equal matrix product vectors that
needs no canonical form: it compares the characters of the two representations on each
invariant summand of the first.

## Main definitions

* `MPTensor.wordPairs` : the span of the pairs \((A_w, B_w)\) over the nonempty words.

## Main results

* `Matrix.isNilpotent_of_forall_trace_pow_eq_zero` : a complex matrix all of whose positive
  powers are traceless is nilpotent.
* `Matrix.exists_nat_trace_eq_of_isNilpotent_mul_self_sub` : a complex matrix that is idempotent
  up to a nilpotent matrix has a natural number as trace.
* `MPTensor.SameMPV₂Pos.trace_fst_eq_trace_snd` : equality of the two traces on `wordPairs`.
* `MPTensor.SameMPV₂Pos.isNilpotent_fst` : a vanishing second component forces a nilpotent
  first component.
* `MPTensor.SameMPV₂Pos.trace_mul_fst_eq_zero`,
  `MPTensor.SameMPV₂Pos.exists_nat_trace_mul_fst`,
  `MPTensor.SameMPV₂Pos.exists_nat_trace_sub_trace_mul_fst` : the traces cut down by an
  idempotent commuting with `A`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex matrix all of whose positive powers are traceless is nilpotent. -/
theorem isNilpotent_of_forall_trace_pow_eq_zero (M : Matrix n n ℂ)
    (h : ∀ k : ℕ, 0 < k → (M ^ k).trace = 0) : IsNilpotent M := by
  have hchar : M.charpoly = (0 : Matrix n n ℂ).charpoly :=
    charpoly_eq_of_forall_trace_pow_eq M 0 fun k hk ↦ by
      rw [h k hk, zero_pow hk.ne', trace_zero]
  refine ⟨Fintype.card n, ?_⟩
  have := aeval_self_charpoly M
  rwa [hchar, charpoly_zero, map_pow, Polynomial.aeval_X] at this

/-- An eigenvalue of a complex matrix `M` for which `M * M - M` is nilpotent is zero or one. -/
theorem eq_zero_or_eq_one_of_mem_spectrum {M : Matrix n n ℂ} (hM : IsNilpotent (M * M - M))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) : μ = 0 ∨ μ = 1 := by
  obtain ⟨r, hr⟩ := hM
  have hmem := spectrum.subset_polynomial_aeval M
    ((Polynomial.X * Polynomial.X - Polynomial.X) ^ r : Polynomial ℂ) ⟨μ, hμ, rfl⟩
  simp only [map_pow, map_sub, map_mul, Polynomial.aeval_X, hr, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hmem
  have hzero : (μ * μ - μ) ^ r = 0 := by
    by_contra hne
    rw [spectrum.mem_iff, sub_zero] at hmem
    exact hmem ((isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ (Matrix n n ℂ)))
  have : μ * (μ - 1) = 0 := by
    have := eq_zero_of_pow_eq_zero hzero
    linear_combination this
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- A complex matrix that is idempotent up to a nilpotent matrix has a natural number as its
trace: the multiplicity of its eigenvalue one. -/
theorem exists_nat_trace_eq_of_isNilpotent_mul_self_sub {M : Matrix n n ℂ}
    (hM : IsNilpotent (M * M - M)) : ∃ k : ℕ, M.trace = k := by
  rw [trace_eq_sum_roots_charpoly]
  have hroots : ∀ μ ∈ M.charpoly.roots, μ = 0 ∨ μ = 1 := fun μ hμ ↦
    eq_zero_or_eq_one_of_mem_spectrum hM
      (mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ))
  generalize M.charpoly.roots = s at hroots
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons μ s ih =>
    obtain ⟨k, hk⟩ := ih fun ν hν ↦ hroots ν (Multiset.mem_cons_of_mem hν)
    rcases hroots μ (Multiset.mem_cons_self μ s) with rfl | rfl
    · exact ⟨k, by simp [hk]⟩
    · exact ⟨k + 1, by simp [hk, add_comm]⟩

end Matrix

namespace MPTensor

variable {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The span of the pairs `(A_w, B_w)` of the two evaluations of a nonempty word `w`. -/
def wordPairs (A : MPTensor α β) (B : MPTensor α γ) :
    Submodule ℂ (Matrix β β ℂ × Matrix γ γ ℂ) :=
  Submodule.span ℂ
    {X | ∃ w : List α, w ≠ [] ∧ X = (Kraus.evalWord A w, Kraus.evalWord B w)}

variable {A : MPTensor α β} {B : MPTensor α γ}

/-- The pair of the two matrices at a letter lies in `wordPairs`. -/
lemma letter_mem_wordPairs (A : MPTensor α β) (B : MPTensor α γ) (x : α) :
    (A x, B x) ∈ wordPairs A B :=
  Submodule.subset_span ⟨[x], by simp, by simp [Kraus.evalWord]⟩

/-- `wordPairs` is closed under multiplication. -/
lemma mul_mem_wordPairs {X Y : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B)
    (hY : Y ∈ wordPairs A B) : X * Y ∈ wordPairs A B := by
  have hle : wordPairs A B * wordPairs A B ≤ wordPairs A B := by
    rw [wordPairs, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨w ++ w', by simp [hw], by simp [Kraus.evalWord_append]⟩
  exact hle (Submodule.mul_mem_mul hX hY)

/-- `wordPairs` is closed under positive powers. -/
lemma pow_succ_mem_wordPairs {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B)
    (k : ℕ) : X ^ (k + 1) ∈ wordPairs A B := by
  induction k with
  | zero => simpa using hX
  | succ k ih => rw [pow_succ]; exact mul_mem_wordPairs ih hX

/-- A matrix commuting with every matrix of `A` commutes with the first component of every
element of `wordPairs A B`. -/
lemma commute_fst_of_mem_wordPairs {π : Matrix β β ℂ} (hπ : ∀ x, Commute π (A x))
    {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B) : Commute π X.1 := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨w, -, rfl⟩ := hX
    induction w with
    | nil => simp [Kraus.evalWord]
    | cons x w ih => simpa [Kraus.evalWord] using (hπ x).mul_right ih
  | zero => simp
  | add X Y _ _ hX hY => exact hX.add_right hY
  | smul c X _ hX => exact hX.smul_right c

/-- If `A` and `B` have the same matrix product vectors at positive lengths, the two components
of every element of `wordPairs A B` have the same trace. -/
theorem SameMPV₂Pos.trace_fst_eq_trace_snd (h : SameMPV₂Pos A B)
    {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B) : X.1.trace = X.2.trace := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨w, hw, rfl⟩ := hX
    simpa [mpv, coeff] using h w.length (List.length_pos_iff.mpr hw) w.get
  | zero => simp
  | add X Y _ _ hX hY => simp [hX, hY]
  | smul c X _ hX => simp [hX]

/-- If `A` and `B` have the same matrix product vectors at positive lengths, an element of
`wordPairs A B` with vanishing second component has a nilpotent first component. -/
theorem SameMPV₂Pos.isNilpotent_fst (h : SameMPV₂Pos A B)
    {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B) (hX₂ : X.2 = 0) :
    IsNilpotent X.1 := by
  refine Matrix.isNilpotent_of_forall_trace_pow_eq_zero _ fun k hk ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have := h.trace_fst_eq_trace_snd (pow_succ_mem_wordPairs hX k)
  simpa [Prod.pow_fst, Prod.pow_snd, hX₂] using this

/-- The trace of the first component of an element of `wordPairs A B` with vanishing second
component vanishes after multiplication by any matrix commuting with `A`. -/
theorem SameMPV₂Pos.trace_mul_fst_eq_zero (h : SameMPV₂Pos A B) {π : Matrix β β ℂ}
    (hπ : ∀ x, Commute π (A x)) {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B)
    (hX₂ : X.2 = 0) : (π * X.1).trace = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent
    ((commute_fst_of_mem_wordPairs hπ hX).isNilpotent_mul_left
      (h.isNilpotent_fst hX hX₂))).eq_zero

/-- For an idempotent `π` commuting with `A` and an element `X` of `wordPairs A B` with
idempotent second component, `π * X.1` is idempotent up to a nilpotent matrix. -/
theorem SameMPV₂Pos.isNilpotent_mul_mul_fst_sub_fst (h : SameMPV₂Pos A B) {π : Matrix β β ℂ}
    (hπ : ∀ x, Commute π (A x)) {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B)
    (hX₂ : X.2 * X.2 = X.2) : IsNilpotent (π * (X.1 * X.1 - X.1)) := by
  have hmem : X * X - X ∈ wordPairs A B := sub_mem (mul_mem_wordPairs hX hX) hX
  exact (commute_fst_of_mem_wordPairs hπ hmem).isNilpotent_mul_left
    (h.isNilpotent_fst hmem (by simp [hX₂]))

/-- For an idempotent `π` commuting with `A` and an element `X` of `wordPairs A B` with
idempotent second component, the trace of `π * X.1` is a natural number. -/
theorem SameMPV₂Pos.exists_nat_trace_mul_fst (h : SameMPV₂Pos A B) {π : Matrix β β ℂ}
    (hπ : ∀ x, Commute π (A x)) (hππ : π * π = π) {X : Matrix β β ℂ × Matrix γ γ ℂ}
    (hX : X ∈ wordPairs A B) (hX₂ : X.2 * X.2 = X.2) : ∃ k : ℕ, (π * X.1).trace = k := by
  refine Matrix.exists_nat_trace_eq_of_isNilpotent_mul_self_sub ?_
  have hc : X.1 * π = π * X.1 := (commute_fst_of_mem_wordPairs hπ hX).eq.symm
  have heq : π * X.1 * (π * X.1) - π * X.1 = π * (X.1 * X.1 - X.1) := by
    rw [mul_assoc, ← mul_assoc X.1, hc, mul_assoc, ← mul_assoc, hππ, mul_sub]
  rw [heq]
  exact h.isNilpotent_mul_mul_fst_sub_fst hπ hX hX₂

/-- For an idempotent `π` commuting with `A` and an element `X` of `wordPairs A B` with
idempotent second component, the trace of `π * X.1` is at most the trace of `π`: the difference
is a natural number. -/
theorem SameMPV₂Pos.exists_nat_trace_sub_trace_mul_fst (h : SameMPV₂Pos A B)
    {π : Matrix β β ℂ} (hπ : ∀ x, Commute π (A x)) (hππ : π * π = π)
    {X : Matrix β β ℂ × Matrix γ γ ℂ} (hX : X ∈ wordPairs A B) (hX₂ : X.2 * X.2 = X.2) :
    ∃ k : ℕ, π.trace - (π * X.1).trace = k := by
  rw [← Matrix.trace_sub]
  refine Matrix.exists_nat_trace_eq_of_isNilpotent_mul_self_sub ?_
  have hc : X.1 * π = π * X.1 := (commute_fst_of_mem_wordPairs hπ hX).eq.symm
  have h₁ : π * X.1 * π = π * X.1 := by rw [mul_assoc, hc, ← mul_assoc, hππ]
  have h₂ : π * X.1 * (π * X.1) = π * (X.1 * X.1) := by
    rw [mul_assoc, ← mul_assoc X.1, hc, mul_assoc, ← mul_assoc, hππ]
  have heq : (π - π * X.1) * (π - π * X.1) - (π - π * X.1) = π * (X.1 * X.1 - X.1) := by
    rw [sub_mul, mul_sub, mul_sub, hππ, ← mul_assoc, hππ, h₁, h₂, mul_sub]
    abel
  rw [heq]
  exact h.isNilpotent_mul_mul_fst_sub_fst hπ hX hX₂

end MPTensor
