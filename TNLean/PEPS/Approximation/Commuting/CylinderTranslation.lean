/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderJoin

/-!
# Translation and overlap of periodic constraints

The product of compatible tests is covariant under relabelling. In particular a
cylinder projection has translation-invariant expectation values at every size,
including sizes where no uniqueness is known. A second family may be compared to
the first by moving just some tests with a common unitary.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

section Joint

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X]
    {P : ι → Matrix X X ℂ} {Q : κ → Matrix X X ℂ}

/-- The product depends only on the set of tests. -/
theorem Compatible.joint_eq (h : Compatible P) (g : Compatible Q)
    (hp : ∀ i, ∃ j, P i = Q j) (hq : ∀ j, ∃ i, Q j = P i) :
    joint P = joint Q := by
  have hl : joint P * joint Q * 1 = joint P * 1 := by
    apply g.remove
    intro j
    obtain ⟨i, hi⟩ := hq j
    left
    rw [hi, h.mul_test]
  have hr : 1 * joint P * joint Q = 1 * joint Q := by
    apply h.remove
    intro i
    obtain ⟨j, hj⟩ := hp i
    right
    rw [hj, g.test_mul]
  simpa using (show joint P * 1 = 1 * joint Q by
    rw [← hl, ← hr, Matrix.mul_one, Matrix.one_mul])

/-- The moved tests and the original tests can be imposed simultaneously whenever
the motion has nonzero expectation on the original space. -/
theorem Compatible.overlap_of_move (h : Compatible P) (g : Compatible Q)
    {S : Matrix X X ℂ} (hs : Sᴴ * S = 1) (ht : trace (joint P * S) ≠ 0)
    (hm : ∀ j, ∃ i, Q j = P i ∨ S * Q j * Sᴴ = P i) :
    joint Q * joint P ≠ 0 := by
  have he : joint P * S * joint Q * joint P = joint P * S * joint P := by
    apply g.remove
    intro j
    obtain ⟨i, hi | hi⟩ := hm j
    · right
      rw [hi, h.test_mul]
    · left
      have hx : P i * S = S * Q j := by
        rw [← hi, Matrix.mul_assoc, hs, Matrix.mul_one]
      rw [Matrix.mul_assoc, ← hx, ← Matrix.mul_assoc, h.mul_test]
  intro hz
  rw [Matrix.mul_assoc, hz, Matrix.mul_zero] at he
  exact ht (by
    have he' := congrArg Matrix.trace he
    rw [trace_zero, trace_mul_cycle, h.isStarProjection.isIdempotentElem.eq] at he'
    exact he'.symm)

end Joint

variable {n r d : ℕ} [NeZero n] {Y α ι : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype ι] [Fintype α] [DecidableEq α]
    {P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ}

/-- Shift all columns by the same displacement. -/
def shift (x : ZMod n) (Y : Type*) : Equiv.Perm (ZMod n × Y) :=
  (Equiv.addLeft x).prodCongr (Equiv.refl Y)

omit [NeZero n] [Fintype Y] [DecidableEq Y] in
theorem columns_shift (hd : d ≤ n) (x y : ZMod n) :
    (columns hd (Y := Y) y).trans (shift x Y).toEmbedding = columns hd (x + y) := by
  ext1 a
  exact Prod.ext (add_assoc x y (a.1.val : ZMod n)).symm rfl

theorem shift_joint {hr : r ≤ n} (h : Compatible (ringTests hr P)) (x : ZMod n) :
    placeAlong (X := fun _ ↦ α) (shift x Y).toEmbedding (joint (ringTests hr P)) =
      joint (ringTests hr P) := by
  rw [← joint_place]
  apply (h.place _).joint_eq h
  · rintro ⟨y, i⟩
    exact ⟨(x + y, i), by rw [ringTests, ringTests, placeAlong_placeAlong, columns_shift]⟩
  · rintro ⟨y, i⟩
    exact ⟨(-x + y, i), by
      rw [ringTests, ringTests, placeAlong_placeAlong, columns_shift, add_neg_cancel_left]⟩

/-- Normalization is unnecessary for translation invariance. -/
theorem trace_shift_columns {hr : r ≤ n} (h : Compatible (ringTests hr P)) (hd : d ≤ n)
    (x : ZMod n) (A : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ) :
    trace (joint (ringTests hr P) * placeAlong (X := fun _ ↦ α) (columns hd 0) A) =
      trace (joint (ringTests hr P) * placeAlong (X := fun _ ↦ α) (columns hd x) A) := by
  let M := joint (ringTests hr P) * placeAlong (X := fun _ ↦ α) (columns hd 0) A
  have he : trace M = trace (placeAlong (X := fun _ ↦ α) (shift x Y).toEmbedding M) := by
    rw [placeAlong_equiv, reindex_apply, trace_submatrix_equiv]
  unfold M at he
  rwa [placeAlong_mul, shift_joint h, placeAlong_placeAlong, columns_shift, add_zero] at he

end TNLean.PEPS.CommutingTorus
