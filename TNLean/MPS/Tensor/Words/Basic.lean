/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
import QICLean.Kraus.Blocking

/-!
# Word evaluation under a reindexing of the bond

Word evaluation of a matrix product tensor commutes with reindexing the bond along an
equivalence.

## Repeated words

`evalWord_replicate`, the elementary identity for evaluating a tensor on a
`List.replicate`-built word, now lives in `QICLean/Kraus/Blocking.lean`,
alongside the rest of the physical-blocking
word-evaluation layer. This file keeps the one matrix-product-vector
consequence, `mpv_const_eq_trace_pow`, which packages that identity as an
`mpv` statement.

## Word-factor identities for matrix product tensors

This file records the elementary extension of a one-letter matrix-factor identity
to a nonempty physical word.

## Moving a scalar grading through a matrix word
-/

@[expose] public section

open MPTensor

section

open scoped Matrix

namespace MPSTensor

/-- Matrix product tensor word evaluation commutes with reindexing along an equivalence. -/
lemma evalWord_reindex {α : Type*} {D : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ Fin D) (A : α → Matrix m m ℂ) :
    ∀ w : List α,
      Kraus.evalWord (fun i => (Matrix.reindex e e) (A i)) w =
        (Matrix.reindex e e) (Kraus.evalWord A w) := by
  classical
  intro w; induction w with
  | nil => simp [Kraus.evalWord]
  | cons _ _ ih =>
      simp only [Kraus.evalWord, ih]
      simp [Matrix.submatrix_mul_equiv]

end MPSTensor

end

section

open scoped Matrix
open Kraus (evalWord_replicate)

namespace MPSTensor

/-- A nonzero state of positive length has a nonzero letter.
Source: the nonzero state represented in PGVWC07, lines 1139--1169. -/
theorem exists_apply_ne_zero_of_mpv_ne_zero {d D N : ℕ} (A : MPSTensor d D) (hN : 0 < N)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv A σ ≠ 0) : ∃ i, A i ≠ 0 := by
  by_contra! hzero
  obtain ⟨σ, hσ⟩ := hnonzero
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact hσ (by simp [mpv, coeff, List.ofFn_succ, hzero])

/-- The MPV of a constant configuration is the trace of a matrix power. -/
lemma mpv_const_eq_trace_pow {α : Type*} {D : ℕ} (A : MPTensor α (Fin D)) (i : α) (L : ℕ) :
    mpv A (fun _ : Fin L => i) = Matrix.trace ((A i) ^ L) := by
  simp only [mpv, coeff, List.ofFn_const, evalWord_replicate]

end MPSTensor

end

section

namespace MPSTensor

/-- A letter-dependent scalar grading accumulates the product of its scalars along a word. -/
theorem mul_evalWord_of_mul_eq_smul_letter {α : Type*} {D : ℕ} (A : MPTensor α (Fin D))
    (G : Matrix (Fin D) (Fin D) ℂ) (c : α → ℂ)
    (hG : ∀ i, G * A i = c i • (A i * G)) :
    ∀ w : List α,
      G * Kraus.evalWord A w = (w.map c).prod • (Kraus.evalWord A w * G)
  | [] => by simp
  | i :: w => by
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hG, Matrix.smul_mul, Matrix.mul_assoc,
        mul_evalWord_of_mul_eq_smul_letter A G c hG w, Matrix.mul_smul, smul_smul,
        ← Matrix.mul_assoc, List.map_cons, List.prod_cons]

end MPSTensor

end
