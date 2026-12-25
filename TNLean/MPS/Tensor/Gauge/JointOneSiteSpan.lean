/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge

/-!
# Simultaneous one-site span under multiplication of the blocks

The one-site word-tuple span is the span of the simultaneous letters. Multiplying every block on
the left by a matrix with a right inverse and on the right by a matrix with a left inverse preserves
this span.
The block labels and their common physical alphabet remain unchanged.

Source: GLM23, arXiv:2203.12563, Section 5, lines 1695–1777.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {d r : ℕ} {dim smallDim : Fin r → ℕ}

/-- At length one, simultaneous word spanning is simultaneous letter spanning.
Source: arXiv:2203.12563, Section 5, lines 1695–1704. -/
theorem wordTupleSpanTop_one_iff
    (A : (x : Fin r) → MPTensor α (Fin (dim x))) :
    WordTupleSpanTop A 1 ↔
      Submodule.span ℂ (Set.range fun i => fun x => A x i) = ⊤ := by
  have h : Set.range (wordTuple A 1) = Set.range (fun i => fun x => A x i) := by
    ext X
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, ?_⟩
      funext x
      simp [wordTuple, List.ofFn_succ, Kraus.evalWord]
    · rintro ⟨i, rfl⟩
      refine ⟨fun _ => i, ?_⟩
      funext x
      simp [wordTuple, List.ofFn_succ, Kraus.evalWord]
  simp only [WordTupleSpanTop, h]

/-- A family spanning simultaneously at one site has a letter as soon as one of its bond
dimensions is positive. -/
theorem pos_of_wordTupleSpanTop_one {A : ∀ x, MPSTensor d (dim x)}
    (hSpan : WordTupleSpanTop A 1) (x : Fin r) (hDx : 0 < dim x) : 0 < d := by
  by_contra hd
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
  have htop := (wordTupleSpanTop_one_iff A).mp hSpan
  rw [Set.range_eq_empty _, Submodule.span_empty] at htop
  have hmem : Pi.single x (1 : Matrix (Fin (dim x)) (Fin (dim x)) ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (htop.symm ▸ Submodule.mem_top)
  simpa using congrFun (congrFun (congrFun hmem x) ⟨0, hDx⟩) ⟨0, hDx⟩

/-- If the letters of a family `A` span the product of the block matrix algebras, then so do the
letters `L_x A_x^i R_x`, when every `L_x` has a right inverse and every `R_x` a left inverse. The
matrices may be rectangular: this covers compression by an inverse pair, invertible insertions on
one bond, and changes of gauge.
Source: arXiv:2203.12563, Section 5, lines 1695–1777. -/
theorem wordTupleSpanTop_one_of_mul_mul {A : (x : Fin r) → MPTensor α (Fin (dim x))}
    (hA : WordTupleSpanTop A 1)
    {L R' : (x : Fin r) → Matrix (Fin (smallDim x)) (Fin (dim x)) ℂ}
    {L' R : (x : Fin r) → Matrix (Fin (dim x)) (Fin (smallDim x)) ℂ}
    (hL : ∀ x, L x * L' x = 1) (hR : ∀ x, R' x * R x = 1) :
    WordTupleSpanTop (fun x i ↦ L x * A x i * R x) 1 := by
  rw [wordTupleSpanTop_one_iff] at hA ⊢
  refine Submodule.eq_top_iff'.mpr fun X ↦ ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (Submodule.eq_top_iff'.mp hA fun x ↦ L' x * X x * R' x)
  refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, funext fun x ↦ ?_⟩
  have hx := congrArg (fun Y ↦ L x * Y x * R x) hc
  have hcomp : L x * (L' x * X x * R' x) * R x = X x := by
    rw [show L x * (L' x * X x * R' x) * R x = L x * L' x * X x * (R' x * R x) by
      simp only [Matrix.mul_assoc], hL, hR, Matrix.one_mul, Matrix.mul_one]
  rw [← hcomp, ← hx]
  simp [Finsupp.sum, Matrix.mul_sum, Matrix.sum_mul]

end MPSTensor
