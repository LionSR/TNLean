/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs

/-!
# Inserting disjoint blocks on a ring

An unmarked site has weight \(E\). A mark of weight \(P\) occupies \(m\) sites and
must be followed by \(m-1\) zeros. A deterministic counter enforces the separation
even across the closing edge. No divisibility condition on the ring length occurs.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.Dicke.Delay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) [NeZero m] (E P : Matrix ι ι ℂ)

/-- The counter records the number of sites left to skip. -/
def advance (i : Fin m) (a : Fin 2) : Fin m :=
  if i = 0 ∧ a = 1 then ⟨m - 1, by have := NeZero.pos m; omega⟩ else
    ⟨i.val - 1, by omega⟩

/-- A second mark inside a previously marked block has weight zero. -/
def weight {m : ℕ} [NeZero m] (i : Fin m) (a : Fin 2) : Matrix ι ι ℂ :=
  if i = 0 then if a = 0 then E else P else if a = 0 then 1 else 0

/-- A translation-invariant tensor that reads a mark and skips the rest of its block. -/
def tensor : MPTensor (Fin 2) (Fin m × ι) :=
  fun a i j ↦ if advance m i.1 a = j.1 then weight E P i.1 a i.2 j.2 else 0

/-- The submatrix for a prescribed pair of initial and final counter values. -/
def block (i j : Fin m) (w : List (Fin 2)) : Matrix ι ι ℂ :=
  (Kraus.evalWord (tensor m E P) w).submatrix (Prod.mk i) (Prod.mk j)

private lemma block_cons (i j : Fin m) (a : Fin 2) (w : List (Fin 2)) :
    block m E P i j (a :: w) =
      weight E P i a * block m E P (advance m i a) j w := by
  ext x y
  simp only [block, Matrix.submatrix_apply, Kraus.evalWord_cons, Matrix.mul_apply,
    Fintype.sum_prod_type, tensor, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The contribution starting and ending with no sites left to skip. -/
def segment (w : List (Fin 2)) : Matrix ι ι ℂ :=
  block m E P 0 0 w

theorem segment_nil : segment m E P [] = 1 := by
  ext x y
  simp [segment, block, Matrix.one_apply]

theorem segment_zero (w : List (Fin 2)) :
    segment m E P (0 :: w) = E * segment m E P w := by
  rw [segment, block_cons]
  have ha : advance m 0 0 = 0 := by ext; simp [advance]
  simp [weight, ha, segment]

private lemma skip (i : Fin m) (w : List (Fin 2)) :
    block m E P i 0 w =
      if i.val ≤ w.length ∧ (w.take i.val).count 1 = 0 then
        segment m E P (w.drop i.val) else 0 := by
  induction w generalizing i with
  | nil =>
    by_cases hi : i = 0
    · subst i
      simp [segment]
    · have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      ext x y
      simp [block, hi, hv]
  | cons a w ih =>
    by_cases hi : i = 0
    · subst i
      simp [segment]
    have hv : i.val = (i.val - 1) + 1 := by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega
    rw [block_cons, ih, hv, List.take_succ_cons, List.drop_succ_cons, List.length_cons]
    match a with
    | 0 => simp [weight, advance, hi]
    | 1 => simp [weight, hi]

theorem segment_one (w : List (Fin 2)) :
    segment m E P (1 :: w) =
      if m - 1 ≤ w.length ∧ (w.take (m - 1)).count 1 = 0 then
        P * segment m E P (w.drop (m - 1)) else 0 := by
  rw [segment, block_cons, skip]
  simp [weight, advance, mul_ite]

/-- A leading mark forces the initial counter to be zero. This fixes the cut when
taking a trace and enforces separation around the whole ring. -/
theorem trace_one (w : List (Fin 2)) :
    (Kraus.evalWord (tensor m E P) (1 :: w)).trace = (segment m E P (1 :: w)).trace := by
  have he : (Kraus.evalWord (tensor m E P) (1 :: w)).trace =
      ∑ i, (block m E P i i (1 :: w)).trace := by
    simp only [Matrix.trace, Fintype.sum_prod_type, block, Matrix.diag_apply,
      Matrix.submatrix_apply]
  rw [he, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rfl
  · intro i _ hi
    rw [block_cons]
    simp [weight, hi]

end MPSTensor.Dicke.Delay
