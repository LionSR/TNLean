/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.CoordinateBlockPinching
public import Mathlib.Analysis.Matrix.Order

/-!
# Order and coordinate block pinching

Pinching is unital and positive. A matrix inequality between block
diagonal operators is equivalent to all the inequalities on the
coordinate blocks. These facts permit independent estimates on physical
sectors with different particle counts.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι κ : Type*} [DecidableEq κ] (g : ι → κ) {A B : Matrix ι ι ℂ}

theorem coordinateBlockPinch_add (A B : Matrix ι ι ℂ) :
    coordinateBlockPinch g (A + B) = coordinateBlockPinch g A + coordinateBlockPinch g B := by
  ext i j
  by_cases h : g i = g j <;> simp [coordinateBlockPinch, h]

theorem coordinateBlockPinch_smul {R : Type*} [SMulZeroClass R ℂ] (r : R)
    (A : Matrix ι ι ℂ) :
    coordinateBlockPinch g (r • A) = r • coordinateBlockPinch g A := by
  ext i j
  by_cases h : g i = g j <;> simp [coordinateBlockPinch, h]

theorem coordinateBlockPinch_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    coordinateBlockPinch g (∑ a ∈ s, f a) = ∑ a ∈ s, coordinateBlockPinch g (f a) := by
  ext i j
  by_cases h : g i = g j <;> simp [coordinateBlockPinch, Matrix.sum_apply, h]

theorem coordinateBlockPinch_one [DecidableEq ι] :
    coordinateBlockPinch g (1 : Matrix ι ι ℂ) = 1 :=
  coordinateBlockPinch_eq_self _ fun _ _ h ↦ one_apply_ne (ne_of_apply_ne _ h)

theorem coordinateBlockPinch_submatrix {α : Type*} (f : α → ι) (A : Matrix ι ι ℂ) :
    coordinateBlockPinch (g ∘ f) (A.submatrix f f) =
      (coordinateBlockPinch g A).submatrix f f := rfl

variable [Fintype ι]

/-- A block diagonal right factor pulls out of pinching. -/
theorem coordinateBlockPinch_mul (A : Matrix ι ι ℂ)
    (hB : ∀ i j, g i ≠ g j → B i j = 0) :
    coordinateBlockPinch g (A * B) = coordinateBlockPinch g A * B := by
  ext i j
  rw [coordinateBlockPinch, Matrix.mul_apply, Matrix.mul_apply, ite_sum_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases h : g k = g j
  · simp [coordinateBlockPinch, h]
  simp [hB k j h]

private def inclusion [DecidableEq ι] (a : κ) : Matrix ι {i // g i = a} ℂ :=
  Matrix.of fun i j ↦ if i = j.val then 1 else 0

private theorem inclusion_block [DecidableEq ι] (A : Matrix ι ι ℂ) (a : κ) (i j : ι) :
    (inclusion g a * A.toSquareBlock g a * (inclusion g a)ᴴ) i j =
      if g i = a ∧ g j = a then A i j else 0 := by
  by_cases hj : g j = a
  · rw [Matrix.mul_apply, sum_eq_single_of_mem ⟨j, hj⟩ (mem_univ _)]
    · simp only [inclusion, conjTranspose_apply, of_apply, ↓reduceIte, star_one, mul_one,
        Matrix.mul_apply, toSquareBlock, toBlock_apply, hj, and_true]
      by_cases hi : g i = a
      · rw [sum_eq_single_of_mem ⟨i, hi⟩ (mem_univ _)]
        · simp [hi]
        intro x _ hx
        have hn : i ≠ x.val := fun h ↦ hx (Subtype.ext h.symm)
        simp [hn]
      refine (sum_eq_zero fun x _ ↦ ?_).trans (ite_eq_right hi).symm
      have hn : i ≠ x.val := fun h ↦ hi (h.symm ▸ x.property)
      simp [hn]
    intro x _ hx
    have hn : j ≠ x.val := fun h ↦ hx (Subtype.ext h.symm)
    simp [inclusion, hn]
  rw [ite_eq_right (fun h ↦ hj h.2), Matrix.mul_apply]
  refine sum_eq_zero fun x _ ↦ ?_
  have hn : j ≠ x.val := fun h ↦ hj (h.symm ▸ x.property)
  simp [inclusion, hn]

/-- Positivity of the pinched matrix follows from the diagonal blocks
alone. Entries connecting the blocks may be arbitrary. -/
theorem posSemidef_coordinateBlockPinch_of_blocks
    (h : ∀ a ∈ univ.image g, (A.toSquareBlock g a).PosSemidef) :
    (coordinateBlockPinch g A).PosSemidef := by
  classical
  have he : coordinateBlockPinch g A =
      ∑ a ∈ univ.image g, inclusion g a * A.toSquareBlock g a * (inclusion g a)ᴴ := by
    ext i j
    rw [Matrix.sum_apply, sum_eq_single_of_mem (g i) (mem_image_of_mem _ (mem_univ i))]
    · rw [inclusion_block]
      simp [coordinateBlockPinch, eq_comm]
    intro a _ ha
    rw [inclusion_block, ite_eq_right (fun h ↦ ha h.1.symm)]
  rw [he]
  exact posSemidef_sum _ fun a ha ↦ (h a ha).mul_mul_conjTranspose_same _

omit [Fintype ι] in
theorem PosSemidef.coordinateBlockPinch [Finite ι] (hA : A.PosSemidef) :
    (Matrix.coordinateBlockPinch g A).PosSemidef := by
  let := Fintype.ofFinite ι
  exact posSemidef_coordinateBlockPinch_of_blocks g fun _ _ ↦ hA.submatrix _

omit [Fintype ι] in
theorem coordinateBlockPinch_mono [Finite ι] (h : A ≤ B) :
    coordinateBlockPinch g A ≤ coordinateBlockPinch g B := by
  rw [Matrix.le_iff, ← coordinateBlockPinch_sub]
  exact (Matrix.le_iff.mp h).coordinateBlockPinch g

omit [Fintype ι] in
theorem submatrix_mono {m : Type*} (f : m → ι) (h : A ≤ B) :
    A.submatrix f f ≤ B.submatrix f f :=
  Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix f)

/-- **Order by blocks.** The two matrices need only agree outside
the diagonal blocks. -/
theorem le_iff_toSquareBlock (h : ∀ i j, g i ≠ g j → A i j = B i j) :
    A ≤ B ↔ ∀ a ∈ univ.image g, A.toSquareBlock g a ≤ B.toSquareBlock g a := by
  constructor
  · exact fun he _ _ ↦ submatrix_mono _ he
  intro hb
  rw [Matrix.le_iff, ← coordinateBlockPinch_eq_self g (A := B - A) (fun i j hn ↦ by
    rw [Matrix.sub_apply, h i j hn, sub_self])]
  exact posSemidef_coordinateBlockPinch_of_blocks g fun a ha ↦ Matrix.le_iff.mp (hb a ha)


variable {P : Matrix ι ι ℂ} [DecidableEq ι]

/-- Removing a reducing summand leaves exactly the compression to its
orthogonal complement. Self-adjointness of the product encodes that
the projection and the Hermitian operator commute. -/
theorem sub_mul_projection_eq (hA : A.IsHermitian) (hP : IsStarProjection P)
    (h : (A * P).IsHermitian) :
    A - A * P = star (1 - P) * A * (1 - P) := by
  have hc : P * A = A * P := by
    simpa only [conjTranspose_mul, hA.eq, hP.isSelfAdjoint.isHermitian.eq] using h.eq
  rw [hP.one_sub.isSelfAdjoint.star_eq, sub_mul, Matrix.one_mul, hc,
    Matrix.mul_sub, Matrix.mul_one, sub_mul, Matrix.mul_assoc, hP.isIdempotentElem.eq,
    sub_self, sub_zero]

omit [DecidableEq ι] in
/-- Every positive operator dominates each of its reducing summands. -/
theorem mul_projection_le (hA : 0 ≤ A) (hP : IsStarProjection P) (h : (A * P).IsHermitian) :
    A * P ≤ A := by
  classical
  rw [← sub_nonneg, sub_mul_projection_eq (nonneg_iff_posSemidef.mp hA).isHermitian hP h]
  simpa only [mul_zero, zero_mul] using star_left_conjugate_le_conjugate hA (1 - P)

/-- Upper contraction bound for the complementary compression. -/
theorem sub_mul_projection_le (hA : A.IsHermitian) (h₁ : A ≤ 1)
    (hP : IsStarProjection P) (h : (A * P).IsHermitian) :
    A - A * P ≤ 1 - P := by
  rw [sub_mul_projection_eq hA hP h]
  refine (star_left_conjugate_le_conjugate h₁ (1 - P)).trans_eq ?_
  rw [Matrix.mul_one, hP.one_sub.isSelfAdjoint.star_eq, hP.one_sub.isIdempotentElem.eq]

end Matrix
