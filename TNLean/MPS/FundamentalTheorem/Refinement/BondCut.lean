/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
import QICLean.Channel.Schmidt.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The intermediate bond of a two-site tensor

Flatten the physical and virtual indices together. Passing to independent
bases on the two outer bonds preserves the minimum size of the bond across
the cut. In bases making each slice diagonal, this size is a sum of ranks.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {α β ν : Type*}

/-- A factorization through an intermediate virtual space of dimension \(r\).
The two physical alphabets may have different sizes. -/
def FitsBond (T : α → β → Matrix ν ν ℂ) (r : ℕ) : Prop :=
  ∃ (L : α → Matrix ν (Fin r) ℂ) (R : β → Matrix (Fin r) ν ℂ),
    ∀ a b, L a * R b = T a b

/-- The matrix at a two-site cut, keeping both outer bond indices free. -/
def flatten (T : α → β → Matrix ν ν ℂ) : Matrix (α × ν) (β × ν) ℂ :=
  Matrix.of fun i j ↦ T i.1 j.1 i.2 j.2

theorem fitsBond_iff [Finite β] [Finite ν] (T : α → β → Matrix ν ν ℂ) (r : ℕ) :
    FitsBond T r ↔ (flatten T).rank ≤ r := by
  constructor
  · rintro ⟨L, R, h⟩
    let A := Matrix.of fun (i : α × ν) j ↦ L i.1 i.2 j
    let B := Matrix.of fun i (j : β × ν) ↦ R j.1 i j.2
    have he : flatten T = A * B := by
      ext ⟨a, x⟩ ⟨b, y⟩
      exact congrArg (fun M ↦ M x y) (h a b).symm
    rw [he]
    simpa using (rank_mul_le_left A B).trans A.rank_le_card_width
  · intro h
    obtain ⟨A, B, he⟩ := exists_mul_eq_of_rank_le _ h
    refine ⟨fun a ↦ A.submatrix (Prod.mk a) id, fun b ↦ B.submatrix id (Prod.mk b),
      fun a b ↦ ?_⟩
    ext x y
    exact congrArg (fun M ↦ M (a, x) (b, y)) he

private theorem rank_blocks [Fintype ν] [DecidableEq ν] [Finite β] (M : ν → Matrix α β ℂ) :
    (blockDiagonal M).rank = ∑ x, (M x).rank := by
  classical
  let := Fintype.ofFinite β
  let T := (blockDiagonal M).mulVecLin
  let S (x : ν) := (M x).mulVecLin
  have he (v : β × ν → ℂ) (a : α) (x : ν) :
      T v (a, x) = S x (fun b ↦ v (b, x)) a := by
    simp [T, S, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]
  let L : T.range →ₗ[ℂ] ∀ x, (S x).range :=
    { toFun := fun v x ↦ ⟨fun a ↦ v.val (a, x), by
        obtain ⟨v, w, rfl⟩ := v
        exact ⟨fun b ↦ w (b, x), funext fun a ↦ (he w a x).symm⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro v w h
      exact Subtype.ext (funext fun ⟨a, x⟩ ↦ congrFun (congrArg Subtype.val (congrFun h x)) a)
    · intro v
      choose w hw using fun x ↦ (v x).property
      let u (i : β × ν) := w i.2 i.1
      refine ⟨T.rangeRestrict u, funext fun x ↦ Subtype.ext (funext fun a ↦ ?_)⟩
      exact (he u a x).trans (congrFun (hw x) a)
  have h := (LinearEquiv.ofBijective L hL).finrank_eq
  rw [Module.finrank_pi_fintype] at h
  simpa only [T, S, finrank_range_mulVecLin] using h

variable [Fintype ν]

/-- Moving the two external legs cannot increase the intermediate bond. -/
theorem FitsBond.mul {T : α → β → Matrix ν ν ℂ} {r : ℕ} (h : FitsBond T r)
    (U V : Matrix ν ν ℂ) : FitsBond (fun a b ↦ U * T a b * V) r := by
  obtain ⟨L, R, h⟩ := h
  refine ⟨fun a ↦ U * L a, fun b ↦ R b * V, fun a b ↦ ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U, h]

/-- **Exact cut formula.** In diagonal bases every virtual label costs
one bond state per independent Schmidt component of its physical vector. -/
theorem fitsBond_iff_sum_rank [Finite β] [DecidableEq ν]
    {T : α → β → Matrix ν ν ℂ} {U V : Matrix ν ν ℂ} (hu : IsUnit U) (hv : IsUnit V)
    (M : ν → Matrix α β ℂ)
    (h : ∀ a b, U * T a b * V = diagonal fun x ↦ M x a b) (r : ℕ) :
    FitsBond T r ↔ ∑ x, (M x).rank ≤ r := by
  have he : flatten (fun a b ↦ U * T a b * V) = blockDiagonal M := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [flatten, h, diagonal_apply, blockDiagonal_apply]
  rw [← rank_blocks M, ← he, ← fitsBond_iff]
  refine ⟨fun hT ↦ hT.mul U V, fun hT ↦ ?_⟩
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul_cancel_left] using
    hT.mul (↑U⁻¹) (↑V⁻¹)

end MPSTensor.LayerCut
