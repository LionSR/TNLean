/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Bridge.Pivot

/-!
# Reflection of both ends of a bridge

An integral form of the construction behind arXiv:2212.09794v2,
Theorem 1.5. We retain a left inverse, with no division and no
genericity condition on the field.
-/

@[expose] public section

open Matrix
open scoped Kronecker
namespace TNLean.Network.Bridge

variable {R : Type*} [CommRing R]

section
variable {I J K O Z : Type*} [Fintype J] [Fintype K] [Fintype O]
  [Fintype Z] [DecidableEq I] [DecidableEq K] [DecidableEq Z]

/-- Recover the direct channel from the complementary one. -/
theorem recover (A : Matrix Z I R) (B : Matrix O Z R)
    (A' : Matrix J Z R) (B' : Matrix Z K R) (L : Matrix I Z R)
    (C : Matrix Z O R) (D : Matrix K Z R) (U : Matrix K J R)
    (ha : A' * A = 0) (hl : L * A = 1) (hb : C * B + B' * D = 1)
    (hu : U * (A' * B') = 1) :
    ∃ V : Matrix I O R, V * (B * A) = 1 := by
  let P := (1 : Matrix Z Z R) - B' * U * A'
  have hp : P * B' = 0 := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hu,
        Matrix.mul_one, sub_self]
  have hpa : P * A = A := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ha, Matrix.mul_zero, sub_zero]
  have hpb : P * (C * B) = P := by
    have H := congrArg (fun M ↦ P * M) hb
    rw [Matrix.mul_add, ← Matrix.mul_assoc P B', hp, Matrix.zero_mul, add_zero,
      Matrix.mul_one] at H
    exact H
  refine ⟨L * P * C, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ C B, Matrix.mul_assoc L P,
    hpb, Matrix.mul_assoc, hpa, hl]

end

variable {p q s t r m n : ℕ}

/-- The two-relay channel, in the orientation `p ⊗ s → q ⊗ t`. -/
def channel (A : Slices R r q p) (B : Slices R r s t) :
    Matrix (Fin q × Fin t) (Fin p × Fin s) R :=
  ∑ l, A l ⊗ₖ (B l)ᵀ

/-- Attainment by two integral tensors with a left inverse and with
identity minors suitable for another reflection. -/
def HasSplitInjection (R : Type*) [CommRing R] (r p q s t : ℕ) : Prop :=
  ∃ (A : Slices R r q p) (B : Slices R r s t)
    (D : Matrix (Fin p × Fin s) (Fin q × Fin t) R),
    IsBasic A ∧ IsBasic B ∧ D * channel A B = 1

private abbrev unit (R : Type*) [CommRing R] (n : ℕ) := (1 : Matrix (Fin n) (Fin n) R)

private def perm (r q s : ℕ) : (Fin r × Fin q) × Fin s ≃ Fin q × Fin r × Fin s where
  toFun x := (x.1.2, x.1.1, x.2)
  invFun x := ((x.2.1, x.1), x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem direct (A : Slices R r q p) (B : Slices R r s t) :
    (unit R q ⊗ₖ (vertical B)ᵀ).submatrix id (perm r q s) *
      (vertical A ⊗ₖ unit R s) = channel A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, channel,
    unit, perm, vertical, Matrix.one_apply, Matrix.sum_apply,
    mul_comm]

private theorem reflected (A : Slices R r m q) (B : Slices R r n s) :
    (horizontal A ⊗ₖ unit R s) *
      (unit R q ⊗ₖ (horizontal B)ᵀ).submatrix (perm r q s) id = channel A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, channel,
    unit, perm, horizontal, Matrix.one_apply, Matrix.sum_apply]

private theorem lift_left (A : Slices R r q p) (A' : Slices R r m q)
    (L : Matrix (Fin p) (Fin r × Fin q) R)
    (ha : horizontal A' * vertical A = (0 : Matrix (Fin m) (Fin p) R))
    (hl : L * vertical A = 1) (s : ℕ) :
    (horizontal A' ⊗ₖ unit R s) * (vertical A ⊗ₖ unit R s) = 0 ∧
    (L ⊗ₖ unit R s) * (vertical A ⊗ₖ unit R s) = 1 := by
  unfold unit
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, hl, Matrix.one_mul,
    zero_kronecker, one_kronecker_one]
  exact ⟨rfl, rfl⟩

private theorem lift_right (B : Slices R r s t) (B' : Slices R r n s)
    (C : Matrix (Fin t) (Fin r × Fin s) R) (D : Matrix (Fin r × Fin s) (Fin n) R)
    (hb : vertical B * C + D * horizontal B' = 1) (q : ℕ) :
    (unit R q ⊗ₖ Cᵀ).submatrix (perm r q s) id *
        (unit R q ⊗ₖ (vertical B)ᵀ).submatrix id (perm r q s) +
    (unit R q ⊗ₖ (horizontal B')ᵀ).submatrix (perm r q s) id *
        (unit R q ⊗ₖ Dᵀ).submatrix id (perm r q s) = 1 := by
  have H := congrArg Matrix.transpose hb
  rw [transpose_add, transpose_one, transpose_mul, transpose_mul] at H
  have eq {X Y Z : Type} [Fintype Y] (A : Matrix X Y R) (B : Matrix Y Z R)
      {U V : Type} (e : U → X) (f : V → Z) :
      A.submatrix e id * B.submatrix id f = (A * B).submatrix e f :=
    (Matrix.submatrix_mul A B e id f Function.bijective_id).symm
  unfold unit
  rw [eq, eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
  have h := congrArg (fun M ↦ M.submatrix (perm r q s) (perm r q s))
    (show (1 : Matrix (Fin q) (Fin q) R) ⊗ₖ (Cᵀ * (vertical B)ᵀ) +
        (1 : Matrix (Fin q) (Fin q) R) ⊗ₖ ((horizontal B')ᵀ * Dᵀ) = 1 by
      rw [← kronecker_add, H, one_kronecker_one])
  rw [submatrix_one_equiv] at h
  exact h

/-- Castling, preserving a left inverse. Both local arrays remain
ternary, and one can repeat the construction. -/
theorem HasSplitInjection.reflect (h : HasSplitInjection R r q m n s)
    (hp : p + m = r * q) (ht : t + n = r * s) (hr : 2 ≤ r) :
    HasSplitInjection R r p q s t := by
  obtain ⟨A', B', U, ha, hb, hu⟩ := h
  obtain ⟨A, L, _, hA, hz, hl, _⟩ := reflect_slices _ ha hp hr
  obtain ⟨B, C, D, hB, _, _, hsum⟩ := reflect_slices _ hb ht hr
  obtain ⟨h₁, h₂⟩ := lift_left A A' L hz hl s
  have h₃ := lift_right B B' C D hsum q
  rw [← reflected] at hu
  obtain ⟨V, hv⟩ := recover _ _ _ _ _ _ _ U h₁ h₂ h₃ hu
  exact ⟨A, B, V, hA, hB, by rw [← direct]; exact hv⟩

end TNLean.Network.Bridge
