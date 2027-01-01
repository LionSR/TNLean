/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# A radial blocking unitary from the Gram matrices of two frames

For a product-spin PEPS write its horizontal matrices as `K i * F * (E j)ᴴ`.
In the ordered-group example, `F` is left translation by the flag and
`K,E` are two orthogonal column families, individually of constant norm.
Their mutual overlaps need not vanish. If these overlaps respect copying
the grade and the two translation registers can be separated, one common
unitary implements the radial equation on both open legs.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Section 4.2.
* `docs/new-results/peps-radial-fusion.md`, Section 7.1, equations (9) and (10).
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker

namespace TNLean.PEPS.RadialGram

variable {Q P H G : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq P]
  [Fintype H] [DecidableEq H]

private theorem transport [Finite G] {ι κ : Type*} [Finite ι] [Finite κ]
    (X Y : ι → Matrix H G ℂ) (A B : κ → Matrix H G ℂ)
    (hX : ∀ i j, (Y i)ᴴ * Y j = (X i)ᴴ * X j)
    (hA : ∀ i j, (B i)ᴴ * B j = (A i)ᴴ * A j)
    (hAX : ∀ i j, (B i)ᴴ * Y j = (A i)ᴴ * X j) :
    ∃ W : Matrix H H ℂ, Wᴴ * W = 1 ∧ (∀ i, W * X i = Y i) ∧ ∀ i, W * A i = B i := by
  let pack (U : ι → Matrix H G ℂ) (V : κ → Matrix H G ℂ) :
      Matrix H ((ι ⊕ κ) × G) ℂ :=
    Matrix.of fun h p ↦ Sum.elim U V p.1 h p.2
  have he : (pack Y B)ᴴ * pack Y B = (pack X A)ᴴ * pack X A := by
    ext ⟨i, g⟩ ⟨j, k⟩
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg (fun M ↦ M g k) (hX i j)
      | inr j =>
        have h := congrArg Matrix.conjTranspose (hAX j i)
        rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
          conjTranspose_conjTranspose] at h
        exact congrArg (fun M ↦ M g k) h
    | inr i =>
      cases j with
      | inl j => exact congrArg (fun M ↦ M g k) (hAX i j)
      | inr j => exact congrArg (fun M ↦ M g k) (hA i j)
  obtain ⟨W, hw⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq _ _ he
  refine ⟨W.val, W.property.1, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext h g
    exact congrArg (fun M ↦ M h (Sum.inl i, g)) hw.symm
  · ext h g
    exact congrArg (fun M ↦ M h (Sum.inr i, g)) hw.symm

variable [Fintype G] [DecidableEq G]

private noncomputable def join (e : Q ↪ P) (K : Q × P → Matrix H G ℂ) (i : Q × P) :
    Matrix (H × H) (G × G) ℂ :=
  ∑ z, K (i.1, e z) ⊗ₖ K (z, i.2)

omit [DecidableEq H] [Fintype G] in
private theorem join_gram (e : Q ↪ P) (K : Q × P → Matrix H G ℂ) (s : ℂ)
    (h : ∀ i j, (K i)ᴴ * K j = if i = j then s • (1 : Matrix G G ℂ) else 0)
    (i j : Q × P) :
    (join e K i)ᴴ * join e K j =
      if i = j then ((Fintype.card Q : ℂ) * s * s) • 1 else 0 := by
  rcases i with ⟨l, b⟩
  rcases j with ⟨l', b'⟩
  simp only [join, Matrix.conjTranspose_sum, conjTranspose_kronecker,
    Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, h, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  have aux (x y : Q) : ((if x = y then s • (1 : Matrix G G ℂ) else 0) ⊗ₖ
      (if x = y then s • (1 : Matrix G G ℂ) else 0)) =
      if x = y then (s * s) • 1 else 0 := by
    split
    · rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    · rw [zero_kronecker]
  by_cases hl : l = l' <;> by_cases hb : b = b' <;>
    simp only [hl, hb, true_and, and_true, false_and, and_false,
      ite_false, ite_true, aux, zero_kronecker, kronecker_zero, Finset.sum_ite_eq',
      Finset.mem_univ, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc]

omit [DecidableEq H] in
private theorem frame_gram (e : Q ↪ P) (K : Q × P → Matrix H G ℂ) (s : ℂ)
    (R : Matrix (G × G) (G × G) ℂ) (hR : Rᴴ * R = 1)
    (h : ∀ i j, (K i)ᴴ * K j = if i = j then s • (1 : Matrix G G ℂ) else 0)
    (U : Matrix H G ℂ) (hU : Uᴴ * U = ((Fintype.card Q : ℂ) * s) • 1) (i j : Q × P) :
    ((K i ⊗ₖ U) * R)ᴴ * ((K j ⊗ₖ U) * R) = (join e K i)ᴴ * join e K j := by
  rw [join_gram e K s h, conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, h, hU]
  split
  · rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hR, mul_comm s]
  · rw [zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]

/-- One and the same unitary splits the radial product for every flag matrix
`F` that becomes `F ⊗ 1` in the relative coordinates `R`. The mixed Gram
hypothesis is a local identity on the smaller translation registers. -/
theorem exists_radial_unitary [Finite P] (e : Q ↪ P)
    (K : Q × Q → Matrix H G ℂ) (E : Q × P → Matrix H G ℂ) (s : ℂ)
    (R : Matrix (G × G) (G × G) ℂ) (hR : Rᴴ * R = 1)
    (hK : ∀ i j, (K i)ᴴ * K j = if i = j then s • (1 : Matrix G G ℂ) else 0)
    (hE : ∀ i j, (E i)ᴴ * E j = if i = j then (1 : Matrix G G ℂ) else 0)
    (hcross : ∀ (i : Q × Q) (j : Q × P),
      (∑ w, ∑ z, ((E (j.1, e w))ᴴ * K (i.1, z)) ⊗ₖ ((E (w, j.2))ᴴ * K (z, i.2))) =
        Rᴴ * (((E j)ᴴ * K i) ⊗ₖ 1) * R)
    (U V : Matrix H G ℂ) (hU : Uᴴ * U = ((Fintype.card Q : ℂ) * s) • 1)
    (hV : Vᴴ * V = (Fintype.card Q : ℂ) • 1) (hVU : Vᴴ * U = 1) :
    ∃ W : Matrix (H × H) (H × H) ℂ, Wᴴ * W = 1 ∧
      ∀ F : Matrix G G ℂ, R * (F ⊗ₖ F) * Rᴴ = F ⊗ₖ 1 →
      ∀ (i : Q × Q) (j : Q × P),
        W * (∑ z, ∑ w, (K (i.1, z) * F * (E (j.1, e w))ᴴ) ⊗ₖ
          (K (z, i.2) * F * (E (w, j.2))ᴴ)) * Wᴴ =
            (K i * F * (E j)ᴴ) ⊗ₖ (U * Vᴴ) := by
  let d : Q ↪ Q := Function.Embedding.refl Q
  have hx (j i) : ((E j ⊗ₖ V) * R)ᴴ * ((K i ⊗ₖ U) * R) = (join e E j)ᴴ * join d K i := by
    rw [conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, hVU, ← Matrix.mul_assoc,
      ← hcross]
    simp only [join, Matrix.conjTranspose_sum, conjTranspose_kronecker,
      Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, d, Function.Embedding.refl_apply]
    exact Finset.sum_comm
  obtain ⟨W, hW, hk, he⟩ := transport _ _ _ _
    (frame_gram d K s R hR hK U hU)
    (frame_gram e E 1 R hR (by simpa using hE) V (by simpa using hV)) hx
  refine ⟨W, hW, fun F hF i j ↦ ?_⟩
  have hj : (∑ z, ∑ w, (K (i.1, z) * F * (E (j.1, e w))ᴴ) ⊗ₖ
      (K (z, i.2) * F * (E (w, j.2))ᴴ)) =
      join d K i * (F ⊗ₖ F) * (join e E j)ᴴ := by
    simp only [join, Matrix.conjTranspose_sum, conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, d, Function.Embedding.refl_apply]
    exact Finset.sum_comm
  rw [hj, ← Matrix.mul_assoc W, ← Matrix.mul_assoc W, hk, Matrix.mul_assoc _ _ Wᴴ,
    ← conjTranspose_mul, he, conjTranspose_mul, Matrix.mul_assoc (_ ⊗ₖ _) R,
    ← Matrix.mul_assoc, Matrix.mul_assoc (_ ⊗ₖ _) (R * _), hF, conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul]

end TNLean.PEPS.RadialGram
