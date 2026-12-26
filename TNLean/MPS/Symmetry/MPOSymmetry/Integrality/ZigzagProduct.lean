/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Zigzag

/-!
# The zigzag identity of a product

Let the operator tensors `A` and `B` satisfy the zigzag identity with the constants `κ_A` and
`κ_B`, and let the ends of their strings be localized: `B⁽ⁿ⁾ X_B B⁽ⁿ⁾†` acts on the bond of `B` and
the first `k` sites, and `A⁽ⁿ⁾† Y_A A⁽ⁿ⁾` on the bond of `A` and the last `k` sites. For `n ≥ 2k`
these two operators commute, and therefore

`(A B) X_A X_B (A B)† Y_A Y_B (A B) = (A X_A A† Y_A A) (B X_B B† Y_B B) = κ_A κ_B A B`.

The product tensor satisfies the zigzag identity with the constant `κ_A κ_B`, although it is in
general reducible.

## Main results

* `MPOTensor.IsZigzag.mulTensor`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D₁ D₂ : ℕ}

/-- The tensor product of two bond matrices as a matrix on the bond of a product tensor. -/
def pairMatrix (X : Matrix (Fin D₁) (Fin D₁) ℂ) (X' : Matrix (Fin D₂) (Fin D₂) ℂ) :
    Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) ℂ :=
  (X ⊗ₖ X').submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem _root_.Matrix.conjTranspose_ampliate {Z S T : Type*} [DecidableEq T] (e : Z ≃ S × T)
    (M : Matrix S S ℂ) : (ampliate e M)ᴴ = ampliate e Mᴴ := by
  ext x y
  by_cases h : (e x).2 = (e y).2
  · simp [ampliate_apply, h]
  · simp [ampliate_apply, h, Ne.symm h]

theorem _root_.Matrix.ampliate_smul {Z S T : Type*} [DecidableEq T] (e : Z ≃ S × T) (c : ℂ)
    (M : Matrix S S ℂ) : ampliate e (c • M) = c • ampliate e M := by
  ext x y
  simp [ampliate_apply]

theorem ampliate_bondLeft_kronecker_one {S : Type*} [DecidableEq S]
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) :
    ampliate (bondLeft (Fin D₁) (Fin D₂) S) (X ⊗ₖ 1) = ampliate (Equiv.refl _) X := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [ampliate_apply, bondLeft, Equiv.coe_fn_mk, Equiv.refl_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hs : s = s' <;> simp [hb, hs]

/-- A matrix on the first bond commutes with the operators on the second bond and the sites. -/
theorem ampliate_bondLeft_commute {S : Type*} [Fintype S] [DecidableEq S]
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) (N : Matrix (Fin D₂ × S) (Fin D₂ × S) ℂ) :
    Commute (ampliate (bondLeft (Fin D₁) (Fin D₂) S) (X ⊗ₖ 1))
      (ampliate (bondRight _ _ _) N) := by
  have h : ampliate (bondRight (Fin D₁) (Fin D₂) S) N =
      ampliate ((Equiv.refl _).trans (Equiv.prodComm _ _)) N := rfl
  rw [Commute, SemiconjBy, ampliate_bondLeft_kronecker_one, h, ampliate_mul_ampliate_swap,
    ampliate_swap_mul_ampliate]

/-- A matrix on the second bond commutes with the operators on the first bond and the sites. -/
theorem ampliate_bondRight_commute {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Fin D₁ × S) (Fin D₁ × S) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ) :
    Commute (ampliate (bondLeft _ _ _) M)
      (ampliate (bondRight (Fin D₁) (Fin D₂) S) (Y ⊗ₖ 1)) := by
  let e : Fin D₁ × Fin D₂ × S ≃ (Fin D₁ × S) × Fin D₂ := bondLeft _ _ _
  have h1 : ampliate (bondRight (Fin D₁) (Fin D₂) S) (Y ⊗ₖ 1) =
      ampliate (e.trans (Equiv.prodComm _ _)) Y := by
    ext ⟨a, b, s⟩ ⟨a', b', s'⟩
    simp only [ampliate_apply, bondLeft, bondRight, e, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases ha : a = a' <;> by_cases hs : s = s' <;> simp [ha, hs]
  rw [Commute, SemiconjBy, h1, ampliate_mul_ampliate_swap, ampliate_swap_mul_ampliate]

/-- Operators on the first bond and the last sites commute with operators on the second bond and
the first sites. -/
theorem ampliate_commute_of_disjoint {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] (M : Matrix (Fin D₁ × T) (Fin D₁ × T) ℂ)
    (N : Matrix (Fin D₂ × S) (Fin D₂ × S) ℂ) :
    Commute (ampliate (bondLeft (Fin D₁) (Fin D₂) (S × T)) (ampliate (bondSnd _ _ _) M))
      (ampliate (bondRight _ _ _) (ampliate (bondFst _ _ _) N)) := by
  let e : Fin D₁ × Fin D₂ × S × T ≃ (Fin D₁ × T) × (Fin D₂ × S) :=
    { toFun := fun x => ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
      invFun := fun x => (x.1.1, x.2.1, x.2.2, x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ampliate (bondLeft _ _ _) (ampliate (bondSnd _ _ _) M) = ampliate e M := by
    ext x y
    simp only [ampliate_apply, e, bondLeft, bondSnd, Equiv.coe_fn_mk, Prod.ext_iff, ← ite_and]
  have h2 : ampliate (bondRight _ _ _) (ampliate (bondFst _ _ _) N) =
      ampliate (e.trans (Equiv.prodComm _ _)) N := by
    ext x y
    simp only [ampliate_apply, e, bondRight, bondFst, Equiv.coe_fn_mk, Prod.ext_iff, ← ite_and,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Equiv.prodAssoc_symm_apply]
  rw [Commute, SemiconjBy, h1, h2, ampliate_mul_ampliate_swap, ampliate_swap_mul_ampliate]

theorem pairMatrix_kronecker_one (X : Matrix (Fin D₁) (Fin D₁) ℂ)
    (X' : Matrix (Fin D₂) (Fin D₂) ℂ)
    (S : Type*) [Fintype S] [DecidableEq S] :
    (pairMatrix X X' ⊗ₖ (1 : Matrix S S ℂ)).submatrix (pairBond D₁ D₂ S) (pairBond D₁ D₂ S) =
      ampliate (bondLeft _ _ _) (X ⊗ₖ 1) * ampliate (bondRight _ _ _) (X' ⊗ₖ 1) := by
  have h : ampliate (bondRight (Fin D₁) (Fin D₂) S) (X' ⊗ₖ 1) =
      ampliate ((Equiv.refl _).trans (Equiv.prodComm _ _)) (X' ⊗ₖ 1) := rfl
  rw [ampliate_bondLeft_kronecker_one, h, ampliate_mul_ampliate_swap]
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp [pairMatrix, pairBond, mul_assoc]

/-- **The zigzag identity of a product.** -/
theorem IsZigzag.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X Y : Matrix (Fin D₁) (Fin D₁) ℂ} {X' Y' : Matrix (Fin D₂) (Fin D₂) ℂ} {κ κ' : ℂ}
    (hA : IsZigzag A X Y κ) (hB : IsZigzag B X' Y' κ') (hY : IsRightLocalized A Y)
    (hX' : IsLeftLocalized B X') :
    IsZigzag (mulTensor A B) (pairMatrix X X') (pairMatrix Y Y') (κ * κ') := by
  obtain ⟨k₁, h₁⟩ := hA
  obtain ⟨k₂, h₂⟩ := hB
  obtain ⟨k₃, h₃⟩ := hY
  obtain ⟨k₄, h₄⟩ := hX'.exists_forall_openGram_add
  refine ⟨max (max k₁ k₂) (k₄ + k₃), fun n hn => ?_⟩
  -- the two localized operators commute
  have hcomm : Commute (ampliate (bondLeft (Fin D₁) (Fin D₂) _) (openCogram A Y n))
      (ampliate (bondRight _ _ _) (openGram B X' n)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k₄ + m := ⟨n - k₄, by lia⟩
    let e : Fin D₁ × Fin D₂ × (Fin k₄ → Fin d) × (Fin m → Fin d) ≃
        Fin D₁ × Fin D₂ × (Fin (k₄ + m) → Fin d) :=
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Fin.appendEquiv k₄ m))
    have h := ampliate_commute_of_disjoint (D₁ := D₁) (D₂ := D₂) (S := Fin k₄ → Fin d)
      (T := Fin m → Fin d) (openCogram A Y m) (openGram B X' k₄)
    rw [← h₃ k₄ m (by lia), ← h₄ k₄ m le_rfl] at h
    have h' : (ampliate (bondLeft (Fin D₁) (Fin D₂) _) (openCogram A Y (k₄ + m)) *
        ampliate (bondRight _ _ _) (openGram B X' (k₄ + m))).submatrix e e =
        (ampliate (bondRight _ _ _) (openGram B X' (k₄ + m)) *
          ampliate (bondLeft _ _ _) (openCogram A Y (k₄ + m))).submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e]
      exact h
    exact (Matrix.reindex e.symm e.symm).injective h'
  -- the operators of the product in terms of those of the factors
  set P := pairBond D₁ D₂ (Fin n → Fin d)
  set a := ampliate (bondLeft (Fin D₁) (Fin D₂) (Fin n → Fin d)) (openOp A n) with ha
  set b := ampliate (bondRight (Fin D₁) (Fin D₂) (Fin n → Fin d)) (openOp B n) with hb
  set x := ampliate (bondLeft (Fin D₁) (Fin D₂) (Fin n → Fin d)) (X ⊗ₖ 1) with hx
  set x' := ampliate (bondRight (Fin D₁) (Fin D₂) (Fin n → Fin d)) (X' ⊗ₖ 1) with hx'
  set y := ampliate (bondLeft (Fin D₁) (Fin D₂) (Fin n → Fin d)) (Y ⊗ₖ 1) with hy
  set y' := ampliate (bondRight (Fin D₁) (Fin D₂) (Fin n → Fin d)) (Y' ⊗ₖ 1) with hy'
  have hA' : a * x * (aᴴ * y * a) = κ • a := by
    have h := congrArg (ampliate (bondLeft (Fin D₁) (Fin D₂) (Fin n → Fin d)))
      ((openGram_mul_eq A X Y n).symm.trans (h₁ n (by lia)))
    simpa only [openCogram, ampliate_mul, ampliate_smul, ← conjTranspose_ampliate] using h
  have hB' : b * x' * bᴴ * y' * b = κ' • b := by
    have h := congrArg (ampliate (bondRight (Fin D₁) (Fin D₂) (Fin n → Fin d))) (h₂ n (by lia))
    simpa only [openGram, ampliate_mul, ampliate_smul, ← conjTranspose_ampliate] using h
  have hc : Commute (aᴴ * y * a) (b * x' * bᴴ) := by
    simpa only [openGram, openCogram, ampliate_mul, ← conjTranspose_ampliate] using hcomm
  have hxb : Commute x b := ampliate_bondLeft_commute X _
  have hay : Commute a y' := ampliate_bondRight_commute _ Y'
  apply (Matrix.reindex P.symm P.symm).injective
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [openGram, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply]
  simp only [← Matrix.submatrix_mul_equiv _ _ _ P, ← Matrix.conjTranspose_submatrix,
    openOp_mulTensor, pairMatrix_kronecker_one, P]
  rw [Matrix.conjTranspose_mul]
  calc a * b * (x * x') * (bᴴ * aᴴ) * (y * y') * (a * b)
      = a * (b * x) * (x' * bᴴ) * (aᴴ * y) * (y' * a) * b := by simp only [Matrix.mul_assoc]
    _ = a * x * ((b * x' * bᴴ) * (aᴴ * y * a)) * y' * b := by
        rw [← hxb.eq, ← hay.eq]; simp only [Matrix.mul_assoc]
    _ = (a * x * (aᴴ * y * a)) * (b * x' * bᴴ * y' * b) := by
        rw [← hc.eq]; simp only [Matrix.mul_assoc]
    _ = (κ * κ') • (a * b) := by
        rw [hA', hB', Matrix.smul_mul, Matrix.mul_smul, smul_smul]

end MPOTensor
