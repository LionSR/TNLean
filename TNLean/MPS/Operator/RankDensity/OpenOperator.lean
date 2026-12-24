/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Product.OperatorProduct
public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The open operator of a matrix product operator tensor

The open operator of length `n` of an operator tensor `A` with bond space `V` and on-site space
`H` is the matrix `A⁽ⁿ⁾` on `V ⊗ H^{⊗n}` whose rows are the left bond index and the ket
configuration, and whose columns are the right bond index and the bra configuration. Its entries
are the entries of the words of `A`. On `V ⊗ H^{⊗n} ⊗ H^{⊗m}`,

`A⁽ⁿ⁺ᵐ⁾ = (A⁽ⁿ⁾ ⊗ 1) (1 ⊗ A⁽ᵐ⁾)`,

where the first factor acts on the bond and the first `n` sites and the second on the bond and the
last `m` sites. The open operator of the product of two tensors is the product of the open
operators, each acting on its own bond space.

This file proves these identities and the Frobenius rank inequality, from which the rank of the
open operators is estimated in `TNLean/MPS/Operator/RankDensity/Basic.lean`.

## Main definitions

* `MPOTensor.openOp`: the open operator.
* `Matrix.ampliate`: a matrix acting on one of two complementary factors.

## Main results

* `Matrix.rank_mul_add_rank_mul_le`: the Frobenius inequality
  `rank (A B) + rank (B C) ≤ rank B + rank (A B C)`.
* `MPOTensor.openOp_add`: concatenation of chains.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

variable {K l m n o : Type*} [Field K] [Fintype m] [Fintype n] [Finite o]

/-- **The Frobenius rank inequality** `rank (A B) + rank (B C) ≤ rank B + rank (A B C)`. -/
theorem rank_mul_add_rank_mul_le (A : Matrix l m K) (B : Matrix m n K) (C : Matrix n o K) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank := by
  have := Fintype.ofFinite o
  have key : ∀ V : Submodule K (m → K), Module.finrank K (V.map A.mulVecLin) +
      Module.finrank K (LinearMap.ker (A.mulVecLin.domRestrict V)) = Module.finrank K V :=
    fun V => by
      rw [← LinearMap.range_domRestrict]
      exact (A.mulVecLin.domRestrict V).finrank_range_add_finrank_ker
  have h1 := key (LinearMap.range B.mulVecLin)
  have h2 := key (LinearMap.range (B * C).mulVecLin)
  rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin] at h1 h2
  rw [← Matrix.mul_assoc] at h2
  have hle : LinearMap.range (B * C).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have h3 : Module.finrank K
        (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range (B * C).mulVecLin))) ≤
      Module.finrank K
        (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range B.mulVecLin))) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (Submodule.inclusion hle).restrict fun x hx => by simpa using hx)
      fun x y h => Subtype.ext (Submodule.inclusion_injective hle (congrArg Subtype.val h))
  lia

/-- The rank of a sum of matrices is at most the sum of the ranks. -/
theorem rank_add_le {m : Type*} [Finite l] [Finite m] (A B : Matrix l m K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The matrix `M ⊗ 1` on `Z ≃ S × T`: `M` acts on the factor `S` and the identity on `T`. -/
def ampliate {Z S T : Type*} [DecidableEq T] (e : Z ≃ S × T) (M : Matrix S S K) : Matrix Z Z K :=
  (M ⊗ₖ (1 : Matrix T T K)).submatrix e e

section Ampliate

variable {Z S T : Type*} [DecidableEq T] (e : Z ≃ S × T)

theorem ampliate_apply (M : Matrix S S K) (x y : Z) :
    ampliate e M x y = if (e x).2 = (e y).2 then M (e x).1 (e y).1 else 0 := by
  simp [ampliate, Matrix.one_apply]

theorem rank_ampliate [Finite S] [Fintype T] (M : Matrix S S K) :
    (ampliate e M).rank = M.rank * Fintype.card T := by
  rw [ampliate, Matrix.rank_submatrix, Matrix.rank_kronecker, Matrix.rank_one]

theorem ampliate_mul [Fintype Z] [Fintype S] [Finite T] (M N : Matrix S S K) :
    ampliate e (M * N) = ampliate e M * ampliate e N := by
  have := Fintype.ofFinite T
  rw [ampliate, ampliate, ampliate, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- Two matrices on complementary factors multiply to their Kronecker product. -/
theorem ampliate_mul_ampliate_swap [Fintype Z] [Finite S] [Finite T] [DecidableEq S]
    (M : Matrix S S K) (N : Matrix T T K) :
    ampliate e M * ampliate (e.trans (Equiv.prodComm S T)) N = (M ⊗ₖ N).submatrix e e := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  have h : ampliate (e.trans (Equiv.prodComm S T)) N =
      ((1 : Matrix S S K) ⊗ₖ N).submatrix e e := by
    ext x y
    simp [ampliate, Matrix.one_apply, mul_comm]
  rw [h, ampliate, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- Two matrices on complementary factors commute. -/
theorem ampliate_swap_mul_ampliate [Fintype Z] [Finite S] [Finite T] [DecidableEq S]
    (M : Matrix S S K) (N : Matrix T T K) :
    ampliate (e.trans (Equiv.prodComm S T)) N * ampliate e M = (M ⊗ₖ N).submatrix e e := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  have h : ampliate (e.trans (Equiv.prodComm S T)) N =
      ((1 : Matrix S S K) ⊗ₖ N).submatrix e e := by
    ext x y
    simp [ampliate, Matrix.one_apply, mul_comm]
  rw [h, ampliate, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

end Ampliate

end Matrix

namespace MPOTensor

open Matrix

variable {d : ℕ} {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- **The open operator** of length `n` of an operator tensor with bond space `β`. The entry with
row `(a, σ)` and column `(b, τ)` is the entry `(a, b)` of the word of the letters `(σ_k, τ_k)`. -/
noncomputable def openOp (A : MPTensor (Fin d × Fin d) β) (n : ℕ) :
    Matrix (β × (Fin n → Fin d)) (β × (Fin n → Fin d)) ℂ :=
  Matrix.of fun x y => Kraus.evalWord A (List.ofFn fun k => (x.2 k, y.2 k)) x.1 y.1

/-- The bond, the first `n` sites and the last `m` sites as the bond and `n + m` sites. -/
def joinSites (β : Type*) (d n m : ℕ) :
    β × (Fin n → Fin d) × (Fin m → Fin d) ≃ β × (Fin (n + m) → Fin d) :=
  Equiv.prodCongrRight fun _ => Fin.appendEquiv n m

/-- The bond together with the first block of sites, and the second block. -/
def bondFst (β X Y : Type*) : β × X × Y ≃ (β × X) × Y := (Equiv.prodAssoc β X Y).symm

/-- The bond together with the second block of sites, and the first block. -/
def bondSnd (β X Y : Type*) : β × X × Y ≃ (β × Y) × X where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, x.2, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The word of letters of a joint configuration is the concatenation of the two words. -/
theorem ofFn_append_pair {α : Type*} {n m : ℕ} (σ τ : Fin n → α) (σ' τ' : Fin m → α) :
    (List.ofFn fun k => (Fin.append σ σ' k, Fin.append τ τ' k)) =
      (List.ofFn fun k => (σ k, τ k)) ++ List.ofFn fun k => (σ' k, τ' k) := by
  rw [← List.ofFn_fin_append]
  congr 1
  ext k : 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp

omit [DecidableEq β] in
/-- The product of an operator on the bond and the first block with an operator on the bond and the
second block is the matrix product over the bond. -/
theorem ampliate_bondFst_mul_ampliate_bondSnd_apply {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (M : Matrix (β × X) (β × X) ℂ) (N : Matrix (β × Y) (β × Y) ℂ)
    (a b : β) (x x' : X) (y y' : Y) :
    (ampliate (bondFst β X Y) M * ampliate (bondSnd β X Y) N) (a, x, y) (b, x', y') =
      ∑ c, M (a, x) (c, x') * N (c, y) (b, y') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (x', y)]
  · simp [ampliate_apply, bondFst, bondSnd]
  · rintro ⟨u, v⟩ - hne
    simp only [ampliate_apply, bondFst, bondSnd, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply]
    by_cases h1 : y = v
    · by_cases h2 : u = x'
      · exact absurd (by rw [h1, h2]) hne
      · simp [h2]
    · simp [h1]
  · simp

/-- **Concatenation of chains**: `A⁽ⁿ⁺ᵐ⁾ = (A⁽ⁿ⁾ ⊗ 1) (1 ⊗ A⁽ᵐ⁾)`. -/
theorem openOp_add (A : MPTensor (Fin d × Fin d) β) (n m : ℕ) :
    (openOp A (n + m)).submatrix (joinSites β d n m) (joinSites β d n m) =
      ampliate (bondFst β _ _) (openOp A n) * ampliate (bondSnd β _ _) (openOp A m) := by
  ext ⟨a, σ, σ'⟩ ⟨b, τ, τ'⟩
  change Kraus.evalWord A (List.ofFn fun k => (Fin.append σ σ' k, Fin.append τ τ' k)) a b = _
  rw [ofFn_append_pair, Kraus.evalWord_append, Matrix.mul_apply,
    ampliate_bondFst_mul_ampliate_bondSnd_apply]
  rfl

end MPOTensor
