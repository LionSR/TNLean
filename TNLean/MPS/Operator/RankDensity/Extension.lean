/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.RankDensity.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Additivity of the rank density

Let the bond space of an operator tensor `A` have an invariant subspace, let `A₁` be the tensor on
the subspace and `A₂` the tensor on the quotient. In coordinates, `A J₁ = J₁ A₁` and
`P₂ A = A₂ P₂` for matrices with `P₁ J₁ = 1`, `P₂ J₂ = 1` and `J₁ P₁ + J₂ P₂ = 1`. Then
`ρ(A) = ρ(A₁) + ρ(A₂)`, whatever the off-diagonal block of `A` is.

* `r_n(A₁) + r_n(A₂) ≤ r_n(A)` is the Frobenius inequality for `P₂ A⁽ⁿ⁾ J₁ = 0`.
* `r_{n+m}(A) ≤ d ^ m r_n(A₁) + d ^ n r_m(A₂)`: insert `1 = J₁ P₁ + J₂ P₂` on the bond between the
  first `n` and the last `m` sites. The two terms contain the factors `J₁ A₁⁽ⁿ⁾` and `A₂⁽ᵐ⁾ P₂`.

By induction the rank density of a block triangular tensor is the sum over its diagonal blocks.

## Main results

* `MPOTensor.rankDensity_eq_add`: a tensor with an invariant subspace.
* `MPOTensor.rankDensity_eq_sum_of_blockTriangular`: block triangular tensors.
* `MPOTensor.rankDensity_le_of_evalWord_eq`: monotonicity under compressions of words.
-/

@[expose] public section

open scoped Matrix Kronecker Topology
open Matrix Filter

namespace MPOTensor

variable {d : ℕ} {β γ β₁ β₂ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]

/-- If the words of `C` are compressions `P w E` of the words of `B`, the open operators of `C` are
compressions of those of `B`. -/
theorem openOp_eq_of_evalWord_eq {B : MPTensor (Fin d × Fin d) β} {C : MPTensor (Fin d × Fin d) γ}
    {P : Matrix γ β ℂ} {E : Matrix β γ ℂ}
    (h : ∀ w, Kraus.evalWord C w = P * Kraus.evalWord B w * E) (n : ℕ) :
    openOp C n = (P ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * openOp B n *
      (E ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) := by
  ext ⟨a, σ⟩ ⟨b, τ⟩
  simp only [openOp, Matrix.of_apply, h, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Compressing the words does not increase the rank density. -/
theorem rankDensity_le_of_evalWord_eq {B : MPTensor (Fin d × Fin d) β}
    {C : MPTensor (Fin d × Fin d) γ} {P : Matrix γ β ℂ} {E : Matrix β γ ℂ}
    (h : ∀ w, Kraus.evalWord C w = P * Kraus.evalWord B w * E) : rankDensity C ≤ rankDensity B := by
  refine ciInf_mono (bddBelow_openRank_div C) fun n => ?_
  have : (openOp C n).rank ≤ (openOp B n).rank := by
    rw [openOp_eq_of_evalWord_eq h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  gcongr

/-- The open operators of a relabelled bond space. -/
theorem openOp_submatrix_equiv (A : MPTensor (Fin d × Fin d) β) (e : γ ≃ β) (n : ℕ) :
    openOp (fun i => (A i).submatrix e e) n =
      (openOp A n).submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
  have h : ∀ w, Kraus.evalWord (fun i => (A i).submatrix e e) w =
      (Kraus.evalWord A w).submatrix e e := fun w => by
    induction w with
    | nil => simp [Kraus.evalWord]
    | cons i w ih => rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, Matrix.submatrix_mul_equiv]
  ext x y
  simp [openOp, h]

/-- The rank density of a relabelled bond space. -/
theorem rankDensity_submatrix_equiv (A : MPTensor (Fin d × Fin d) β) (e : γ ≃ β) :
    rankDensity (fun i => (A i).submatrix e e) = rankDensity A :=
  rankDensity_congr fun n => by rw [openOp_submatrix_equiv, Matrix.rank_submatrix]

/-- The rank density of the zero tensor vanishes. -/
theorem rankDensity_zero [NeZero d] : rankDensity (0 : MPTensor (Fin d × Fin d) β) = 0 := by
  refine le_antisymm ((ciInf_le (bddBelow_openRank_div _) 1).trans ?_) (rankDensity_nonneg _)
  have : openOp (0 : MPTensor (Fin d × Fin d) β) 1 = 0 := by
    ext x y
    simp [openOp, Kraus.evalWord_cons]
  simp [this]

section TwoBlocks

variable {A : MPTensor (Fin d × Fin d) β} {A₁ : MPTensor (Fin d × Fin d) β₁}
  {A₂ : MPTensor (Fin d × Fin d) β₂} {J₁ : Matrix β β₁ ℂ} {P₁ : Matrix β₁ β ℂ}
  {J₂ : Matrix β β₂ ℂ} {P₂ : Matrix β₂ β ℂ}

theorem evalWord_mul_of_forall_mul (h : ∀ i, A i * J₁ = J₁ * A₁ i) (w : List (Fin d × Fin d)) :
    Kraus.evalWord A w * J₁ = J₁ * Kraus.evalWord A₁ w := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons i w ih => rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Matrix.mul_assoc, ih,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem mul_evalWord_of_forall_mul (h : ∀ i, P₂ * A i = A₂ i * P₂) (w : List (Fin d × Fin d)) :
    P₂ * Kraus.evalWord A w = Kraus.evalWord A₂ w * P₂ := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons i w ih => rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Matrix.mul_assoc, ← ih,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- A bond matrix that intertwines the letters intertwines the open operators. -/
theorem openOp_mul_of_forall_mul (h : ∀ i, A i * J₁ = J₁ * A₁ i) (n : ℕ) :
    openOp A n * (J₁ ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) =
      (J₁ ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * openOp A₁ n := by
  ext ⟨a, σ⟩ ⟨b, τ⟩
  have := congrFun (congrFun
    (evalWord_mul_of_forall_mul h (List.ofFn fun k => (σ k, τ k))) a) b
  simpa [openOp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this

theorem mul_openOp_of_forall_mul (h : ∀ i, P₂ * A i = A₂ i * P₂) (n : ℕ) :
    (P₂ ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * openOp A n =
      openOp A₂ n * (P₂ ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) := by
  ext ⟨a, σ⟩ ⟨b, τ⟩
  have := congrFun (congrFun
    (mul_evalWord_of_forall_mul h (List.ofFn fun k => (σ k, τ k))) a) b
  simpa [openOp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this

/-- `rank A₁⁽ⁿ⁾ + rank A₂⁽ⁿ⁾ ≤ rank A⁽ⁿ⁾`. -/
theorem rank_openOp_add_rank_openOp_le (hJ : ∀ i, A i * J₁ = J₁ * A₁ i)
    (hP : ∀ i, P₂ * A i = A₂ i * P₂) (h₁ : P₁ * J₁ = 1) (h₂ : P₂ * J₂ = 1) (h₂₁ : P₂ * J₁ = 0)
    (n : ℕ) : (openOp A₁ n).rank + (openOp A₂ n).rank ≤ (openOp A n).rank := by
  set I : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := 1
  have key := Matrix.rank_mul_add_rank_mul_le (P₂ ⊗ₖ I) (openOp A n) (J₁ ⊗ₖ I)
  rw [Matrix.mul_assoc, openOp_mul_of_forall_mul hJ, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, h₂₁, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.rank_zero,
    mul_openOp_of_forall_mul hP, add_zero, add_comm] at key
  refine le_trans (Nat.add_le_add ?_ ?_) key
  · calc (openOp A₁ n).rank = ((P₁ ⊗ₖ I) * ((J₁ ⊗ₖ I) * openOp A₁ n)).rank := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h₁, Matrix.one_mul,
            Matrix.one_kronecker_one, Matrix.one_mul]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  · calc (openOp A₂ n).rank = (openOp A₂ n * (P₂ ⊗ₖ I) * (J₂ ⊗ₖ I)).rank := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h₂, Matrix.one_mul,
            Matrix.one_kronecker_one, Matrix.mul_one]
      _ ≤ _ := Matrix.rank_mul_le_left _ _

/-- `rank A⁽ⁿ⁺ᵐ⁾ ≤ d ^ m rank A₁⁽ⁿ⁾ + d ^ n rank A₂⁽ᵐ⁾`. -/
theorem rank_openOp_add_le_of_extension (hJ : ∀ i, A i * J₁ = J₁ * A₁ i)
    (hP : ∀ i, P₂ * A i = A₂ i * P₂) (h : J₁ * P₁ + J₂ * P₂ = 1) (n m : ℕ) :
    (openOp A (n + m)).rank ≤ (openOp A₁ n).rank * d ^ m + (openOp A₂ m).rank * d ^ n := by
  set X := Fin n → Fin d
  set Y := Fin m → Fin d
  set F := ampliate (bondFst β X Y) (openOp A n)
  set G := ampliate (bondSnd β X Y) (openOp A m)
  have hins : F * G = F * (J₁ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * (P₁ ⊗ₖ 1) * G +
      F * (J₂ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * ((P₂ ⊗ₖ 1) * G) := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.add_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker, h, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have hF : F * (J₁ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (J₁ ⊗ₖ 1) * ampliate (bondFst β₁ X Y) (openOp A₁ n) := by
    have e : ∀ e' : β₁ × X × Y ≃ (β₁ × X) × Y, e' = bondFst β₁ X Y →
        J₁ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ) =
          ((J₁ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (bondFst β X Y) e' := by
      rintro _ rfl
      rw [← Matrix.one_kronecker_one, ← Matrix.kronecker_assoc]
      rfl
    rw [e _ rfl]
    simp only [F, ampliate]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, openOp_mul_of_forall_mul hJ]
  have hG : (P₂ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * G =
      ampliate (bondSnd β₂ X Y) (openOp A₂ m) * (P₂ ⊗ₖ 1) := by
    have e : P₂ ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ) =
        ((P₂ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix X X ℂ)).submatrix (bondSnd β₂ X Y)
          (bondSnd β X Y) := by
      ext x y
      simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, bondSnd, Equiv.coe_fn_mk,
        Matrix.one_apply, Prod.ext_iff]
      split_ifs <;> simp_all
    rw [e]
    simp only [G, ampliate]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, mul_openOp_of_forall_mul hP]
  rw [rank_openOp_add, hins]
  refine (Matrix.rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [Matrix.mul_assoc, hF]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    simp [rank_ampliate, Y]
  · rw [hG]
    refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)
    simp [rank_ampliate, X]

/-- **The rank density is additive on extensions.** If a subspace of the bond space is invariant,
the rank density of the tensor is the sum of those of the tensors on the subspace and on the
quotient. -/
theorem rankDensity_eq_add [NeZero d] (hJ : ∀ i, A i * J₁ = J₁ * A₁ i)
    (hP : ∀ i, P₂ * A i = A₂ i * P₂) (h₁ : P₁ * J₁ = 1) (h₂ : P₂ * J₂ = 1) (h₂₁ : P₂ * J₁ = 0)
    (h : J₁ * P₁ + J₂ * P₂ = 1) : rankDensity A = rankDensity A₁ + rankDensity A₂ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hlim := (tendsto_openRank_div A₁).add (tendsto_openRank_div A₂)
  have h2 : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n) tendsto_id
  refine le_antisymm (le_of_tendsto_of_tendsto ((tendsto_openRank_div A).comp h2) hlim ?_)
    (le_of_tendsto_of_tendsto hlim (tendsto_openRank_div A) ?_)
  · refine Eventually.of_forall fun n => ?_
    have := rank_openOp_add_le_of_extension hJ hP h n n
    have : ((openOp A (n + n)).rank : ℝ) ≤
        (openOp A₁ n).rank * d ^ n + (openOp A₂ n).rank * d ^ n := by exact_mod_cast this
    simp only [Function.comp_apply, pow_add]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  · refine Eventually.of_forall fun n => ?_
    beta_reduce
    rw [← add_div]
    gcongr
    exact_mod_cast rank_openOp_add_rank_openOp_le hJ hP h₁ h₂ h₂₁ n

end TwoBlocks

/-- The rank density of a tensor in which the coordinates with `p` span an invariant subspace. -/
theorem rankDensity_eq_add_of_forall_eq_zero [NeZero d] (A : MPTensor (Fin d × Fin d) β)
    (p : β → Prop) [DecidablePred p] (h : ∀ i x y, ¬ p x → p y → A i x y = 0) :
    rankDensity A = rankDensity (fun i => (A i).submatrix (Subtype.val : {x // p x} → β) (↑)) +
      rankDensity (fun i => (A i).submatrix (Subtype.val : {x // ¬ p x} → β) (↑)) := by
  have hA : ∀ i, (A i).submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) = Matrix.fromBlocks
      ((A i).submatrix (Subtype.val : {x // p x} → β) (↑)) ((A i).submatrix (↑) (↑)) 0
      ((A i).submatrix (Subtype.val : {x // ¬ p x} → β) (↑)) := fun i => by
    ext (x | x) (y | y)
    · rfl
    · rfl
    · exact h i x y x.property y.property
    · rfl
  rw [← rankDensity_submatrix_equiv A (Equiv.sumCompl p)]
  refine rankDensity_eq_add (J₁ := Matrix.fromRows 1 0) (P₁ := Matrix.fromCols 1 0)
    (J₂ := Matrix.fromRows 0 1) (P₂ := Matrix.fromCols 0 1) (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · rw [hA, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]; simp
  · rw [hA, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]; simp
  · simp [Matrix.fromCols_mul_fromRows]
  · simp [Matrix.fromCols_mul_fromRows]
  · simp [Matrix.fromCols_mul_fromRows]
  · rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_one]

/-- **The rank density of a block triangular tensor** is the sum of those of its diagonal
blocks. -/
theorem rankDensity_eq_sum_of_blockTriangular [NeZero d] {β : Type*} [Fintype β] [DecidableEq β]
    (A : MPTensor (Fin d × Fin d) β) (K : ℕ) (b : β → ℕ) (hb : ∀ x, b x < K)
    (h : ∀ i, (A i).BlockTriangular b) : rankDensity A = ∑ k ∈ Finset.range K,
      rankDensity (fun i => (A i).submatrix (Subtype.val : {x // b x = k} → β) (↑)) := by
  induction K generalizing β with
  | zero =>
    have : IsEmpty β := ⟨fun x => absurd (hb x) (Nat.not_lt_zero _)⟩
    rw [Subsingleton.elim A 0, rankDensity_zero, Finset.sum_range_zero]
  | succ K ih =>
    rw [rankDensity_eq_add_of_forall_eq_zero A (fun x => b x < K) fun i x y hx hy =>
      h i (hy.trans_le (not_lt.1 hx)), Finset.sum_range_succ,
      ih (fun i => (A i).submatrix (Subtype.val : {x // b x < K} → β) (↑)) (fun x => b x)
        (fun x => x.property) fun i x y hxy => h i hxy]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← rankDensity_submatrix_equiv _ (Equiv.subtypeSubtypeEquivSubtype
        fun {x} (hx : b x = k) => hx.trans_lt (Finset.mem_range.1 hk)).symm]
      rfl
    · rw [← rankDensity_submatrix_equiv _ (Equiv.subtypeEquivRight fun x =>
        (⟨fun hx => by rw [hx]; exact lt_irrefl _, fun hx => by have := hb x; lia⟩ :
          b x = K ↔ ¬ b x < K))]
      rfl

end MPOTensor
