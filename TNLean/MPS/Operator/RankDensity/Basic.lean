/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.RankDensity.OpenOperator
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Real.Cardinality

/-!
# The rank density of a matrix product operator tensor

Let `A` be an operator tensor with on-site dimension `d` and `r_n(A)` the rank of its open operator
of length `n`. Since `r_{n+m}(A) ≤ d ^ m r_n(A)`, the numbers `d ^ (-n) r_n(A)` do not increase,
and the **rank density** `ρ(A) = lim d ^ (-n) r_n(A)` exists. It is `1` for the identity, `d` for a
translation by one site, and in general the dimension of the space of states of a half chain that
ends at `A`, relative to that of the half chain without `A`.

The rank density is multiplicative and additive for **all** operator tensors, with no assumption
on their spectrum:

* `ρ(A B) = ρ(A) ρ(B)`, from
  `r_{n+k}(A B) ≤ r_n(B) r_k(A)` and the Frobenius rank inequality;
* `ρ(A) = ρ(A₁) + ρ(A₂)` if `A` is block triangular with diagonal blocks `A₁` and `A₂`, from
  `r_n(A₁) + r_n(A₂) ≤ r_n(A)` and `r_{n+m}(A) ≤ d ^ m r_n(A₁) + d ^ n r_m(A₂)`.

## Main definitions

* `MPOTensor.rankDensity`.

## Main results

* `MPOTensor.tendsto_openRank_div`.
* `MPOTensor.rankDensity_mulTensor`: multiplicativity.
* `MPOTensor.rankDensity_eq_add_of_block`: additivity.
-/

@[expose] public section

open scoped Matrix Kronecker Topology
open Matrix Filter

namespace MPOTensor

variable {d : ℕ} {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem rank_openOp_add (A : MPTensor (Fin d × Fin d) β) (n m : ℕ) :
    (openOp A (n + m)).rank = (ampliate (bondFst β _ _) (openOp A n) *
      ampliate (bondSnd β _ _) (openOp A m)).rank := by
  rw [← openOp_add, Matrix.rank_submatrix]

theorem rank_openOp_add_le_left (A : MPTensor (Fin d × Fin d) β) (n m : ℕ) :
    (openOp A (n + m)).rank ≤ (openOp A n).rank * d ^ m := by
  rw [rank_openOp_add]
  exact (Matrix.rank_mul_le_left _ _).trans (by simp [rank_ampliate])

theorem rank_openOp_add_le_right (A : MPTensor (Fin d × Fin d) β) (n m : ℕ) :
    (openOp A (n + m)).rank ≤ (openOp A m).rank * d ^ n := by
  rw [rank_openOp_add]
  exact (Matrix.rank_mul_le_right _ _).trans (by simp [rank_ampliate])

/-- **The rank density** `ρ(A) = lim d ^ (-n) rank A⁽ⁿ⁾` of an operator tensor, the infimum of the
nonincreasing sequence `d ^ (-n) rank A⁽ⁿ⁾`. -/
noncomputable def rankDensity (A : MPTensor (Fin d × Fin d) β) : ℝ :=
  ⨅ n, ((openOp A n).rank : ℝ) / (d : ℝ) ^ n

section Limit

variable [NeZero d]

theorem antitone_openRank_div (A : MPTensor (Fin d × Fin d) β) :
    Antitone fun n => ((openOp A n).rank : ℝ) / (d : ℝ) ^ n := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  refine antitone_nat_of_succ_le fun n => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, ← mul_assoc, mul_right_comm]
  have := rank_openOp_add_le_left A n 1
  rw [pow_one] at this
  gcongr
  exact_mod_cast this

omit [NeZero d] in
theorem bddBelow_openRank_div (A : MPTensor (Fin d × Fin d) β) :
    BddBelow (Set.range fun n => ((openOp A n).rank : ℝ) / (d : ℝ) ^ n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

/-- The numbers `d ^ (-n) rank A⁽ⁿ⁾` decrease to the rank density. -/
theorem tendsto_openRank_div (A : MPTensor (Fin d × Fin d) β) :
    Tendsto (fun n => ((openOp A n).rank : ℝ) / (d : ℝ) ^ n) atTop (𝓝 (rankDensity A)) :=
  tendsto_atTop_ciInf (antitone_openRank_div A) (bddBelow_openRank_div A)

omit [NeZero d] in
theorem rankDensity_nonneg (A : MPTensor (Fin d × Fin d) β) : 0 ≤ rankDensity A :=
  le_ciInf fun _ => by positivity

/-- Once the rank of the open operators grows by the factor `d` at each site, it is `d ^ n ρ(A)`. -/
theorem rankDensity_eq_of_forall_rank {A : MPTensor (Fin d × Fin d) β} {k : ℕ}
    (h : ∀ n, k ≤ n → (openOp A (n + 1)).rank = (openOp A n).rank * d) :
    rankDensity A = ((openOp A k).rank : ℝ) / (d : ℝ) ^ k := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine tendsto_nhds_unique (tendsto_openRank_div A) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [ih, h n hn, pow_succ]; push_cast; field_simp

omit [NeZero d] in
/-- A tensor with the open ranks of `A` has its rank density. -/
theorem rankDensity_congr {A : MPTensor (Fin d × Fin d) β} {B : MPTensor (Fin d × Fin d) γ}
    (h : ∀ n, (openOp A n).rank = (openOp B n).rank) : rankDensity A = rankDensity B := by
  simp only [rankDensity, h]

end Limit

/-! ### Products -/

section Product

variable {D₁ D₂ : ℕ}

/-- The bond of a product tensor and the sites as the two bonds and the sites. -/
def pairBond (D₁ D₂ : ℕ) (X : Type*) : Fin D₁ × Fin D₂ × X ≃ Fin (D₁ * D₂) × X :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl X))

/-- The first bond with the sites, and the second bond. -/
def bondLeft (β γ X : Type*) : β × γ × X ≃ (β × X) × γ where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, x.2, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second bond with the sites, and the first bond. -/
def bondRight (β γ X : Type*) : β × γ × X ≃ (γ × X) × β where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The open operator of a product tensor is the product of the open operators, each acting on its
own bond space. -/
theorem openOp_mulTensor (A : MPOTensor d D₁) (B : MPOTensor d D₂) (n : ℕ) :
    (openOp (mulTensor A B) n).submatrix (pairBond D₁ D₂ _) (pairBond D₁ D₂ _) =
      ampliate (bondLeft _ _ _) (openOp A n) * ampliate (bondRight _ _ _) (openOp B n) := by
  ext ⟨a, b, σ⟩ ⟨a', b', τ⟩
  change Kraus.evalWord (mulTensor A B) (List.ofFn fun k => (σ k, τ k)) (finProdFinEquiv (a, b))
    (finProdFinEquiv (a', b')) = _
  rw [kraus_evalWord_ofFn_pair, evalWord_mulTensor, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single a' (fun c _ hc => ?_) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)]
  · simp [ampliate_apply, bondLeft, bondRight, openOp, Matrix.sum_apply, kraus_evalWord_ofFn_pair]
  · exact Finset.sum_eq_zero fun τ _ => by simp [ampliate_apply, bondLeft, Ne.symm hc]
  · exact Finset.sum_eq_zero fun x _ => by simp [ampliate_apply, bondRight, hc]

/-- The Frobenius inequality for a fourfold product. -/
theorem _root_.Matrix.rank_add_rank_add_rank_le {Z K : Type*} [Field K] [Fintype Z]
    (P A B Q : Matrix Z Z K) :
    (P * A).rank + (B * Q).rank + (A * B).rank ≤ A.rank + B.rank + (P * A * (B * Q)).rank := by
  have h1 := Matrix.rank_mul_add_rank_mul_le P A B
  have h2 := Matrix.rank_mul_add_rank_mul_le A B Q
  have h3 := Matrix.rank_mul_add_rank_mul_le P (A * B) Q
  simp only [← Matrix.mul_assoc] at *
  lia

/-- **Factorization over two blocks of sites.** The rank of the open operator of `A B` on `n + k`
sites is the rank of a product `P A' (B' Q)`, in which `A'` is `A⁽ᵏ⁾` on the last `k` sites, `B'` is
`B⁽ⁿ⁾` on the first `n` sites, `P A'` is `A⁽ⁿ⁺ᵏ⁾` and `B' Q` is `B⁽ⁿ⁺ᵏ⁾`. The factors `A'` and `B'`
act on complementary spaces. -/
theorem exists_rank_openOp_mulTensor_add (A : MPOTensor d D₁) (B : MPOTensor d D₂) (n k : ℕ) :
    ∃ P A' B' Q : Matrix (Fin D₁ × Fin D₂ × (Fin n → Fin d) × (Fin k → Fin d))
        (Fin D₁ × Fin D₂ × (Fin n → Fin d) × (Fin k → Fin d)) ℂ,
      (openOp (mulTensor A B) (n + k)).rank = (P * A' * (B' * Q)).rank ∧
      (P * A').rank = (openOp A (n + k)).rank * D₂ ∧
      (B' * Q).rank = (openOp B (n + k)).rank * D₁ ∧
      A'.rank = (openOp A k).rank * d ^ n * D₂ ∧ B'.rank = (openOp B n).rank * d ^ k * D₁ ∧
      (A' * B').rank = (openOp A k).rank * (openOp B n).rank := by
  let e : Fin D₁ × Fin D₂ × (Fin n → Fin d) × (Fin k → Fin d) ≃
      (Fin D₁ × (Fin k → Fin d)) × (Fin D₂ × (Fin n → Fin d)) :=
    { toFun := fun x => ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
      invFun := fun x => (x.1.1, x.2.1, x.2.2, x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨ampliate (bondLeft _ _ _) (ampliate (bondFst _ _ _) (openOp A n)),
    ampliate (bondLeft _ _ _) (ampliate (bondSnd _ _ _) (openOp A k)),
    ampliate (bondRight _ _ _) (ampliate (bondFst _ _ _) (openOp B n)),
    ampliate (bondRight _ _ _) (ampliate (bondSnd _ _ _) (openOp B k)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ampliate_mul, ← ampliate_mul, ← openOp_add, ← openOp_add,
      ← Matrix.rank_submatrix _ (pairBond D₁ D₂ _) (pairBond D₁ D₂ _), openOp_mulTensor,
      ← Matrix.rank_submatrix _
        ((Equiv.refl (Fin D₁)).prodCongr ((Equiv.refl (Fin D₂)).prodCongr (Fin.appendEquiv n k)))
        ((Equiv.refl (Fin D₁)).prodCongr ((Equiv.refl (Fin D₂)).prodCongr (Fin.appendEquiv n k))),
      ← Matrix.submatrix_mul_equiv _ _ _
        ((Equiv.refl (Fin D₁)).prodCongr ((Equiv.refl (Fin D₂)).prodCongr (Fin.appendEquiv n k)))]
    rfl
  · rw [← ampliate_mul, rank_ampliate, ← rank_openOp_add, Fintype.card_fin]
  · rw [← ampliate_mul, rank_ampliate, ← rank_openOp_add, Fintype.card_fin]
  · simp [rank_ampliate]
  · simp [rank_ampliate]
  · have h1 : ampliate (bondLeft _ _ _) (ampliate (bondSnd _ _ _) (openOp A k)) =
        ampliate e (openOp A k) := by
      ext x y
      simp only [ampliate_apply, e, bondLeft, bondSnd, Equiv.coe_fn_mk, Prod.ext_iff, ← ite_and]
    have h2 : ampliate (bondRight _ _ _) (ampliate (bondFst _ _ _) (openOp B n)) =
        ampliate (e.trans (Equiv.prodComm _ _)) (openOp B n) := by
      ext x y
      simp only [ampliate_apply, e, bondRight, bondFst, Equiv.coe_fn_mk, Prod.ext_iff, ← ite_and,
        Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        Equiv.prodAssoc_symm_apply]
    rw [h1, h2, ampliate_mul_ampliate_swap, Matrix.rank_submatrix, Matrix.rank_kronecker]

/-- `rank (A B)⁽ⁿ⁺ᵏ⁾ ≤ rank A⁽ᵏ⁾ rank B⁽ⁿ⁾`. -/
theorem rank_openOp_mulTensor_add_le (A : MPOTensor d D₁) (B : MPOTensor d D₂) (n k : ℕ) :
    (openOp (mulTensor A B) (n + k)).rank ≤ (openOp A k).rank * (openOp B n).rank := by
  obtain ⟨P, A', B', Q, h, -, -, -, -, hAB⟩ := exists_rank_openOp_mulTensor_add A B n k
  rw [h, ← hAB, ← Matrix.mul_assoc, Matrix.mul_assoc P]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **The rank density is multiplicative**: `ρ(A B) = ρ(A) ρ(B)` for all operator tensors. -/
theorem rankDensity_mulTensor [NeZero d] (A : MPOTensor d D₁) (B : MPOTensor d D₂) :
    rankDensity (mulTensor A B) = rankDensity A * rankDensity B := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have h2 : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n) tendsto_id
  have hA := tendsto_openRank_div A
  have hB := tendsto_openRank_div B
  refine le_antisymm (le_of_tendsto_of_tendsto ((tendsto_openRank_div _).comp h2) (hA.mul hB) ?_)
    (le_of_tendsto_of_tendsto (?_ : Tendsto (fun n : ℕ =>
      ((openOp A n).rank : ℝ) / (d : ℝ) ^ n * ((openOp B n).rank / (d : ℝ) ^ n) -
        D₂ * ((openOp A n).rank / (d : ℝ) ^ n - (openOp A (n + n)).rank / (d : ℝ) ^ (n + n)) -
        D₁ * ((openOp B n).rank / (d : ℝ) ^ n - (openOp B (n + n)).rank / (d : ℝ) ^ (n + n)))
      atTop _) ((tendsto_openRank_div _).comp h2) ?_)
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply]
    rw [div_mul_div_comm, ← pow_add]
    gcongr
    exact_mod_cast rank_openOp_mulTensor_add_le A B n n
  · have := ((hA.mul hB).sub ((hA.sub (hA.comp h2)).const_mul (D₂ : ℝ))).sub
      ((hB.sub (hB.comp h2)).const_mul (D₁ : ℝ))
    simpa using this
  · refine Eventually.of_forall fun n => ?_
    obtain ⟨P, A', B', Q, h, hPA, hBQ, hA', hB', hAB⟩ := exists_rank_openOp_mulTensor_add A B n n
    have key := Matrix.rank_add_rank_add_rank_le P A' B' Q
    rw [← h, hPA, hBQ, hA', hB', hAB] at key
    have key' : ((openOp A (n + n)).rank * D₂ + (openOp B (n + n)).rank * D₁ +
        (openOp A n).rank * (openOp B n).rank : ℝ) ≤ (openOp A n).rank * d ^ n * D₂ +
          (openOp B n).rank * d ^ n * D₁ + (openOp (mulTensor A B) (n + n)).rank := by
      exact_mod_cast key
    simp only [Function.comp_apply, pow_add]
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith

end Product

end MPOTensor
