/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.OpenRecurrence
public import TNLean.MPS.MPDO.CommutingForm.OpenProduct

/-!
# Removing the endpoint weights from every open marginal

The same right multiplication on the two endpoint indices reduces
the open marginal to a product of the internal bonds. The last-pair
recurrence is independent of the dimension of the preceding block.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 2 and 3.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

local notation "Site" => Matrix (Fin d) (Fin d) ℂ
local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- An operation on the endpoint pair acts on each matrix block with
fixed interior indices. -/
theorem onEndpoints_apply {n : ℕ} (X : ChainOperator d (n + 2)) (J : Pair →ₗ[ℂ] Pair)
    (u v : Fin n → Fin d) (i j k l : Fin d) :
    onEndpoints n J X (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l)) =
      J (Matrix.of fun p q ↦ X (Fin.cons p.1 (Fin.snoc u p.2))
        (Fin.cons q.1 (Fin.snoc v q.2))) (i, k) (j, l) := by
  let e := interiorEndsEquiv d n
  change Matrix.idTensorMapLM J (Matrix.equivReindexMap e X)
    (e (e.symm (u, i, k))) (e (e.symm (v, j, l))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]
  rfl

/-- Determine a chain operator by testing all pairs of endpoints and interiors. -/
theorem ext_endpoints {n : ℕ} {X Y : ChainOperator d (n + 2)}
    (h : ∀ (u v : Fin n → Fin d) (i j k l : Fin d),
      X (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l)) =
        Y (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l))) : X = Y := by
  ext x y
  obtain ⟨⟨u, i, k⟩, rfl⟩ := (interiorEndsEquiv d n).symm.surjective x
  obtain ⟨⟨v, j, l⟩, rfl⟩ := (interiorEndsEquiv d n).symm.surjective y
  exact h u v i j k l

private theorem scale_apply {n : ℕ} (X : ChainOperator d (n + 2)) (K L : Site)
    (u v : Fin n → Fin d) (i j k l : Fin d) :
    onEndpoints n (LinearMap.mulRight ℂ (K ⊗ₖ L)) X
      (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l)) =
      ∑ a, K a j * ∑ b, X (Fin.cons i (Fin.snoc u k)) (Fin.cons a (Fin.snoc v b)) * L b l := by
  rw [onEndpoints_apply, LinearMap.mulRight_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem remove_last_weight (A B : Pair) (K L : Site)
    (hk : Commute A (K ⊗ₖ (1 : Site)))
    (hb : B = A * (K ⊗ₖ L)) (X : Site) (i j k l : Fin d) :
    (∑ b, (∑ t, (∑ s, X i s * (L * K) s t) * A (t, k) (j, b)) * L b l) =
      ∑ t, (∑ s, X i s * L s t) * B (t, k) (j, l) := by
  have he : (((X * (L * K)) ⊗ₖ (1 : Site)) * A) * ((1 : Site) ⊗ₖ L) =
      ((X * L) ⊗ₖ (1 : Site)) * B := by
    rw [hb, ← Matrix.mul_assoc X,
      show (X * L * K) ⊗ₖ (1 : Site) = ((X * L) ⊗ₖ (1 : Site)) * (K ⊗ₖ (1 : Site)) by
        rw [← mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc _ (K ⊗ₖ (1 : Site)), ← hk.eq, Matrix.mul_assoc,
      Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]
    using congrFun (congrFun he (i, k)) (j, l)

private theorem open_scaled_zero (M : MPOTensor d D) (B : CommutingBond d) (K L : Site)
    (hb : B.pairBond = M.openPair * (K ⊗ₖ L)) :
    onEndpoints 0 (LinearMap.mulRight ℂ (K ⊗ₖ L)) (M.openMarginal 2) = B.openProduct 0 := by
  rw [B.openProduct_zero]
  apply ext_endpoints
  intro u v i j k l
  rw [onEndpoints_apply, LinearMap.mulRight_apply]
  have he (w : Fin 0 → Fin d) (x y : Fin d) :
      Fin.cons x (Fin.snoc w y) = (finTwoArrowEquiv (Fin d)).symm (x, y) := by
    funext a
    fin_cases a
    · rfl
    · simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, Fin.cons_one,
        finTwoArrowEquiv_symm_apply, cons_val_one, cons_val_fin_one]
      exact Fin.snoc_last _ _
  simp only [he]
  exact congrFun (congrFun hb.symm (i, k)) (j, l)

/-- Remove the two endpoint weights by a single length-independent
linear operation. The result is the product over internal edges only. -/
theorem IsRFPViaTS.open_scaled_eq_product (h : IsRFPViaTS M)
    (B : CommutingBond d) (K L : Site)
    (hk : Commute M.openPair (K ⊗ₖ (1 : Site)))
    (hb : B.pairBond = M.openPair * (K ⊗ₖ L))
    (ht : ∀ i j k l, (Matrix.of fun u v ↦ M.openTriple (i, u, k) (j, v, l)) =
      bipartiteBlock M.openPair i j * (L * K) * bipartiteSlice M.openPair k l) (n : ℕ) :
    onEndpoints n (LinearMap.mulRight ℂ (K ⊗ₖ L)) (M.openMarginal (n + 2)) =
      B.openProduct n := by
  induction n with
  | zero => exact open_scaled_zero M B K L hb
  | succ n ih =>
    apply ext_endpoints
    intro u v a b k l
    obtain ⟨⟨i, u⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective u
    obtain ⟨⟨j, v⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective v
    rw [scale_apply]
    simp only [Fin.snocEquiv_apply, Fin.cons_snoc_eq_snoc_cons,
      h.open_recursion (L * K) ht, B.openProduct_succ_apply, ← ih]
    simp only [← Fin.cons_snoc_eq_snoc_cons, scale_apply]
    conv_rhs =>
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have he := remove_last_weight _ _ _ _ hk hb
      (Matrix.of fun s t ↦ M.openMarginal (n + 2) (Fin.cons a (Fin.snoc u s))
        (Fin.cons x (Fin.snoc v t))) i j k l
    simp only [Matrix.of_apply] at he
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]

end MPOTensor
