/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.OpenProduct
import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates
import QICLean.Algebra.Kronecker.MatrixRealignment
import QICLean.Channel.Schwarz.Douglas

/-!
# Closing a commuting chain by contracting two exterior sites

Contract the first and last sites of a longer open chain against a
generalized inverse of the realigned bond matrix. The two exterior
bonds become the missing bond across the cut, even for a singular
realignment. This lets one recover the entire ring from one site.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 3.
-/

@[expose] public section

open Matrix

namespace MPOTensor.CommutingBond

variable {d n : ℕ} (B : CommutingBond d)

local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

private theorem bond_apply (i j k l : Fin d) :
    B.bond (Fin.cons i ![k]) (Fin.cons j ![l]) = B.pairBond (i, k) (j, l) := by
  rfl

private theorem openProduct_cons_apply (u v : Fin (n + 1) → Fin d) (a b i j : Fin d) :
    B.openProduct (n + 1) (Fin.cons a (Fin.cons i u)) (Fin.cons b (Fin.cons j v)) =
      ∑ s, B.openProduct n (Fin.cons i u) (Fin.cons s v) * B.pairBond (a, s) (b, j) := by
  induction n with
  | zero =>
    have he (f : Fin 1 → Fin d) : f = ![f 0] := by funext x; fin_cases x; rfl
    have hf (x y z : Fin d) :
        (Fin.cons x (Fin.cons y ![z]) : Fin 3 → Fin d) =
          Fin.snoc (Fin.snoc (![x] : Fin 1 → Fin d) y) z := by
      funext t
      fin_cases t <;> rfl
    have hg (x y : Fin d) :
        (Fin.snoc (![x] : Fin 1 → Fin d) y : Fin 2 → Fin d) = Fin.cons x ![y] := by
      funext t
      fin_cases t <;> rfl
    rw [he u, he v, hf, hf, B.openProduct_succ_apply, B.openProduct_zero]
    simp only [hg, B.bond_apply]
    have hc := middleSlices_commute_of_overlappingLifts_commute _ _
      B.overlappingLifts_pairBond_comm a b (u 0) (v 0)
    exact congrFun (congrFun hc i) j
  | succ n ih =>
    obtain ⟨⟨k, u⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 2) ↦ Fin d).surjective u
    obtain ⟨⟨l, v⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 2) ↦ Fin d).surjective v
    obtain ⟨⟨r, u⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective u
    obtain ⟨⟨t, v⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective v
    simp only [Fin.snocEquiv_apply, Fin.cons_snoc_eq_snoc_cons, B.openProduct_succ_apply]
    simp only [← Fin.cons_snoc_eq_snoc_cons, ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

private theorem exterior_apply (u v : Fin n → Fin d) (i j k l : Fin d)
    (a b c f : Fin d) :
    B.openProduct (n + 2)
      (Fin.cons a (Fin.snoc (Fin.cons i (Fin.snoc u k)) c))
      (Fin.cons b (Fin.snoc (Fin.cons j (Fin.snoc v l)) f)) =
      ∑ r, ∑ s, B.openProduct n (Fin.cons i (Fin.snoc u k)) (Fin.cons s (Fin.snoc v r)) *
        B.pairBond (a, s) (b, j) * B.pairBond (r, c) (l, f) := by
  simp only [Fin.cons_snoc_eq_snoc_cons, B.openProduct_succ_apply]
  simp only [← Fin.cons_snoc_eq_snoc_cons, B.openProduct_cons_apply, Finset.sum_mul]

private theorem product_apply (u v : Fin n → Fin d) (i j k l : Fin d) :
    B.product (by omega : 2 ≤ n + 2)
      (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l)) =
      ∑ r, ∑ s, B.openProduct n (Fin.cons i (Fin.snoc u k)) (Fin.cons s (Fin.snoc v r)) *
        B.pairBond (r, s) (l, j) := by
  rw [B.product_eq_openProduct_mul, Matrix.mul_apply,
    ← (finSuccArrowEquiv (Fin d) (n + 1)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d)).sum_comp, Fintype.sum_prod_type]
  simp only [finSuccArrowEquiv_symm_apply, Fin.snocEquiv_apply, B.bondAt_last_apply,
    mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  simp

private theorem sum_pair_comm (g : (Fin d × Fin d) → (Fin d × Fin d) → Fin d → Fin d → ℂ) :
    ∑ p, ∑ q, ∑ i, ∑ j, g p q i j = ∑ i, ∑ j, ∑ p, ∑ q, g p q i j := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x : (Fin d × Fin d) × Fin d × Fin d) (y : Fin d × Fin d) ↦
        g x.1 x.2 y.1 y.2))

/-- The same functional on two extra sites closes every open chain.
Its coefficients can be taken from a generalized inverse of the
realignment of the bond, with no injectivity condition. -/
theorem exists_exterior_contraction :
    ∃ U : Pair, ∀ n : ℕ, ∀ u v : Fin (n + 2) → Fin d,
      B.product (by omega : 2 ≤ n + 2) u v =
        ∑ p, ∑ q, U p q * B.openProduct (n + 2)
          (Fin.cons q.1 (Fin.snoc u p.1)) (Fin.cons q.2 (Fin.snoc v p.2)) := by
  let A := realign B.pairBond
  let U := Douglas.pinv A
  have he : A * U * A = A := by
    rw [show A * U = _ from Douglas.mul_pinv_eq_supportProj A]
    exact Matrix.supportProj_mul_conjTranspose_mul_self A
  refine ⟨U, ?_⟩
  intro n u v
  obtain ⟨⟨i, u⟩, rfl⟩ := (finSuccArrowEquiv (Fin d) (n + 1)).symm.surjective u
  obtain ⟨⟨j, v⟩, rfl⟩ := (finSuccArrowEquiv (Fin d) (n + 1)).symm.surjective v
  obtain ⟨⟨k, u⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective u
  obtain ⟨⟨l, v⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).surjective v
  simp only [finSuccArrowEquiv_symm_apply, Fin.snocEquiv_apply, B.product_apply,
    B.exterior_apply, Finset.mul_sum]
  rw [sum_pair_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have h := congrFun (congrFun he (r, l)) (s, j)
  rw [Matrix.mul_assoc, Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Finset.mul_sum] at h
  change _ * A (r, l) (s, j) = _
  rw [← h]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [A, realign]
  ring

end MPOTensor.CommutingBond
