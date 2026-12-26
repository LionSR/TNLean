/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates
import Mathlib.Data.List.OfFn

/-!
# Opening a commuting bond product

Remove the last-to-first bond from a periodic product. Appending one
site then appends just one bond. The two boundary entry formulas record
the order of the last pair and of the bond across the cut explicitly.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 2 and 3.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix

namespace MPOTensor.CommutingBond

variable {d : ℕ} (B : CommutingBond d)

/-- The ordered product over the internal edges of a chain of length
`n + 2` with open ends. -/
noncomputable def openProduct (n : ℕ) : ChainOperator d (n + 2) :=
  (List.ofFn fun i : Fin (n + 1) ↦ B.bondAt (by omega : 2 ≤ n + 2) i.castSucc).prod

theorem product_eq_openProduct_mul (n : ℕ) :
    B.product (by omega : 2 ≤ n + 2) =
      B.openProduct n * B.bondAt (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) := by
  rw [product, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

private theorem bondAt_castSucc (n : ℕ) (i : Fin (n + 1)) :
    placeAlong (X := fun _ ↦ Fin d) Fin.castSuccEmb
      (B.bondAt (by omega : 2 ≤ n + 2) i.castSucc) =
      B.bondAt (by omega : 2 ≤ n + 3) i.castSucc.castSucc := by
  have he : (ringWindow (by omega : 2 ≤ n + 2) i.castSucc).trans Fin.castSuccEmb =
      ringWindow (by omega : 2 ≤ n + 3) i.castSucc.castSucc := by
    ext j
    simp only [Function.Embedding.trans_apply, Fin.coe_castSuccEmb, ringWindow_apply,
      Fin.val_castSucc, Fin.val_add, Fin.val_castLE]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [bondAt, bondAt, placeAlong_placeAlong, he]

private theorem openProduct_succ (n : ℕ) :
    B.openProduct (n + 1) =
      placeAlong (X := fun _ ↦ Fin d) Fin.castSuccEmb (B.openProduct n) *
        B.bondAt (by omega : 2 ≤ n + 3) (Fin.last (n + 1)).castSucc := by
  rw [openProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    openProduct, ← placeAlongHom_apply, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, placeAlongHom_apply, B.bondAt_castSucc]

private theorem place_castSucc_snoc {n : ℕ} (A : ChainOperator d n)
    (u v : Fin n → Fin d) (k l : Fin d) :
    placeAlong (X := fun _ ↦ Fin d) Fin.castSuccEmb A (Fin.snoc u k) (Fin.snoc v l) =
      if k = l then A u v else 0 := by
  rw [placeAlong_apply]
  have he : (∀ t, (∀ j, Fin.castSuccEmb j ≠ t) →
      (Fin.snoc u k : Fin (n + 1) → Fin d) t = (Fin.snoc v l : Fin (n + 1) → Fin d) t) ↔ k = l := by
    constructor
    · intro h
      simpa using h (Fin.last n) (by simp)
    · intro h t ht
      cases t using Fin.lastCases with
      | last => simpa using h
      | cast t => exact (ht t rfl).elim
  simp only [he]
  simp

private theorem penultimate (n : ℕ) (j : Fin 2) :
    ringWindow (by omega : 2 ≤ n + 2) (Fin.last n).castSucc j =
      if j = 0 then (Fin.last n).castSucc else Fin.last (n + 1) := by
  fin_cases j <;> ext <;> simp [Fin.val_add, ringWindow_apply, Fin.val_castLE]

private theorem bondAt_penultimate_apply {n : ℕ} (u v : Fin n → Fin d) (i j k l : Fin d) :
    B.bondAt (by omega : 2 ≤ n + 2) (Fin.last n).castSucc
      (Fin.snoc (Fin.snoc u i) k) (Fin.snoc (Fin.snoc v j) l) =
      if u = v then B.pairBond (i, k) (j, l) else 0 := by
  rw [bondAt, placeAlong_apply]
  have he : (∀ t, (∀ a, ringWindow (by omega : 2 ≤ n + 2) (Fin.last n).castSucc a ≠ t) →
      (Fin.snoc (Fin.snoc u i) k : Fin (n + 2) → Fin d) t =
        (Fin.snoc (Fin.snoc v j) l : Fin (n + 2) → Fin d) t) ↔ u = v := by
    constructor
    · intro h
      funext t
      simpa using h t.castSucc.castSucc (by
        intro a
        rw [penultimate]
        split <;> intro hh <;> have := congrArg Fin.val hh <;> simp at this <;> omega)
    · rintro rfl t ht
      simp only [Fin.forall_fin_two, penultimate, ite_true, one_ne_zero, ite_false] at ht
      cases t using Fin.lastCases with
      | last => exact (ht.2 rfl).elim
      | cast t =>
        cases t using Fin.lastCases with
        | last => exact (ht.1 rfl).elim
        | cast t => simp
  simp only [he]
  have hf (w : Fin n → Fin d) (x y : Fin d) :
      (fun a ↦ (Fin.snoc (Fin.snoc w x) y : Fin (n + 2) → Fin d)
        (ringWindow (by omega : 2 ≤ n + 2) (Fin.last n).castSucc a)) =
        (finTwoArrowEquiv (Fin d)).symm (x, y) := by
    funext a
    rw [penultimate]
    fin_cases a <;> simp
  rw [hf, hf]
  rfl

/-- Adding the last internal bond is a single contraction over the
previous last site. -/
theorem openProduct_succ_apply {n : ℕ} (u v : Fin (n + 1) → Fin d) (i j k l : Fin d) :
    B.openProduct (n + 1) (Fin.snoc (Fin.snoc u i) k) (Fin.snoc (Fin.snoc v j) l) =
      ∑ t, B.openProduct n (Fin.snoc u i) (Fin.snoc v t) * B.pairBond (t, k) (j, l) := by
  rw [B.openProduct_succ, Matrix.mul_apply,
    ← (Fin.snocEquiv (fun _ : Fin (n + 3) ↦ Fin d)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Fin.snocEquiv_apply, place_castSucc_snoc, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [B.bondAt_penultimate_apply]

theorem openProduct_zero :
    B.openProduct 0 = B.bond := by
  have he : ringWindow (by decide : 2 ≤ 2) 0 = Function.Embedding.refl _ := by
    ext i
    simp
  simp only [openProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.mul_one, bondAt, Fin.castSucc_zero, he]
  ext u v
  simp [placeAlong_apply]
  rfl

private theorem last_window (n : ℕ) (j : Fin 2) :
    ringWindow (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) j =
      if j = 0 then Fin.last (n + 1) else 0 := by
  fin_cases j <;> ext <;> simp [Fin.val_add, ringWindow_apply, Fin.val_castLE]

/-- The bond crossing the cut acts on the last and first letters, in
that order, and preserves all interior letters. -/
theorem bondAt_last_apply {n : ℕ} (u v : Fin n → Fin d) (i j k l : Fin d) :
    B.bondAt (by omega : 2 ≤ n + 2) (Fin.last (n + 1))
      (Fin.cons i (Fin.snoc u k)) (Fin.cons j (Fin.snoc v l)) =
      if u = v then B.pairBond (k, i) (l, j) else 0 := by
  rw [bondAt, placeAlong_apply]
  have he : (∀ t, (∀ a, ringWindow (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) a ≠ t) →
      (Fin.cons i (Fin.snoc u k) : Fin (n + 2) → Fin d) t =
        (Fin.cons j (Fin.snoc v l) : Fin (n + 2) → Fin d) t) ↔ u = v := by
    constructor
    · intro h
      funext t
      simpa using h t.castSucc.succ (by
        intro a
        rw [last_window]
        split <;> intro hh <;> have := congrArg Fin.val hh <;> simp at this; omega)
    · rintro rfl t ht
      simp only [Fin.forall_fin_two, last_window, ite_true, one_ne_zero, ite_false] at ht
      cases t using Fin.cases with
      | zero => exact (ht.2 rfl).elim
      | succ t =>
        cases t using Fin.lastCases with
        | last => exact (ht.1 rfl).elim
        | cast t => simp
  simp only [he]
  have hf (w : Fin n → Fin d) (x y : Fin d) :
      (fun a ↦ (Fin.cons x (Fin.snoc w y) : Fin (n + 2) → Fin d)
        (ringWindow (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) a)) =
        (finTwoArrowEquiv (Fin d)).symm (y, x) := by
    funext a
    rw [last_window]
    fin_cases a <;> simp
  rw [hf, hf]
  rfl

end MPOTensor.CommutingBond
