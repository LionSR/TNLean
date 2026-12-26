/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Mul
public import QICLean.Analysis.Exponential.ProductFormula

/-!
# Matrix arithmetic with a count of the scalar operations

Programs over a type `Q` of elementary operations, in the query framework of CSLib. `Q` contains
the addition and the multiplication of two complex numbers, given by a structure `ScalarQueries`.
The programs compute sums, products and truncated exponentials of matrices entry by entry; every
scalar operation is one query. Arithmetic is exact.

## Main definitions and results

* `ScalarQueries` — addition and multiplication as queries.
* `ScalarQueries.mulMatrix`, `ScalarQueries.taylor` — the programs, with their values and counts.
* `norm_exp_sub_taylor_le` — the error of the truncated exponential.
-/

@[expose] public section

open Cslib Matrix

namespace TNLean

variable {Q : Type → Type}

/-! ### Tables and sums -/

section Table

variable {α : Type} [DecidableEq α] {β : α → Type} (oracle : {ι : Type} → Q ι → ι)

/-- Compute `f x` for the elements `x` of a list; the other values are `e x`. -/
def tabulate (e : ∀ a, β a) (f : ∀ a, FreeM Q (β a)) : List α → FreeM Q (∀ a, β a)
  | [] => pure e
  | x :: l => do
    let y ← f x
    let g ← tabulate e f l
    pure (Function.update g x y)

theorem eval_tabulate (e : ∀ a, β a) (f : ∀ a, FreeM Q (β a)) {l : List α} {a : α} (ha : a ∈ l) :
    FreeM.eval oracle (tabulate e f l) a = FreeM.eval oracle (f a) := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [tabulate, FreeM.eval_bind, FreeM.eval_pure]
    by_cases h : a = x
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h]
      exact ih ((List.mem_cons.mp ha).resolve_left h)

theorem countQueries_tabulate_le (e : ∀ a, β a) (f : ∀ a, FreeM Q (β a)) {c : ℕ} (l : List α)
    (h : ∀ a ∈ l, FreeM.countQueries oracle (f a) ≤ c) :
    FreeM.countQueries oracle (tabulate e f l) ≤ l.length * c := by
  induction l with
  | nil => simp [tabulate]
  | cons x l ih =>
    simp only [tabulate, FreeM.countQueries_bind, FreeM.countQueries_pure, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    rw [Nat.add_mul, one_mul]
    omega

end Table

section Entries

variable {n : Type} [Fintype n] [DecidableEq n] (oracle : {ι : Type} → Q ι → ι)

/-- Compute a matrix entry by entry. -/
noncomputable def ofEntries (f : n → n → FreeM Q ℂ) : FreeM Q (Matrix n n ℂ) :=
  (fun g : n × n → ℂ ↦ Matrix.of fun i j ↦ g (i, j)) <$>
    tabulate (β := fun _ ↦ ℂ) (fun _ ↦ 0) (fun p : n × n ↦ f p.1 p.2) Finset.univ.toList

theorem eval_ofEntries (f : n → n → FreeM Q ℂ) :
    FreeM.eval oracle (ofEntries f) = Matrix.of fun i j ↦ FreeM.eval oracle (f i j) := by
  rw [ofEntries, FreeM.eval_map]
  ext i j
  exact eval_tabulate oracle _ _ (Finset.mem_toList.mpr (Finset.mem_univ _))

theorem countQueries_ofEntries_le (f : n → n → FreeM Q ℂ) {c : ℕ}
    (h : ∀ i j, FreeM.countQueries oracle (f i j) ≤ c) :
    FreeM.countQueries oracle (ofEntries f) ≤ Fintype.card n ^ 2 * c := by
  rw [ofEntries, FreeM.countQueries_map]
  refine (countQueries_tabulate_le oracle _ _ _ fun p _ ↦ h p.1 p.2).trans_eq ?_
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, sq]

end Entries

/-- The addition and the multiplication of two complex numbers as elementary operations. -/
structure ScalarQueries (Q : Type → Type) where
  /-- Addition. -/
  add : ℂ → ℂ → Q ℂ
  /-- Multiplication. -/
  mul : ℂ → ℂ → Q ℂ

namespace ScalarQueries

variable (S : ScalarQueries Q)

/-- The oracle answers the arithmetic operations correctly. -/
structure IsCorrect (oracle : {ι : Type} → Q ι → ι) : Prop where
  add : ∀ x y, oracle (S.add x y) = x + y
  mul : ∀ x y, oracle (S.mul x y) = x * y

variable {oracle : {ι : Type} → Q ι → ι}

/-- The sum of the values of `f` over a list. -/
def sum {α : Type} (f : α → FreeM Q ℂ) : List α → FreeM Q ℂ
  | [] => pure 0
  | x :: l => do
    let y ← f x
    let s ← sum f l
    FreeM.lift (S.add y s)

variable {S}

theorem eval_sum (h : S.IsCorrect oracle) {α : Type} (f : α → FreeM Q ℂ) (l : List α) :
    FreeM.eval oracle (S.sum f l) = (l.map fun a ↦ FreeM.eval oracle (f a)).sum := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => simp [sum, ih, h.add]

theorem countQueries_sum_le {α : Type} (f : α → FreeM Q ℂ) {c : ℕ} (l : List α)
    (h : ∀ a ∈ l, FreeM.countQueries oracle (f a) ≤ c) :
    FreeM.countQueries oracle (S.sum f l) ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    simp only [sum, FreeM.countQueries_bind, FreeM.countQueries_lift, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    rw [Nat.add_mul, one_mul]
    omega

variable {n : Type} [Fintype n] [DecidableEq n] (S)

/-- The sum of two matrices. -/
noncomputable def addMatrix (A B : Matrix n n ℂ) : FreeM Q (Matrix n n ℂ) :=
  ofEntries fun i j ↦ FreeM.lift (S.add (A i j) (B i j))

/-- A scalar multiple of a matrix. -/
noncomputable def smulMatrix (c : ℂ) (A : Matrix n n ℂ) : FreeM Q (Matrix n n ℂ) :=
  ofEntries fun i j ↦ FreeM.lift (S.mul c (A i j))

/-- The product of two matrices. -/
noncomputable def mulMatrix (A B : Matrix n n ℂ) : FreeM Q (Matrix n n ℂ) :=
  ofEntries fun i k ↦ S.sum (fun j ↦ FreeM.lift (S.mul (A i j) (B j k))) Finset.univ.toList

/-- The sum of the matrices computed by `f` over a list. -/
noncomputable def sumMatrix {α : Type} (f : α → FreeM Q (Matrix n n ℂ)) :
    List α → FreeM Q (Matrix n n ℂ)
  | [] => pure 0
  | x :: l => do
    let A ← f x
    let B ← sumMatrix f l
    S.addMatrix A B

/-- The pair of `A^m / m!` and `∑_{k ≤ m} A^k / k!`. -/
noncomputable def taylorPair (A : Matrix n n ℂ) : ℕ → FreeM Q (Matrix n n ℂ × Matrix n n ℂ)
  | 0 => pure (1, 1)
  | m + 1 => do
    let p ← taylorPair A m
    let B ← S.mulMatrix p.1 A
    let C ← S.smulMatrix ((m + 1 : ℂ)⁻¹) B
    let D ← S.addMatrix p.2 C
    pure (C, D)

/-- The truncated exponential `∑_{k ≤ m} A^k / k!`. -/
noncomputable def taylor (A : Matrix n n ℂ) (m : ℕ) : FreeM Q (Matrix n n ℂ) :=
  Prod.snd <$> S.taylorPair A m

variable {S}

theorem eval_addMatrix (h : S.IsCorrect oracle) (A B : Matrix n n ℂ) :
    FreeM.eval oracle (S.addMatrix A B) = A + B := by
  ext i j; simp [addMatrix, eval_ofEntries, h.add]

theorem eval_smulMatrix (h : S.IsCorrect oracle) (c : ℂ) (A : Matrix n n ℂ) :
    FreeM.eval oracle (S.smulMatrix c A) = c • A := by
  ext i j; simp [smulMatrix, eval_ofEntries, h.mul]

theorem eval_mulMatrix (h : S.IsCorrect oracle) (A B : Matrix n n ℂ) :
    FreeM.eval oracle (S.mulMatrix A B) = A * B := by
  ext i k
  rw [mulMatrix, eval_ofEntries, of_apply, eval_sum h, Matrix.mul_apply]
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)) (Finset.sum_map_toList _ _)
  rw [FreeM.eval_lift, h.mul]

theorem eval_sumMatrix (h : S.IsCorrect oracle) {α : Type} (f : α → FreeM Q (Matrix n n ℂ))
    (l : List α) :
    FreeM.eval oracle (S.sumMatrix f l) = (l.map fun a ↦ FreeM.eval oracle (f a)).sum := by
  induction l with
  | nil => simp [sumMatrix]
  | cons x l ih => simp [sumMatrix, ih, eval_addMatrix h]

theorem eval_taylorPair (h : S.IsCorrect oracle) (A : Matrix n n ℂ) (m : ℕ) :
    FreeM.eval oracle (S.taylorPair A m) =
      ((m.factorial : ℂ)⁻¹ • A ^ m, ∑ k ∈ Finset.range (m + 1), (k.factorial : ℂ)⁻¹ • A ^ k) := by
  induction m with
  | zero => simp [taylorPair]
  | succ m ih =>
    simp only [taylorPair, FreeM.eval_bind, FreeM.eval_pure, ih, eval_mulMatrix h,
      eval_smulMatrix h, eval_addMatrix h]
    have h1 : ((m + 1 : ℂ)⁻¹) • ((m.factorial : ℂ)⁻¹ • A ^ m * A) =
        ((m + 1).factorial : ℂ)⁻¹ • A ^ (m + 1) := by
      rw [smul_mul_assoc, smul_smul, pow_succ, Nat.factorial_succ]
      push_cast; rw [mul_inv]
    rw [h1, Finset.sum_range_succ _ (m + 1)]

theorem eval_taylor (h : S.IsCorrect oracle) (A : Matrix n n ℂ) (m : ℕ) :
    FreeM.eval oracle (S.taylor A m) =
      ∑ k ∈ Finset.range (m + 1), (k.factorial : ℂ)⁻¹ • A ^ k := by
  rw [taylor, FreeM.eval_map, eval_taylorPair h]

theorem countQueries_addMatrix_le (A B : Matrix n n ℂ) :
    FreeM.countQueries oracle (S.addMatrix A B) ≤ Fintype.card n ^ 2 :=
  (countQueries_ofEntries_le oracle _ (c := 1) fun _ _ ↦ by simp).trans_eq (mul_one _)

theorem countQueries_smulMatrix_le (c : ℂ) (A : Matrix n n ℂ) :
    FreeM.countQueries oracle (S.smulMatrix c A) ≤ Fintype.card n ^ 2 :=
  (countQueries_ofEntries_le oracle _ (c := 1) fun _ _ ↦ by simp).trans_eq (mul_one _)

theorem countQueries_mulMatrix_le (A B : Matrix n n ℂ) :
    FreeM.countQueries oracle (S.mulMatrix A B) ≤ 2 * Fintype.card n ^ 3 := by
  refine (countQueries_ofEntries_le oracle _ (c := Fintype.card n * 2) fun i k ↦ ?_).trans_eq
    (by ring)
  refine (countQueries_sum_le (c := 1) _ _ fun _ _ ↦ by simp).trans_eq ?_
  rw [Finset.length_toList, Finset.card_univ]

theorem countQueries_sumMatrix_le {α : Type} (f : α → FreeM Q (Matrix n n ℂ)) {c : ℕ} (l : List α)
    (h : ∀ a ∈ l, FreeM.countQueries oracle (f a) ≤ c) :
    FreeM.countQueries oracle (S.sumMatrix f l) ≤ l.length * (c + Fintype.card n ^ 2) := by
  induction l with
  | nil => simp [sumMatrix]
  | cons x l ih =>
    simp only [sumMatrix, FreeM.countQueries_bind, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    have h3 := countQueries_addMatrix_le (S := S) (oracle := oracle)
      (FreeM.eval oracle (f x)) (FreeM.eval oracle (S.sumMatrix f l))
    rw [Nat.add_mul, one_mul]
    omega

theorem countQueries_taylor_le (A : Matrix n n ℂ) (m : ℕ) :
    FreeM.countQueries oracle (S.taylor A m) ≤ m * (4 * Fintype.card n ^ 3) := by
  rw [taylor, FreeM.countQueries_map]
  induction m with
  | zero => simp [taylorPair]
  | succ m ih =>
    simp only [taylorPair, FreeM.countQueries_bind, FreeM.countQueries_pure]
    have h1 : ∀ x y, FreeM.countQueries oracle (S.mulMatrix (n := n) x y) ≤
        2 * Fintype.card n ^ 3 := countQueries_mulMatrix_le
    have h2 : ∀ x y, FreeM.countQueries oracle (S.smulMatrix (n := n) x y) ≤
        Fintype.card n ^ 2 := countQueries_smulMatrix_le
    have h3 : ∀ x y, FreeM.countQueries oracle (S.addMatrix (n := n) x y) ≤
        Fintype.card n ^ 2 := countQueries_addMatrix_le
    have h4 : Fintype.card n ^ 2 ≤ Fintype.card n ^ 3 := by
      rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    rw [Nat.add_mul, one_mul, Nat.add_zero]
    refine (Nat.add_le_add ih (Nat.add_le_add (h1 _ _)
      (Nat.add_le_add ((h2 _ _).trans h4) ((h3 _ _).trans h4)))).trans ?_
    omega

end ScalarQueries

/-! ### The truncated exponential -/

section Exp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

open Finset in
/-- The error of the truncated exponential is at most `e^{3a} 2^{-(m+1)}` for `‖x‖ ≤ a`, and its
norm is at most `e^a`. -/
theorem norm_exp_sub_taylor_le {x : A} {a : ℝ} (hx : ‖x‖ ≤ a) (m : ℕ) :
    ‖NormedSpace.exp x - ∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • x ^ k‖ ≤
      Real.exp (3 * a) * (1 / 2) ^ (m + 1) ∧
    ‖∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • x ^ k‖ ≤ Real.exp a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hx
  have hb (n : ℕ) : ‖((n.factorial : ℂ)⁻¹) • x ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * a ^ n := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    gcongr
    exact (norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)
  have hr : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * a ^ n) (Real.exp a) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  constructor
  · have hs := (hasSum_nat_add_iff' (m + 1)).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x)
    have h1 := hs.norm_le_of_bounded (hr.mul_left ((((m + 1).factorial : ℕ) : ℝ)⁻¹ * a ^ (m + 1)))
      fun n ↦ (hb (n + (m + 1))).trans ?_
    · refine h1.trans ?_
      have h2 := Real.pow_div_factorial_le_exp (2 * a) (by positivity) (m + 1)
      have h3 : (((m + 1).factorial : ℕ) : ℝ)⁻¹ * a ^ (m + 1) ≤
          Real.exp (2 * a) * (1 / 2) ^ (m + 1) := by
        have h4 : (((m + 1).factorial : ℕ) : ℝ)⁻¹ * a ^ (m + 1) =
            (2 * a) ^ (m + 1) / ((m + 1).factorial : ℕ) * (1 / 2) ^ (m + 1) := by
          rw [mul_pow, div_mul_eq_mul_div, mul_right_comm, ← mul_pow]; norm_num
          ring
        rw [h4]; gcongr
      calc _ ≤ Real.exp (2 * a) * (1 / 2) ^ (m + 1) * Real.exp a := by gcongr
        _ = Real.exp (3 * a) * (1 / 2) ^ (m + 1) := by
            rw [show 3 * a = 2 * a + a by ring, Real.exp_add]; ring
    · have h2 : ((m + 1).factorial : ℝ) * (n.factorial : ℝ) ≤ ((n + (m + 1)).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans_le (Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.factorial_mul_factorial_dvd_factorial_add n _))
      calc ((n + (m + 1)).factorial : ℝ)⁻¹ * a ^ (n + (m + 1)) ≤
            (((m + 1).factorial : ℝ) * (n.factorial : ℝ))⁻¹ * a ^ (n + (m + 1)) := by gcongr
        _ = _ := by rw [mul_inv, pow_add]; ring
  · refine (norm_sum_le_of_le _ fun k _ ↦ hb k).trans ?_
    exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hr

end Exp

end TNLean
