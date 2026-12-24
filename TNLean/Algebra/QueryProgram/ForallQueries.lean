/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Data.Finset.Union

/-!
# Properties of the queries issued by a program

For a program over an arbitrary query type and an oracle answering its queries, this file defines
the predicate that every query issued along the execution has a given property, compares the
number of queries with a weighted cost, and iterates a program over a finite family.

## Main definitions

* `TNLean.ForallQueries`: every query issued along the execution has a property.
* `TNLean.unionOver`: the union of the results of a program over a list.

## Main results

* `TNLean.countQueries_le_cost`, `TNLean.cost_le_countQueries_mul_max`:
  the number of queries against the cost, when each query costs at least one, or at most `M`.
-/

@[expose] public section

open Cslib

namespace TNLean

variable {Q : Type → Type} {α β : Type}

/-- Every query issued along the execution of `p` with `oracle` satisfies `P`. -/
def ForallQueries (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop) :
    FreeM Q α → Prop
  | .pure _ => True
  | .liftBind op cont => P op ∧ ForallQueries oracle P (cont (oracle op))

@[simp]
theorem forallQueries_pure (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop)
    (a : α) : ForallQueries oracle P (pure a : FreeM Q α) ↔ True := Iff.rfl

@[simp]
theorem forallQueries_liftBind (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop)
    {ι : Type} (op : Q ι) (cont : ι → FreeM Q α) :
    ForallQueries oracle P (FreeM.lift op >>= cont) ↔
      P op ∧ ForallQueries oracle P (cont (oracle op)) := Iff.rfl

@[simp]
theorem forallQueries_lift (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop)
    {ι : Type} (op : Q ι) :
    ForallQueries oracle P (FreeM.lift op) ↔ P op := by
  change P op ∧ True ↔ P op
  simp

@[simp]
theorem forallQueries_bind (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop)
    (t : FreeM Q α) (f : α → FreeM Q β) :
    ForallQueries oracle P (t >>= f) ↔
      ForallQueries oracle P t ∧ ForallQueries oracle P (f (FreeM.eval oracle t)) := by
  induction t with
  | pure a =>
    change ForallQueries oracle P (f a) ↔ True ∧ ForallQueries oracle P (f a)
    simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, bind_assoc, forallQueries_liftBind, forallQueries_liftBind,
      FreeM.eval_liftBind, ih, and_assoc]

/-- The number of queries is at most the cost when every query costs at least one unit. -/
theorem countQueries_le_cost (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (hw : ∀ {ι : Type} (op : Q ι), 1 ≤ weight op) (p : FreeM Q α) :
    FreeM.countQueries oracle p ≤ FreeM.cost oracle weight p := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, FreeM.cost_liftBind]
    exact Nat.add_le_add (hw op) (ih _)

/-- If every executed query has weight at most `M`, total cost is at most `countQueries * M`. -/
theorem cost_le_countQueries_mul_max (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (M : ℕ) (p : FreeM Q α)
    (hM : ForallQueries oracle (fun op ↦ weight op ≤ M) p) :
    FreeM.cost oracle weight p ≤ FreeM.countQueries oracle p * M := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, FreeM.cost_liftBind, FreeM.countQueries_liftBind, Nat.add_mul, one_mul]
    rw [FreeM.bind_eq_bind, forallQueries_liftBind] at hM
    exact Nat.add_le_add hM.1 (ih _ hM.2)

/-! ### Iterating a program over a finite family -/

variable [DecidableEq β]

/-- Run a program at every element of a list and take the union of the finite sets it
returns. -/
def unionOver : List α → (α → FreeM Q (Finset β)) → FreeM Q (Finset β)
  | [], _ => pure ∅
  | x :: xs, f => do
    let s ← f x
    let t ← unionOver xs f
    pure (s ∪ t)

@[simp]
theorem unionOver_nil (f : α → FreeM Q (Finset β)) : unionOver [] f = pure ∅ := rfl

@[simp]
theorem unionOver_cons (x : α) (xs : List α) (f : α → FreeM Q (Finset β)) :
    unionOver (x :: xs) f = (do
      let s ← f x
      let t ← unionOver xs f
      pure (s ∪ t)) := rfl

/-- Evaluating the iteration gives the union of the evaluations over the elements of the
list. -/
theorem eval_unionOver [DecidableEq α] (oracle : {ι : Type} → Q ι → ι) (l : List α)
    (f : α → FreeM Q (Finset β)) :
    FreeM.eval oracle (unionOver l f) =
      l.toFinset.biUnion fun x ↦ FreeM.eval oracle (f x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [unionOver_cons, FreeM.eval_bind, FreeM.eval_pure, ih, List.toFinset_cons,
      Finset.biUnion_insert]

/-- The cost of the iteration is the sum of the costs over the list. -/
theorem cost_unionOver {T : Type} [AddCommMonoid T] (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T) (l : List α) (f : α → FreeM Q (Finset β)) :
    FreeM.cost oracle weight (unionOver l f) =
      (l.map fun x ↦ FreeM.cost oracle weight (f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [unionOver_cons, FreeM.cost_bind, FreeM.cost_pure, add_zero, ih, List.map_cons,
      List.sum_cons]

/-- A bound for the number of queries of the iteration. -/
theorem countQueries_unionOver_le (oracle : {ι : Type} → Q ι → ι) (f : α → FreeM Q (Finset β))
    {c : ℕ} (l : List α)
    (h : ∀ a ∈ l, FreeM.countQueries oracle (f a) ≤ c) :
    FreeM.countQueries oracle (unionOver l f) ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [unionOver_cons, FreeM.countQueries_bind, FreeM.countQueries_pure,
      List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    rw [Nat.add_mul, one_mul]
    omega

/-- A predicate holds on every query of the iteration iff it holds at every list element. -/
theorem forallQueries_unionOver (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop)
    (l : List α) (f : α → FreeM Q (Finset β)) :
    ForallQueries oracle P (unionOver l f) ↔ ∀ x ∈ l, ForallQueries oracle P (f x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [unionOver_cons, forallQueries_bind, forallQueries_pure, and_true, ih,
      List.mem_cons, forall_eq_or_imp]

end TNLean
