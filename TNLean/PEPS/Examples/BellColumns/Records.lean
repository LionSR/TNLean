/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Columns
public import TNLean.PEPS.AreaLaw.WordRecord.Column

/-!
# Colour records of the hopping model

Bulk motion exchanges an occupied rung with a neighbouring hole. Removing
all holes leaves the same sequence of colours. If the bottom rung is
excluded from the record, a hop across the resulting cut can add or
remove only the first letter.
-/

@[expose] public section

open Finset WordRecord

namespace BellColumns

variable {I : Type} {n : ℕ}

/-- A hole contributes no letter and each colour contributes a positive generator. -/
def letter (s : Spin) : Option (Spin × Bool) :=
  if s = hole then none else some (s, true)

private theorem letter_eq_none {s : Spin} : letter s = none ↔ s = hole := by simp [letter]

/-- The ordered colours in each column, skipping unoccupied rungs. -/
def record (x : Board I n) (i : I) := columnWord fun k ↦ letter (x (i, k))

/-- The subboard strictly above the lowest rung in each column. -/
def interior (x : Board I (n + 1)) : Board I n := fun t ↦ x (t.1, t.2.succ)

private theorem filterMap_exchange {α : Type*} (k : Fin n) (f g : Fin (n + 1) → Option α)
    (h₁ : f k.castSucc = g k.succ) (h₂ : f k.succ = g k.castSucc)
    (h₀ : g k.castSucc = none ∨ g k.succ = none)
    (h : ∀ j, j ≠ k.castSucc → j ≠ k.succ → f j = g j) :
    (List.ofFn f).filterMap id = (List.ofFn g).filterMap id := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      have he : (fun j : Fin n ↦ f j.succ.succ) = fun j ↦ g j.succ.succ :=
        funext fun j ↦ h j.succ.succ (by simp)
          (fun e ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp e))
      rw [Fin.castSucc_zero] at h₁ h₂ h₀
      simp only [List.ofFn_succ, he, h₁, h₂]
      rcases h₀ with h₀ | h₀ <;> simp only [h₀, List.filterMap_cons, id_eq]
    | succ k =>
      have ht := ih k (fun j ↦ f j.succ) (fun j ↦ g j.succ) h₁ h₂ h₀
        (fun j ha hb ↦ h j.succ (by simpa [Fin.castSucc_succ] using ha) (by simpa using hb))
      rw [List.ofFn_succ, List.ofFn_succ (f := g),
        h 0 (Fin.succ_ne_zero k.castSucc).symm (Fin.succ_ne_zero k.succ).symm]
      simp only [List.filterMap_cons, ht]

private theorem columnWord_dist_le_one {α : Type*} [DecidableEq α]
    (f g : Fin (n + 1) → Option (α × Bool)) (h₀ : f 0 = none ∨ g 0 = none)
    (h : ∀ j : Fin n, f j.succ = g j.succ) :
    WordRecord.dist (columnWord f) (columnWord g) ≤ 1 := by
  apply (dist_reduce_le _ _).trans
  rw [List.ofFn_succ, List.ofFn_succ (f := g), funext h]
  have one (a : Option (α × Bool)) (l : List (Option (α × Bool))) :
      WordRecord.dist (l.filterMap id) ((a :: l).filterMap id) ≤ 1 := by
    cases a with
    | none => simp
    | some a =>
      apply le_of_eq
      exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨a, .inl rfl⟩
  rcases h₀ with h₀ | h₀
  · rw [h₀]
    exact one _ _
  · rw [h₀, WordRecord.dist_comm]
    exact one _ _

variable [Fintype I] [DecidableEq I]

private theorem link_exchange {i : I} {k : Fin n} {x y : Board I n}
    (h : link i k x y ≠ 0) (hne : x ≠ y) :
    x (i, k.castSucc) = y (i, k.succ) ∧ x (i, k.succ) = y (i, k.castSucc) ∧
    (y (i, k.castSucc) = hole ∨ y (i, k.succ) = hole) ∧
    ∀ a, a ≠ (i, k.castSucc) → a ≠ (i, k.succ) → x a = y a := by
  obtain ⟨rfl, h₀⟩ := (eq_or_swap_of_hop_ne_zero h).resolve_left hne
  exact ⟨congrArg y (Equiv.swap_apply_left _ _), congrArg y (Equiv.swap_apply_right _ _),
    by tauto, fun _ ha hb ↦ congrArg y (Equiv.swap_apply_of_ne_of_ne ha hb)⟩

/-- An individual allowed hop cannot change any colour word. -/
theorem record_eq_of_link_ne_zero {i : I} {k : Fin n} {x y : Board I n}
    (hk : link i k x y ≠ 0) (j : I) : record x j = record y j := by
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨h₁, h₂, h₀, hrest⟩ := link_exchange hk hxy
  unfold record
  by_cases hj : j = i
  · subst j
    unfold columnWord
    apply congrArg FreeGroup.reduce
    apply filterMap_exchange k _ _ (congrArg letter h₁) (congrArg letter h₂)
    · simpa only [letter_eq_none] using h₀
    · exact fun a ha hb ↦ congrArg letter (hrest _ (by simp [ha]) (by simp [hb]))
  · exact congrArg columnWord (funext fun a ↦
      congrArg letter (hrest (j, a) (by simp [hj]) (by simp [hj])))

/-- Every nonzero matrix element of the free-end Hamiltonian preserves the colour words. -/
theorem record_eq_of_bulk_ne_zero {x y : Board I n} (h : bulk I n x y ≠ 0) (j : I) :
    record x j = record y j := by
  by_cases hxy : x = y
  · rw [hxy]
  simp only [bulk, Matrix.add_apply, Matrix.sum_apply, guardTerm, Matrix.diagonal_apply,
    hxy, ite_false, sum_const_zero, zero_add] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hi
  exact record_eq_of_link_ne_zero hk j

/-- The link across the cut leaves all other records fixed and costs at most one edit. -/
theorem interior_record_of_bottom_link_ne_zero {i : I} {x y : Board I (n + 1)}
    (h : link i (0 : Fin (n + 1)) x y ≠ 0) :
    (∀ j, j ≠ i → record (interior x) j = record (interior y) j) ∧
      WordRecord.dist (record (interior x) i) (record (interior y) i) ≤ 1 := by
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨_, h₂, h₀, hrest⟩ := link_exchange h hxy
  constructor
  · intro j hj
    exact congrArg columnWord (funext fun a ↦
      congrArg letter (hrest (j, a.succ) (by simp [hj]) (by simp [hj])))
  · apply columnWord_dist_le_one
    · simpa only [interior, letter_eq_none, h₂] using h₀
    · intro a
      exact congrArg letter (hrest (i, a.succ.succ) (by simp)
        (fun e ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp (Prod.mk.inj e).2)))

end BellColumns
