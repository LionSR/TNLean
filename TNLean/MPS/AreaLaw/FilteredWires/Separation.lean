/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Partition
public import TNLean.MPS.AreaLaw.FilteredWires.Transfer

/-!
# Separation by vacuum cells

Events are gate summands and subtracted vacua. A cell sees only its incident
events, together with a possible mark on its boundary. Two event sets without
contact cannot occupy equal or consecutive cells. The resulting factorization
holds for arbitrary ordered products of complex operators.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A cell carries a local operator for each choice of incident events.
`marked` permits a pin on one or both of its edges. -/
structure Cell (V E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  incident : Finset V
  marked : Bool
  op : Bool → Finset V → E →L[ℂ] E

namespace Cell

variable {Ω : E} {N : V → Finset V} {B A T : Finset V} {b : Bool}
    {x y : Cell V E} {l : List (Cell V E)}

/-- The unoccupied cell, with no prescribed pin. -/
def Idle (x : Cell V E) (b : Bool) (A : Finset V) : Prop :=
  (b && x.marked) = false ∧ Disjoint A x.incident

/-- Only the intersection with the set of incident events is visible. -/
def eval (Ω : E) (x : Cell V E) (b : Bool) (A : Finset V) : E →L[ℂ] E := by
  classical
  exact if x.Idle b A then vacuum Ω else x.op (b && x.marked) (A ∩ x.incident)

/-- Transfer in the physical order along a wire. -/
def word (Ω : E) (b : Bool) (A : Finset V) (l : List (Cell V E)) : E →L[ℂ] E :=
  (l.map (fun x ↦ x.eval Ω b A)).prod

/-- The vacuum expectation of a wire word. -/
def value (Ω : E) (b : Bool) (l : List (Cell V E)) (A : Finset V) : ℂ :=
  ⟪Ω, word Ω b A l Ω⟫_ℂ

/-- All contacts from one cell to another occur in the specified neighbourhoods. -/
def Contacts (N : V → Finset V) (B : Finset V) (x y : Cell V E) : Prop :=
  (∀ i ∈ x.incident, y.incident ⊆ N i) ∧ (x.marked = true → y.incident ⊆ B)

/-- Include contacts within a cell and between consecutive cells in both directions. -/
def Local (N : V → Finset V) (B : Finset V) : List (Cell V E) → Prop
  | [] => True
  | x :: l => Contacts N B x x ∧
      (∀ y ∈ l.head?, Contacts N B x y ∧ Contacts N B y x) ∧ Local N B l

private theorem idle_of_contact (h : Contacts N B x y)
    (ht : Disjoint T ((if b then B else ∅) ∪ A.biUnion N))
    (hx : ¬ x.Idle b A) : y.Idle false T := by
  refine ⟨rfl, disjoint_left.mpr fun j hj hy ↦ disjoint_left.mp ht hj ?_⟩
  by_cases hm : (b && x.marked) = false
  · have hn : ¬Disjoint A x.incident := fun ha ↦ hx ⟨hm, ha⟩
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hn
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, h.1 i hi' hy⟩)
  · obtain ⟨hb, hx'⟩ : b = true ∧ x.marked = true := by simpa using hm
    exact mem_union_left _ (by simpa [hb] using h.2 hx' hy)

private theorem eval_idle (h : x.Idle b A) : x.eval Ω b A = vacuum Ω := by
  simp [eval, h]

private theorem eval_right (h : x.Idle false T) : x.eval Ω b (A ∪ T) = x.eval Ω b A := by
  have hd := h.2
  simp [eval, Idle, hd, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hd]

private theorem eval_left (h : x.Idle b A) : x.eval Ω b (A ∪ T) = x.eval Ω false T := by
  simp [eval, Idle, h.1, h.2, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp h.2]

private theorem word_cons (x : Cell V E) (l : List (Cell V E)) :
    word Ω b A (x :: l) = x.eval Ω b A * word Ω b A l := by simp [word]

private theorem value_idle (hΩ : ‖Ω‖ = 1) (hx : x.Idle b A) :
    value Ω b (x :: l) A = value Ω b l A := by
  simp [value, word_cons, eval_idle hx, inner_smul_right, hΩ]

private theorem split_word (hΩ : ‖Ω‖ = 1) (h : Local N B l)
    (b : Bool) (ht : Disjoint T ((if b then B else ∅) ∪ A.biUnion N)) :
    value Ω b l (A ∪ T) = value Ω b l A * value Ω false l T ∧
    ((∀ x ∈ l.head?, x.Idle b A) →
      word Ω b (A ∪ T) l Ω = value Ω b l A • word Ω false T l Ω) ∧
    ((∀ x ∈ l.head?, x.Idle false T) →
      word Ω b (A ∪ T) l Ω = value Ω false l T • word Ω b A l Ω) := by
  induction l with
  | nil => simp [value, word, hΩ]
  | cons x l ih =>
    obtain ⟨hxx, hc, hl⟩ := h
    obtain ⟨he, ha, hr⟩ := ih hl
    by_cases hx : x.Idle b A
    · by_cases hy : x.Idle false T
      · simp only [value_idle hΩ hx, value_idle hΩ hy]
        have hu : x.Idle b (A ∪ T) := ⟨hx.1, disjoint_union_left.mpr ⟨hx.2, hy.2⟩⟩
        rw [value_idle hΩ hu]
        refine ⟨he, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> unfold value at he ⊢ <;>
          simp only [word_cons, eval_idle hu, eval_idle hx, eval_idle hy, mul_apply_eq_comp,
            vacuum_apply, he, smul_smul, mul_comm]
      have hnext (y) (hy' : y ∈ l.head?) : y.Idle b A := by
        by_contra hn
        exact hy (idle_of_contact (hc y hy').2 ht hn)
      have hh : word Ω b (A ∪ T) (x :: l) Ω =
          value Ω b (x :: l) A • word Ω false T (x :: l) Ω := by
        rw [word_cons, eval_left hx, word_cons, value_idle hΩ hx, mul_apply_eq_comp,
          ha hnext, map_smul, mul_apply_eq_comp]
      refine ⟨?_, fun _ ↦ hh, fun h' ↦ (hy (h' x (by simp))).elim⟩
      unfold value at *
      rw [hh, inner_smul_right]
    · have hy := idle_of_contact hxx ht hx
      have hnext (y) (hy' : y ∈ l.head?) : y.Idle false T :=
        idle_of_contact (hc y hy').1 ht hx
      have hh : word Ω b (A ∪ T) (x :: l) Ω =
          value Ω false (x :: l) T • word Ω b A (x :: l) Ω := by
        rw [word_cons, eval_right hy, word_cons, value_idle hΩ hy, mul_apply_eq_comp,
          hr hnext, map_smul, mul_apply_eq_comp]
      refine ⟨?_, fun h' ↦ (hx (h' x (by simp))).elim, fun _ ↦ hh⟩
      unfold value at *
      rw [hh, inner_smul_right, mul_comm]

/-- Ordinary and pinned contractions factor across every empty separator. -/
theorem factorsAway (hΩ : ‖Ω‖ = 1) (h : Local N B l) (b : Bool) :
    FactorsAway N (value Ω false l) (value Ω b l) (if b then B else ∅) :=
  fun _ _ _ ht ↦ (split_word hΩ h b ht).1

theorem value_empty (hΩ : ‖Ω‖ = 1) (l : List (Cell V E)) :
    value Ω false l ∅ = 1 := by
  induction l with
  | nil => simp [value, word, hΩ]
  | cons x l ih =>
    exact (value_idle hΩ (show x.Idle false ∅ from ⟨rfl, disjoint_empty_left _⟩)).trans ih

end Cell

end TNLean.MPS.AreaLaw.FilteredWires

end
