/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Gate

/-!
# Indexing the alternatives of a physical circuit

Give the matrix-unit alternatives of each gate and its adjoint distinct
indices. The indices determine both the coefficients and the single-wire
operators. Grouping by cell preserves order within a cell.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.FilteredWires.Gate

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {L q : ℕ}
  {l : List (Gate W L q)} {s : List (Finset V)} {a : V → ℂ}
  {X : V → W → WireOp L q}

/-- Index the matrix units of one physical gate. -/
def Tagged (a : V → ℂ) (X : V → W → WireOp L q) (h : Gate W L q) (S : Finset V) : Prop :=
  ∃ e : S ≃ Local q h.S × Local q h.S,
    ∀ x : S, a x = (h.matrix - 1) (e x).1 (e x).2 ∧ X x = h.column (e x)

omit [DecidableEq V] in
theorem Tagged.bound {h : Gate W L q} {S : Finset V} (he : Tagged a X h S) (x : V)
    (hx : x ∈ S) : ‖a x‖ ≤ ‖h.matrix - 1‖ := by
  obtain ⟨e, he⟩ := he
  rw [(he ⟨x, hx⟩).1]
  exact norm_apply_le_l2_opNorm _ _ _

private theorem event_bound (h : List.Forall₂ (Tagged a X) l s) {ε : ℝ}
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) : ∀ x ∈ events s, ‖a x‖ ≤ ε := by
  induction h with
  | nil => simp [events]
  | @cons i S l s hi _ ih =>
    intro x hx
    have he : events (S :: s) = S ∪ events s := by simp [events]
    rw [he] at hx
    rcases mem_union.mp hx with hx | hx
    · exact (hi.bound x hx).trans (hw i (List.mem_cons_self ..))
    · exact ih (fun j hj ↦ hw j (List.mem_cons_of_mem _ hj)) x hx

variable [Fintype W] (D : Finset (W × Fin L))

omit [DecidableEq V] in
theorem Tagged.expand {h : Gate W L q} {S : Finset V} (he : Tagged a X h S) :
    placed D h = 1 + ∑ x ∈ S, a x • onWires (wires q D) (X x) := by
  obtain ⟨e, he⟩ := he
  rw [expansion, ← e.sum_comp, ← sum_attach S]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [(he x).1, (he x).2]

omit [DecidableEq V] in
theorem expand_all (h : List.Forall₂ (Tagged a X) l s) :
    circuit D l = (s.map fun S ↦ 1 + ∑ x ∈ S, a x • onWires (wires q D) (X x)).prod := by
  induction h with
  | nil => rfl
  | cons hi _ ih =>
    simp only [circuit, List.map_cons, List.prod_cons] at ih ⊢
    rw [Tagged.expand D hi, ih]

variable {w : W → Wire V (WireSpace L q)}

/-- Local presentation of a physical circuit. Every selection of at most
one matrix unit per gate must have its ordered wire product collected by
cells. Every selection with a conflict must give zero on some incident
wire. The physical Gram expansion and the coefficient bounds are derived. -/
structure Presentation (w : W → Wire V (WireSpace L q)) (a : V → ℂ)
    (l : List (Gate W L q)) where
  groups : List (Finset V)
  distinct : groups.Pairwise Disjoint
  X : V → W → WireOp L q
  alternatives : List.Forall₂ (Tagged a X) (doubled l) groups
  key : W → Block V (WireSpace L q) → V
  physical : Finset V → W → Block V (WireSpace L q) → WireOp L q
  privateCells : Private w (events groups) key
  grouped : ∀ A ⊆ events groups, (∀ s ∈ groups, (A ∩ s).card ≤ 1) → ∀ j,
    (w j).physical (physical A j) =
      (groups.map fun s ↦ choice (fun x ↦ X x j) (A ∩ s)).prod
  conflict : ∀ A ⊆ events groups, ∀ s ∈ groups, 1 < (A ∩ s).card →
    ∃ j, (w j).physical (physical A j) = 0

def Presentation.expand [Fintype V] (f : Presentation w a l) :
    GateExpansion w a (wires q D) (circuit D l) :=
  GateExpansion.ofGates f.groups f.distinct f.X f.key f.physical f.privateCells
    ((gram D l).trans (expand_all D f.alternatives)) f.grouped f.conflict

omit [Fintype W] in
theorem Presentation.bound (f : Presentation w a l) {ε : ℝ}
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) : ∀ x ∈ events f.groups, ‖a x‖ ≤ ε :=
  event_bound f.alternatives (doubled_weak hw)

end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
