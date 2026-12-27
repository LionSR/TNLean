/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.CellProduct
import QICLean.Analysis.Norm.MatrixL2Contraction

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
  {X : V → W × Fin L → Matrix (Fin q) (Fin q) ℂ}

/-- Index the matrix units of one physical gate. -/
def Tagged (a : V → ℂ) (X : V → W × Fin L → Matrix (Fin q) (Fin q) ℂ)
    (h : Gate W L q) (S : Finset V) : Prop :=
  ∃ e : S ≃ Local q h.S × Local q h.S,
    ∀ x : S, a x = (h.matrix - 1) (e x).1 (e x).2 ∧ X x = h.unitAt (e x)

omit [DecidableEq V] in
theorem Tagged.bound {h : Gate W L q} {S : Finset V} (he : Tagged a X h S) (x : V)
    (hx : x ∈ S) : ‖a x‖ ≤ ‖h.matrix - 1‖ := by
  obtain ⟨e, he⟩ := he
  rw [(he ⟨x, hx⟩).1]
  exact norm_apply_le_l2_opNorm _ _ _

omit [DecidableEq V] in
theorem event_norm (h : List.Forall₂ (Tagged a X) l s) :
    ∀ S ∈ s, ∀ x ∈ S, ∀ v, ‖X x v‖ ≤ 1 := by
  induction h with
  | nil => simp
  | cons hi _ ih =>
    intro T ht x hx v
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨e, he⟩ := hi
      rw [(he ⟨x, hx⟩).2, unitAt]
      split
      · exact (Matrix.l2_opNorm_single_one _ _).le
      · rw [Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
    · exact ih T ht x hx v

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
    placed D h = 1 + ∑ x ∈ S, a x • onWires (wires q D)
      (fun j ↦ along (fun i ↦ X x (j, i))) := by
  obtain ⟨e, he⟩ := he
  rw [expansion, ← e.sum_comp, ← sum_attach S]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [(he x).1, (he x).2]
  rfl

omit [DecidableEq V] in
theorem expand_all (h : List.Forall₂ (Tagged a X) l s) :
    circuit D l = (s.map fun S ↦ 1 + ∑ x ∈ S, a x • onWires (wires q D)
      (fun j ↦ along (fun i ↦ X x (j, i)))).prod := by
  induction h with
  | nil => rfl
  | cons hi _ ih =>
    simp only [circuit, List.map_cons, List.prod_cons] at ih ⊢
    rw [Tagged.expand D hi, ih]

variable {w : W → Wire V (WireSpace L q)}

/-- The incidence data of a physical circuit. Each site belongs to exactly
one cell. Each gate alternative is visible wherever it acts, and some
nonempty cell sees all alternatives of each gate. -/
structure Presentation (w : W → Wire V (WireSpace L q)) (a : V → ℂ)
    (l : List (Gate W L q)) where
  groups : List (Finset V)
  distinct : groups.Pairwise Disjoint
  X : V → W × Fin L → Matrix (Fin q) (Fin q) ℂ
  alternatives : List.Forall₂ (Tagged a X) (doubled l) groups
  key : W → Block V (WireSpace L q) → V
  privateCells : Private w (events groups) key
  support : W → Block V (WireSpace L q) → Finset (Fin L)
  cover : ∀ j i, (w j).blocks.countP (fun b ↦ decide (i ∈ support j b)) = 1
  visible : ∀ j, ∀ b ∈ (w j).blocks, ∀ i ∈ support j b, ∀ x ∈ events groups,
    x ∉ b.incident → X x (j, i) = 1
  shared : ∀ S ∈ groups, ∃ j, ∃ b ∈ (w j).blocks, S ⊆ b.incident ∧ (support j b).Nonempty

/-- Each cell sees precisely the ordered factors at its sites. -/
def Presentation.physical (f : Presentation w a l) (A : Finset V) (j : W)
    (b : Block V (WireSpace L q)) : WireOp L q :=
  along (collect f.groups (fun x i ↦ f.X x (j, i)) b.incident A (f.support j b))

def Presentation.expand [Fintype V] (f : Presentation w a l) :
    GateExpansion w a (wires q D) (circuit D l) :=
  GateExpansion.ofGates f.groups f.distinct (fun x j ↦ along (fun i ↦ f.X x (j, i)))
    f.key f.physical f.privateCells ((gram D l).trans (expand_all D f.alternatives))
    (fun _ _ ha j ↦ collected_product (F := fun x i ↦ f.X x (j, i))
      (incident := Block.incident) (f.cover j) (f.visible j) ha)
    (fun _ _ S hs hc ↦ by
      obtain ⟨j, b, hb, hi, hn⟩ := f.shared S hs
      exact ⟨j, List.prod_eq_zero (List.mem_map.mpr
        ⟨b, hb, collected_zero (F := fun x i ↦ f.X x (j, i)) hs hc hi hn⟩)⟩)

omit [Fintype W] in
theorem Presentation.bound (f : Presentation w a l) {ε : ℝ}
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) : ∀ x ∈ events f.groups, ‖a x‖ ≤ ε :=
  event_bound f.alternatives (doubled_weak hw)

end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
