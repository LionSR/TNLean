/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Circuit
public import TNLean.MPS.AreaLaw.FilteredWires.Sites
import QICLean.ManyBody.Sites.OperatorSchmidtRank
import QICLean.Algebra.OperatorSchmidt.Bounds

/-!
# Physical gates on arrays of wires

Apply the local matrix-unit expansion *before* placement. In particular
the cost is determined by the dimension of the support and does not
contain the dimension of the whole wire. The circuit order is matrix
multiplication order, with the rightmost gate acting first.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody Real
open scoped Matrix Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {W : Type*} [Fintype W] [DecidableEq W] {L q : ℕ}

/-- A physical gate on an arbitrary subset of sites. -/
structure Gate (W : Type*) (L q : ℕ) where
  S : Finset (W × Fin L)
  matrix : Matrix (RegionConfig (fun _ ↦ Fin q) S) (RegionConfig (fun _ ↦ Fin q) S) ℂ

namespace Gate

/-- Coordinates of the sites in a finite region. -/
abbrev Local (q : ℕ) (D : Finset (W × Fin L)) := RegionConfig (fun _ ↦ Fin q) D

/-- Cut coordinates of the entire array. -/
abbrev Basis (q : ℕ) (D : Finset (W × Fin L)) :=
  Local q D × ComplConfig (fun _ ↦ Fin q) D

/-- The bijection simply joins the two configurations and curries them. -/
def wires (q : ℕ) (D : Finset (W × Fin L)) : Basis q D ≃ (W → Fin L → Fin q) :=
  (cutEquiv (fun _ ↦ Fin q) D).symm.trans (Equiv.curry W (Fin L) (Fin q))

variable (D : Finset (W × Fin L))

/-- The physical operator in the basis used to measure entanglement. -/
def placed (h : Gate W L q) : Matrix (Basis q D) (Basis q D) ℂ :=
  cutOperator D (place h.S h.matrix)

/-- The adjoint on the same support. -/
def dagger (h : Gate W L q) : Gate W L q := ⟨h.S, h.matrixᴴ⟩

/-- The total number of sites in the crossing gate supports, counted with
multiplicity. -/
def charge (h : Gate W L q) : ℕ :=
  if h.S ⊆ D ∨ Disjoint h.S D then 0 else h.S.card

/-- Ordered product of the placed gates. -/
def circuit (l : List (Gate W L q)) := (l.map (placed D)).prod

/-- The ordered gates for the squared norm, with separate copies on the
two sides. -/
def doubled (l : List (Gate W L q)) := (l.map dagger).reverse ++ l

theorem gram (l : List (Gate W L q)) :
    (circuit D l)ᴴ * circuit D l = circuit D (doubled l) := by
  have he (h : Gate W L q) : (placed D h)ᴴ = placed D h.dagger := by
    simp only [placed, dagger, cutOperator, reindex_apply, place_conjTranspose,
      conjTranspose_submatrix]
  simp [circuit, doubled, conjTranspose_list_prod, Function.comp_def, he]

omit [Fintype W] in
theorem doubled_weak {l : List (Gate W L q)} {ε : ℝ} (h : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) :
    ∀ i ∈ doubled l, ‖i.matrix - 1‖ ≤ ε := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    change ‖j.matrixᴴ - 1‖ ≤ ε
    have hh := l2_opNorm_conjTranspose (j.matrix - 1)
    rw [conjTranspose_sub, conjTranspose_one] at hh
    exact hh.le.trans (h j hj)
  · exact h i hi

/-- Each alternative is a single tensor product of physical matrix units
with identities off the gate support. -/
def unitAt (h : Gate W L q) (r : Local q h.S × Local q h.S) (v : W × Fin L) :
    Matrix (Fin q) (Fin q) ℂ :=
  if hv : v ∈ h.S then Matrix.single (r.1 ⟨v, hv⟩) (r.2 ⟨v, hv⟩) 1 else 1

/-- Regroup the local product operator by columns. -/
def column (h : Gate W L q) (r : Local q h.S × Local q h.S) (j : W) : WireOp L q :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q))
    (piKronecker (ι := fun _ ↦ Fin q) (κ := fun _ ↦ Fin q) fun k ↦ h.unitAt r (j, k))

theorem placed_unit (h : Gate W L q) (r : Local q h.S × Local q h.S) :
    cutOperator D (place h.S (Matrix.single r.1 r.2 (1 : ℂ))) =
      onWires (wires q D) (h.column r) := by
  rw [Matrix.single_eq_piKronecker, place_piKronecker]
  ext x y
  simp only [cutOperator, reindex_apply, submatrix_apply, piKronecker_apply,
    Fintype.prod_prod_type, onWires, column, StarAlgEquiv.symm_apply_apply]
  rfl

theorem expansion (h : Gate W L q) :
    placed D h = 1 + ∑ r : Local q h.S × Local q h.S,
      (h.matrix - 1) r.1 r.2 • onWires (wires q D) (h.column r) := by
  let f := (Matrix.reindexStarAlgEquiv ℂ ℂ (cutEquiv (fun _ ↦ Fin q) D)).toStarAlgHom.comp
    (placeHom (X := fun _ ↦ Fin q) h.S)
  have he := (local_expansion h.matrix).1
  simp only [← Matrix.single_eq_piKronecker] at he
  change f h.matrix = _
  conv_lhs => rw [he, map_add, map_one, map_sum]
  rw [Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_smul]
  exact congrArg ((h.matrix - 1) x y • ·) (placed_unit D h (x, y))

theorem rank_placed (hq : 1 ≤ q) (h : Gate W L q) :
    (placed D h).operatorSchmidtRank ≤ q ^ charge D h := by
  have hs : IsSupportedOn (place h.S h.matrix) h.S := place_mem_supportedOperators _
  rw [charge]
  split
  · rename_i hi
    rw [pow_zero]
    exact hs.operatorSchmidtRank_cutOperator_le_one hi
  · exact hs.operatorSchmidtRank_cutOperator_le_pow_card hq

/-- Gate count at the cut suffices, even for an arbitrary number of
nonunitary gates away from it. -/
theorem rank_circuit (hq : 1 ≤ q) (l : List (Gate W L q)) :
    (circuit D l).operatorSchmidtRank ≤ q ^ (l.map (charge D)).sum := by
  induction l with
  | nil =>
    simp only [circuit, List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
    exact operatorSchmidtRank_one_le
  | cons h l ih =>
    rw [List.map_cons, List.sum_cons, pow_add]
    exact (operatorSchmidtRank_mul_le (placed D h) (circuit D l)).trans
      (Nat.mul_le_mul (rank_placed D hq h) ih)

end Gate

end TNLean.MPS.AreaLaw.FilteredWires

end
