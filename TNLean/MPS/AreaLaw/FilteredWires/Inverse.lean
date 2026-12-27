/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Gate

/-!
# Surface cost in the inverse direction

Invert each gate on its own support and reverse the list. The total
crossing charge is unchanged, with no bound on the inverse norms.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody Real
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires.Gate

variable {W : Type*} [Fintype W] [DecidableEq W] {L q : ℕ}

/-- The inverse on the local space. -/
def inverse (h : Gate W L q) : Gate W L q := ⟨h.S, Ring.inverse h.matrix⟩

variable (D : Finset (W × Fin L)) {l : List (Gate W L q)}

theorem placed_inverse {h : Gate W L q} (hu : IsUnit h.matrix) :
    placed D h.inverse * placed D h = 1 := by
  let f := (Matrix.reindexStarAlgEquiv ℂ ℂ (cutEquiv (fun _ ↦ Fin q) D)).toStarAlgHom.comp
    (placeHom (X := fun _ ↦ Fin q) h.S)
  change f (Ring.inverse h.matrix) * f h.matrix = 1
  rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]

theorem circuit_inverse (hu : ∀ h ∈ l, IsUnit h.matrix) :
    circuit D (l.map inverse).reverse * circuit D l = 1 := by
  induction l with
  | nil => simp [circuit]
  | cons h l ih =>
    have he := placed_inverse D (hu _ (List.mem_cons_self ..))
    have ht := ih (fun i hi ↦ hu i (List.mem_cons_of_mem _ hi))
    simp only [circuit, List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, List.prod_cons, mul_one] at ht ⊢
    rw [mul_assoc, ← mul_assoc (placed D h.inverse), he, one_mul, ht]

/-- A logarithmic surface estimate for any list with the stated crossing charge. -/
theorem inverse_rank (hq : 1 ≤ q) {k R : ℕ}
    (hc : (l.map (charge D)).sum ≤ k * R ^ 2) :
    ((circuit D (l.map inverse).reverse).operatorSchmidtRank : ℝ) ≤
      exp (k * log q * R ^ 2) := by
  have he : (((l.map inverse).reverse).map (charge D)).sum = (l.map (charge D)).sum := by
    rw [List.map_reverse, List.sum_reverse, List.map_map]
    rfl
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hb := (rank_circuit D hq (l.map inverse).reverse).trans
    (Nat.pow_le_pow_right hq (he.trans_le hc))
  refine (Nat.cast_le.mpr hb).trans_eq ?_
  rw [Nat.cast_pow, ← exp_log (pow_pos hp (k * R ^ 2)), log_pow]
  push_cast
  ring_nf

end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
