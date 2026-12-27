/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Columns
public import TNLean.PEPS.Examples.BellColumns.Slow

/-!
# Full and regional Hamiltonians of a slab of singlet columns

Rung zero consists of one physical qutrit on each side of the bottom
face. The remaining rungs are internal. An extra chain runs up a side
face. Each exchange spin is paired across the cut with an exterior spin.
Removing the crossing terms frees the inside halves of the bottom rungs
and removes all the penalties on side pairs.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace BellColumns

namespace Slow

/-- The transverse pairs are ordered by the side chain, then its exterior copy. -/
abbrev Pair (n : ℕ) := State n × State n

/-- Each pair is pinned to `00` by one crossing projector. -/
def field {n : ℕ} (k : Fin (n + 1)) : Matrix (Pair n) (Pair n) ℂ :=
  diagonal fun p ↦ if p.1 k = false ∧ p.2 k = false then 0 else 1

/-- The full side Hamiltonian. -/
def coupled (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  H n ⊗ₖ (1 : Matrix (State n) (State n) ℂ) + ∑ k, field k

/-- The empty pair of chains. -/
def empty (n : ℕ) : Pair n := (fun _ ↦ false, fun _ ↦ false)

theorem field_pos {n : ℕ} (k : Fin (n + 1)) : (field k).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun _ ↦ by split <;> simp

theorem penalty_le_coupled (n : ℕ) : siteBasisPenalty (empty n) ≤ coupled n := by
  let d (p : Pair n) (k) : ℂ := if p.1 k = false ∧ p.2 k = false then 0 else 1
  have he : (∑ k, field (n := n) k) = diagonal fun p ↦ ∑ k, d p k := by
    ext x y
    by_cases h : x = y <;> simp [field, d, h, Matrix.sum_apply]
  unfold coupled
  refine le_trans ?_ (le_add_of_nonneg_left
    ((H_posSemidef _).kronecker PosSemidef.one).nonneg)
  rw [he]
  refine penalty_le_diagonal _ _ (by simp [d, empty]) fun p hp ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, ¬(p.1 k = false ∧ p.2 k = false) := by
    by_contra! h
    exact hp (Prod.ext (funext fun k ↦ (h k).1) (funext fun k ↦ (h k).2))
  exact le_trans (by simp [d, hk] : 1 ≤ d p k)
    (single_le_sum (fun _ _ ↦ by unfold d; split <;> simp) (mem_univ k))

theorem coupled_mulVec_zero (n : ℕ) : coupled n *ᵥ Pi.single (empty n) 1 = 0 := by
  have h := H_mulVec_vacuum n
  rw [mulVec_single_one] at h
  rw [coupled, add_mulVec, sum_mulVec, sum_eq_zero (fun k _ ↦ by simp [field, empty]), add_zero,
    mulVec_single_one]
  funext x
  change H n x.1 (fun _ ↦ false) * _ = 0
  rw [show H n x.1 (fun _ ↦ false) = 0 from congrFun h x.1, zero_mul]

end Slow

/-- Configuration space of the full system in the rung basis. -/
abbrev Total (I : Type) (n : ℕ) := Board I (n + 1) × Slow.Pair n

/-- The interior, including the free inside qutrit of each split rung. -/
abbrev Inside (I : Type) (n : ℕ) := (Board I n × Slow.State n) × (I → Fin 3)

variable (I : Type) [Fintype I] [DecidableEq I] (n : ℕ)

/-- In the physical basis this vector has a singlet across every bottom pair. -/
def vacuum : Total I n := (fun _ ↦ hole, Slow.empty n)

/-- Sum over the interior and boundary terms. -/
def full : Matrix (Total I n) (Total I n) ℂ :=
  pinned I (n + 1) ⊗ₖ (1 : Matrix (Slow.Pair n) (Slow.Pair n) ℂ) +
    (1 : Matrix (Board I (n + 1)) (Board I (n + 1)) ℂ) ⊗ₖ Slow.coupled n

/-- Terms on the interior rungs and side chain. -/
def core : Matrix (Board I n × Slow.State n) (Board I n × Slow.State n) ℂ :=
  bulk I n ⊗ₖ (1 : Matrix (Slow.State n) (Slow.State n) ℂ) +
    (1 : Matrix (Board I n) (Board I n) ℂ) ⊗ₖ Slow.H n

/-- The sum of the terms contained in the region, with identity on the cut ends. -/
def regional : Matrix (Inside I n) (Inside I n) ℂ :=
  core I n ⊗ₖ (1 : Matrix (I → Fin 3) (I → Fin 3) ℂ)

theorem core_pos : (core I n).PosSemidef :=
  ((bulk_pos _ _).kronecker PosSemidef.one).add
    (PosSemidef.one.kronecker (Slow.H_posSemidef _))

theorem regional_pos : (regional I n).PosSemidef :=
  (core_pos _ _).kronecker PosSemidef.one

theorem full_pos : (full I n).PosSemidef :=
  (((posSemidef_sum _ fun _ _ ↦ pinTerm_pos _).add (bulk_pos _ _)).kronecker
    PosSemidef.one).add (PosSemidef.one.kronecker
      (((Slow.H_posSemidef _).kronecker PosSemidef.one).add
        (posSemidef_sum _ fun _ _ ↦ Slow.field_pos _)))

/-- The full operator dominates the complement of the vacuum projection. -/
theorem penalty_le_full : siteBasisPenalty (vacuum I n) ≤ full I n := by
  refine (penalty_prod_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.le_iff]
    convert (Matrix.le_iff.mp (penalty_le_pinned I (n + 1))).kronecker
      (PosSemidef.one (n := Slow.Pair n)) using 1
    ext x y
    simp [sub_mul]
  · rw [Matrix.le_iff]
    convert (PosSemidef.one (n := Board I (n + 1))).kronecker
      (Matrix.le_iff.mp (Slow.penalty_le_coupled n)) using 1
    ext x y
    simp [mul_sub]

theorem full_mulVec_zero : full I n *ᵥ Pi.single (vacuum I n) 1 = 0 := by
  have ha := pinned_mulVec_zero I (n + 1)
  have hb := Slow.coupled_mulVec_zero n
  rw [mulVec_single_one] at ha hb ⊢
  funext x
  simp only [col_apply, full, Matrix.add_apply, kroneckerMap_apply, vacuum,
    show pinned I (n + 1) x.1 (fun _ ↦ hole) = 0 from congrFun ha x.1,
    show Slow.coupled n x.2 (Slow.empty n) = 0 from congrFun hb x.2, zero_mul, mul_zero,
    add_zero, Pi.zero_apply]

/-- The gap is uniform in both height and number of columns. -/
theorem full_gap : IsGapped (full I n) 0 1 ∧ groundSpace (full I n) 0 =
    Submodule.span ℂ {WithLp.toLp 2 (Pi.single (vacuum I n) (1 : ℂ))} :=
  gap_of_penalty_le _ (penalty_le_full I n) (full_mulVec_zero I n)

end BellColumns
