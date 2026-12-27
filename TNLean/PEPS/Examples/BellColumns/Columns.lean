/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Hop
public import TNLean.PEPS.Examples.BellColumns.Score
public import TNLean.PEPS.Examples.BellColumns.Vacuum

/-!
# Columns of mobile singlets

Each rung is written in the basis of the local unitary `U`. The allowed
states are the hole and the two colours. Hopping terms exchange a colour
with a hole without changing the ordered word of colours. A pin at the
bottom of each column selects the all-hole configuration with gap one.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace BellColumns

/-- The first index specifies a column, the second a height. -/
abbrev Grid (I : Type) (n : ℕ) := I × Fin (n + 1)

/-- A configuration in the rung basis. -/
abbrev Board (I : Type) (n : ℕ) := Grid I n → Spin

variable {I : Type} {n : ℕ} [Fintype I] [DecidableEq I]

/-- Local penalty on the symmetric two-qutrit subspace. -/
def guardTerm (a : Grid I n) : Matrix (Board I n) (Board I n) ℂ :=
  diagonal fun x ↦ if allowed (x a) then 0 else 1

/-- Boundary pin of strength two on one rung. -/
def pinTerm (i : I) : Matrix (Board I n) (Board I n) ℂ :=
  diagonal fun x ↦ if x (i, 0) = hole then 0 else 2

/-- Oriented motion at one edge. -/
def link (i : I) (k : Fin n) : Matrix (Board I n) (Board I n) ℂ :=
  hop hole (i, k.castSucc) (i, k.succ)

variable (I n)

/-- The Hamiltonian with free ends. -/
def bulk : Matrix (Board I n) (Board I n) ℂ :=
  (∑ a, guardTerm a) + ∑ i, ∑ k : Fin n, link i k

/-- The Hamiltonian including the bottom pins. -/
def pinned : Matrix (Board I n) (Board I n) ℂ :=
  (∑ i, pinTerm i) + bulk I n

variable {I n}

omit [DecidableEq I] in
theorem guardTerm_pos (a : Grid I n) : (guardTerm a).PosSemidef := by
  unfold guardTerm
  apply posSemidef_diagonal_iff.mpr
  intro x
  split <;> simp

omit [DecidableEq I] in
theorem pinTerm_pos (i : I) : (pinTerm (n := n) i).PosSemidef := by
  unfold pinTerm
  apply posSemidef_diagonal_iff.mpr
  intro x
  split <;> norm_num

theorem bulk_pos (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    (bulk I n).PosSemidef :=
  (posSemidef_sum _ fun _ _ ↦ guardTerm_pos _).add
    (posSemidef_sum _ fun _ _ ↦ posSemidef_sum _ fun _ _ ↦ hop_posSemidef _ _ _)

/-- All fully coloured configurations and the all-hole state have zero
regional energy. This gives an exponentially large family of zero modes. -/
theorem bulk_mulVec_zero (x : Board I n) (hx : ∀ a, allowed (x a))
    (h : ∀ a b, x a = hole ↔ x b = hole) : bulk I n *ᵥ Pi.single x 1 = 0 := by
  rw [bulk, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine (congrArg₂ (· + ·) (sum_eq_zero fun a _ ↦ ?_) (sum_eq_zero fun i _ ↦ ?_)).trans
    (add_zero _)
  · simp [guardTerm, hx]
  · rw [Matrix.sum_mulVec]
    exact sum_eq_zero fun _ _ ↦ hop_mulVec_single_eq_zero _ _ _ _ (h _ _)

/-- The all-hole state also obeys all the pin equations. -/
theorem pinned_mulVec_zero (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    pinned I n *ᵥ Pi.single (fun _ ↦ hole) 1 = 0 := by
  rw [pinned, Matrix.add_mulVec, bulk_mulVec_zero _ (fun _ ↦ allowed_hole)
    (fun _ _ ↦ Iff.rfl), add_zero, Matrix.sum_mulVec]
  exact sum_eq_zero fun _ _ ↦ by simp [pinTerm]

private theorem score_le_link (i : I) :
    diagonal (fun x : Board I n ↦ (score (fun k ↦ x (i, k)) : ℂ)) ≤
      pinTerm i + ∑ k : Fin n, link i k := by
  let s (u v : Fin (n + 1)) := hopSource hole (i, u) (i, v)
  refine le_trans (b := pinTerm i +
    ∑ k : Fin n, (2 * s k.castSucc k.succ - s k.succ k.castSucc)) ?_
    (add_le_add_right (sum_le_sum fun k _ ↦ hopSource_le_hop _ _ _) _)
  apply le_of_eq
  ext x y
  simp only [s, two_mul, hopSource, pinTerm, Matrix.add_apply, Matrix.sum_apply,
    Matrix.sub_apply, diagonal_apply]
  by_cases h : x = y
  · subst y
    simp only [score, start, ite_true, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_sub, Complex.ofReal_ofNat, apply_ite Complex.ofReal,
      Complex.ofReal_zero, Complex.ofReal_one, two_mul]
  · simp [h]

/-- The pins and hopping terms alone dominate the complement of the
all-hole projection. No lower bound for the free-end gap enters. -/
theorem penalty_le_pinned (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    siteBasisPenalty (fun _ ↦ hole) ≤ pinned I n := by
  let d (x : Board I n) := ∑ i, score (fun k ↦ x (i, k))
  have hp (x : Board I n) (i : I) : 0 ≤ score (fun k ↦ x (i, k)) := score_nonneg _
  have hpen : siteBasisPenalty (fun _ ↦ hole) ≤ diagonal (fun x ↦ (d x : ℂ)) := by
    have hd (x : Board I n) : 0 ≤ d x := sum_nonneg fun i _ ↦ hp _ i
    refine penalty_le_diagonal _ _ (by exact_mod_cast hd (fun _ ↦ hole)) fun x hx ↦ ?_
    obtain ⟨⟨i, k⟩, h⟩ := Function.ne_iff.mp hx
    have hl : 1 ≤ d x := (one_le_score (fun k ↦ x (i, k)) k h).trans
      (single_le_sum (fun i _ ↦ hp x i) (mem_univ i))
    exact_mod_cast hl
  have hdiag : diagonal (fun x ↦ (d x : ℂ)) =
      ∑ i, diagonal (fun x : Board I n ↦ (score (fun k ↦ x (i, k)) : ℂ)) := by
    ext x y
    by_cases h : x = y <;> simp [h, d, Matrix.sum_apply]
  rw [hdiag] at hpen
  refine (hpen.trans (sum_le_sum fun i _ ↦ score_le_link i)).trans ?_
  rw [sum_add_distrib, pinned, bulk]
  exact add_le_add le_rfl (le_add_of_nonneg_left
    (posSemidef_sum _ fun _ _ ↦ guardTerm_pos _).nonneg)

end BellColumns
