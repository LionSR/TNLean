/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
public import TNLean.MPS.CanonicalForm.Periodic.Blocking.StepOrbitSectors
public import QICLean.Kraus.IrreducibleAction
public import QICLean.Kraus.Transfer

/-!
# Irreducibility of a tensor from an irreducible block

Every subspace invariant under the one-site matrices is invariant under
their products. Consequently, irreducibility of any blocked tensor implies
irreducibility of the original tensor. This is the elementary reduction
needed when selecting a root in the converse of arXiv:1708.00029,
Theorem 4.1; it does not select such a root.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

private theorem invariant_evalWord {d D : ℕ}
    (A : MPSTensor d D) (W : Submodule ℂ (Fin D → ℂ))
    (hW : Matrix.IsInvariantSubmodule A W) (w : List (Fin d))
    (v : Fin D → ℂ) (hv : v ∈ W) :
    (Kraus.evalWord A w).mulVec v ∈ W := by
  induction w with
  | nil => simpa [Kraus.evalWord] using hv
  | cons i w ih =>
      rw [Kraus.evalWord_cons, ← Matrix.mulVec_mulVec]
      exact hW i _ ih

/-- If a blocked tensor is irreducible, then the original tensor is
irreducible. No positivity assumption on the block length is required.
Source context: arXiv:1708.00029, Theorem 4.1, converse. -/
theorem isIrreducibleFamily_of_block {d D : ℕ}
    (A : MPSTensor d D) (p : ℕ)
    (hBlock : Kraus.IsIrreducibleFamily (Kraus.block A p)) :
    Kraus.IsIrreducibleFamily A := by
  apply Kraus.isIrreducibleFamily_of_isIrreducibleAction A
  intro W hW
  apply (Kraus.isIrreducibleAction_of_isIrreducibleFamily
    (Kraus.block A p) hBlock) W
  intro i v hv
  exact invariant_evalWord A W hW (List.ofFn i) v hv

/-- If an irreducible target transfer map equals the transfer map of a
blocked root, then the root tensor is irreducible. Source context:
arXiv:1708.00029, Theorem 4.1, converse. -/
theorem isIrreducibleFamily_of_transferMap_eq_block
    {d e D : ℕ} (B : MPSTensor d D) (A : MPSTensor e D) (p : ℕ)
    (hB : Kraus.IsIrreducibleFamily B)
    (hEq : Kraus.mapLM B = Kraus.mapLM (Kraus.block A p)) :
    Kraus.IsIrreducibleFamily A := by
  apply isIrreducibleFamily_of_block A p
  apply Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM
    (Kraus.block A p)
  rw [← hEq]
  exact Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB

/-! ## Periods of roots with irreducible powers -/

/-- An irreducible blocked tensor has only one orbit of cyclic sectors.
Thus its original period is coprime to the blocking length.
Source: arXiv:1708.00029, Section 4.1, lines 765--806; used in the
root-selection problem of Theorem 4.1, lines 812--818. -/
theorem IsPeriodic.coprime_of_isIrreducibleFamily_block
    {d D m : ℕ} (A : MPSTensor d D) (hA : IsPeriodic m A)
    (p : ℕ) (hIrr : Kraus.IsIrreducibleFamily (Kraus.block A p)) :
    Nat.Coprime m p := by
  classical
  have : NeZero m := ⟨hA.period_pos.ne'⟩
  obtain ⟨P, hproj, hsum, hne, hshift⟩ := exists_paper_cyclic_projectors_of_isPeriodic A hA
  let Q := stepOrbitProjection P p
  have hQproj (j : Fin (m.gcd p)) : IsOrthogonalProjection (Q j) :=
    stepOrbitProjection_isOrthogonalProjection P hproj hsum p j
  have hQone (j : Fin (m.gcd p)) : Q j = 1 := by
    by_contra hj
    apply hIrr
    refine ⟨Q j, hQproj j, stepOrbitProjection_ne_zero P hproj hsum hne p j, hj, ?_⟩
    intro i
    rw [Matrix.mul_assoc, ← stepOrbitProjection_mul_block P A hshift p j i,
      ← Matrix.mul_assoc, sub_mul, Matrix.one_mul, (hQproj j).2, sub_self, Matrix.zero_mul]
  have hsub : Subsingleton (Fin (m.gcd p)) := by
    constructor
    intro j k
    by_contra hjk
    have h := stepOrbitProjection_mul_eq_zero P hproj hsum p hjk
    change Q j * Q k = 0 at h
    rw [hQone j, hQone k, Matrix.one_mul] at h
    have : NeZero D := ⟨hA.bondDim_ne_zero⟩
    exact one_ne_zero h
  have hle : m.gcd p ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_one_iff.mpr hsub.allEq
  exact Nat.le_antisymm hle (Nat.gcd_pos_of_pos_left p hA.period_pos)

end MPSTensor
