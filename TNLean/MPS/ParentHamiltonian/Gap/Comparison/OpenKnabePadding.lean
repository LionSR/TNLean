/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

/-!
# Zero padding of open-chain interactions into a cyclic family

The local terms of an open \(N\)-site chain can be indexed by a cyclic group
\(\mathbb Z/P\mathbb Z\), with \(P\ge N\), by setting every term beyond
the last nonwrapping start equal to zero. Their sum remains the original open
Hamiltonian. The padded terms are symmetric projections and commute at every
oriented cyclic separation of at least the interaction range.

The local matrix is an arbitrary orthogonal projection on \(R\) consecutive
sites; the parent interaction of a tensor is one case. This construction
permits the cyclic finite-range Knabe inequality to be applied to open chains.
The resulting open-chain criterion is a consequence of the finite-range
coefficient derivation documented in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`; it is not the
nearest-neighbor periodic statement printed in Knabe (1988).
-/

@[expose] public section

open scoped BigOperators

namespace ManyBody.Interaction

variable {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}

/-- The Hamiltonian of the windows of the open chain that start at one position is the term of
that window, and vanishes when no window starts there. -/
theorem hamiltonian_restrict_chainTranslates_val_eq (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (N k : ℕ) :
    ((chainTranslates R N h).restrict fun i ↦ i.val = k).hamiltonian =
      if hk : k < N + 1 - R then (chainTranslates R N h).term ⟨k, hk⟩ else 0 := by
  rw [LocalInteraction.hamiltonian]
  split_ifs with hk
  · refine (Finset.sum_eq_single_of_mem _ (Finset.mem_univ ⟨k, hk⟩) fun i _ hi ↦ ?_).trans ?_
    · exact LocalInteraction.restrict_term_of_neg fun hv ↦ hi (Fin.ext hv)
    · exact LocalInteraction.restrict_term_of_pos rfl
  · exact Finset.sum_eq_zero fun i _ ↦
      LocalInteraction.restrict_term_of_neg fun hv ↦ hk (hv ▸ i.isLt)

/-- Every member of the zero-padded cyclic family of an open chain, the Hamiltonian of the
windows starting at one position, is an orthogonal projection, including the zero members. -/
theorem isStarProjection_hamiltonian_restrict_chainTranslates_val_eq
    {h : Matrix (Fin R → α) (Fin R → α) ℂ} (hh : IsStarProjection h) (N k : ℕ) :
    IsStarProjection ((chainTranslates R N h).restrict fun i ↦ i.val = k).hamiltonian := by
  rw [hamiltonian_restrict_chainTranslates_val_eq]
  split_ifs
  · exact isStarProjection_chainTranslates_term hh _
  · exact .zero _

/-- The members of the zero-padded cyclic family of an open chain commute at every oriented
cyclic separation between \(R\) and \(P-R\), as required by the cyclic Knabe inequality. -/
theorem commute_hamiltonian_restrict_chainTranslates_of_oriented_separation
    {N P e : ℕ} [NeZero P] (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hR : 0 < R) (heR : R ≤ e) (heP : e + R ≤ P) (s : ZMod P) :
    Commute ((chainTranslates R N h).restrict fun i ↦ i.val = s.val).hamiltonian
      ((chainTranslates R N h).restrict fun i ↦
        i.val = (s + (e : ZMod P)).val).hamiltonian := by
  have he : e < P := by omega
  have hval : (e : ZMod P).val = e := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt he]
  have hsep : s.val + R ≤ (s + (e : ZMod P)).val ∨
      (s + (e : ZMod P)).val + R ≤ s.val := by
    by_cases hwrap : s.val + e < P
    · left
      rw [ZMod.val_add, hval, Nat.mod_eq_of_lt hwrap]
      omega
    · right
      have hv := ZMod.val_add_val_of_le (a := s) (b := (e : ZMod P)) (by omega)
      rw [hval] at hv
      omega
  refine LocalInteraction.commute_hamiltonian_restrict _ _ fun i j hi hj ↦ ?_
  rcases hsep with hsep | hsep
  · exact commute_chainTranslates_term_of_add_le h (by omega)
  · exact (commute_chainTranslates_term_of_add_le h (by omega)).symm

/-- If the cyclic period is at least the physical volume, summing the zero-padded cyclic family
gives the open Hamiltonian. -/
theorem sum_hamiltonian_restrict_chainTranslates_val_eq
    {N P : ℕ} [NeZero P] (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 0 < R) (hNP : N ≤ P) :
    ∑ s : ZMod P, ((chainTranslates R N h).restrict fun i ↦ i.val = s.val).hamiltonian =
      (chainTranslates R N h).hamiltonian := by
  rw [LocalInteraction.sum_hamiltonian_restrict_eq_hamiltonian_restrict Finset.univ _
    (fun _ ↦ True) (fun i ↦ (i.val : ZMod P)) (fun _ _ ↦ Finset.mem_univ _) fun i n _ ↦ ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ LocalInteraction.restrict_term_of_pos trivial
  · have hi : i.val < P := by have := i.isLt; omega
    refine ⟨fun hv ↦ ⟨trivial, ?_⟩, fun hv ↦ ?_⟩
    · rw [hv, ZMod.natCast_zmod_val]
    · rw [hv.2, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

end ManyBody.Interaction
