/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.ThreeEvolutions
public import QICLean.ManyBody.Dynamics.RelativePropagation

/-!
# Geometric strips and positive energy layers

The first family covers all centers except a specified set of terms
near the cuts. The second covers every term wholly inside a collar
around those omitted terms. Positivity lets us do this once and use
the same two layers for every partial Hamiltonian.
-/

@[expose] public section

open ManyBody Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ι → Finset V} {Φ : Interaction X S} {g : SimpleGraph V} {a d : ℕ}
    {L K : List (Finset ι)} {u v : EuclideanSpace ℂ (Config X)}
    {r : ℕ} {s : ℝ≥0} {δ T : ℝ}

/-- Disjointness of the actual supports, including the interaction radius. -/
def Separated (S : ι → Finset V) (L : List (Finset ι)) : Prop :=
  L.Pairwise fun I J ↦ ∀ i ∈ I, ∀ j ∈ J, Disjoint (S i) (S j)

/-- The two strip families and the region used in the relative evolution. -/
structure StripCover (g : SimpleGraph V) (S : ι → Finset V) (a d : ℕ) where
  centers : List (Finset ι)
  endpoints : List (Finset ι)
  omitted : Finset ι
  collar : Finset V
  separated₁ : Separated S centers
  separated₂ : Separated S endpoints
  first : ∀ j ∉ omitted, ∃ I ∈ centers, j ∈ I
  second : ∀ j, S j ⊆ collar → ∃ I ∈ endpoints, j ∈ I
  clearance : ∀ j ∈ omitted, ∀ x ∈ S j, ∀ z ∉ collar,
    (↑((d + 1) * a) : ℕ∞) < g.edist x z

/-- One partial Hamiltonian on each strip. -/
noncomputable def stripTerms (Φ : Interaction X S) (L : List (Finset ι)) :=
  L.map Φ.partialHamiltonian

omit [Fintype ι] [DecidableEq ι] in
theorem Separated.isLayer (h : Separated S L) (hΦ : ∀ i, 0 ≤ Φ.term i) :
    IsLayer (stripTerms Φ L) := by
  constructor
  · intro A ha
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp ha
    exact Finset.sum_nonneg fun i _ ↦ hΦ i
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ h
    intro I J hij
    exact Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun j hj ↦
        commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (Φ.mem j) (hij i hi j hj)

omit [Fintype ι] [DecidableEq ι] in
theorem partial_le_of_subset (hΦ : ∀ i, 0 ≤ Φ.term i) {I J : Finset ι} (h : I ⊆ J) :
    Φ.partialHamiltonian I ≤ Φ.partialHamiltonian J :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ hΦ i

omit [Fintype ι] [DecidableEq ι] in
theorem covered_energy (hΦ : ∀ i, 0 ≤ Φ.term i) {W : Finset ι}
    (h : ∀ i ∈ W, ∃ I ∈ L, i ∈ I) :
    Φ.partialHamiltonian W ≤ (stripTerms Φ L).sum := by
  classical
  induction L generalizing W with
  | nil =>
    have he : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
      obtain ⟨_, hh, _⟩ := h i hi
      exact List.not_mem_nil hh
    simp [he, stripTerms]
  | cons I L ih =>
    have hh : ∀ i ∈ W \ I, ∃ J ∈ L, i ∈ J := by
      intro i hi
      obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨J, hj, hij⟩ := h i hw
      rcases List.mem_cons.mp hj with rfl | hj
      · contradiction
      · exact ⟨J, hj, hij⟩
    have he : Φ.partialHamiltonian W =
        Φ.partialHamiltonian (W ∩ I) + Φ.partialHamiltonian (W \ I) :=
      (Finset.sum_inter_add_sum_sdiff W I Φ.term).symm
    rw [he, stripTerms, List.map_cons, List.sum_cons]
    exact add_le_add (partial_le_of_subset hΦ Finset.inter_subset_right) (ih hh)

omit [Fintype ι] [DecidableEq ι] in
theorem partial_nonneg (hΦ : ∀ i, 0 ≤ Φ.term i) (J : Finset ι) :
    0 ≤ Φ.partialHamiltonian J :=
  Finset.sum_nonneg fun i _ ↦ hΦ i

variable (c : StripCover g S a d)

/-- All terms entirely in the overlap strip. -/
def StripCover.inside (c : StripCover g S a d) : Finset ι :=
  Finset.univ.filter fun i ↦ S i ⊆ c.collar

omit [Fintype V] [DecidableEq ι] in
theorem StripCover.omitted_subset : c.omitted ⊆ c.inside := by
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro x hx
  by_contra hn
  simpa using c.clearance i hi x hx x hn

theorem StripCover.first_energy (hΦ : ∀ i, 0 ≤ Φ.term i) (W : Finset ι) :
    let Ψ := Φ.restrict (· ∈ W)
    Ψ.hamiltonian - Ψ.partialHamiltonian c.omitted ≤ (stripTerms Φ c.centers).sum := by
  intro Ψ
  have he : Ψ.hamiltonian - Ψ.partialHamiltonian c.omitted =
      Ψ.partialHamiltonian c.omittedᶜ := by
    apply sub_eq_of_eq_add
    exact (Finset.sum_compl_add_sum c.omitted Ψ.term).symm
  rw [he, LocalInteraction.partialHamiltonian_restrict]
  exact covered_energy hΦ fun i hi ↦ c.first i (Finset.mem_compl.mp (Finset.mem_filter.mp hi).1)

omit [DecidableEq ι] in
theorem StripCover.second_energy (hΦ : ∀ i, 0 ≤ Φ.term i) (p : ι → Prop) [DecidablePred p] :
    (Φ.restrict p).partialHamiltonian c.inside ≤ (stripTerms Φ c.endpoints).sum := by
  rw [LocalInteraction.partialHamiltonian_restrict]
  exact covered_energy hΦ fun i hi ↦
    c.second i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

end TNLean.PEPS.TorusCover
