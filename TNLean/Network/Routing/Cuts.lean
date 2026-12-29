/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Partitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Where to place a tensor of coefficients

Edge capacities and the sizes of index strings are nonnegative integers,
in bits. The two endpoints of an edge may agree, and parallel edges are
allowed. A choice of the source must satisfy the inequalities at *all*
cuts. The alternative in `exists_source_iff` only requires testing one
part at a time in each partition.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing

/-- Edges have a reference orientation and an undirected integer capacity. -/
structure Graph (V E : Type*) where
  left : E → V
  right : E → V
  width : E → ℕ

namespace Graph

variable {V E : Type*} [DecidableEq V] (G : Graph V E)

/-- Capacity contributed by one edge to a cut. -/
def crossing (S : Finset V) (e : E) : ℕ :=
  if G.left e ∈ S then
    if G.right e ∈ S then 0 else G.width e
  else if G.right e ∈ S then G.width e else 0

variable [Fintype E]

/-- Number of bits that can be transferred across this cut. -/
def cut (S : Finset V) : ℕ := ∑ e, G.crossing S e

theorem cut_compl [Fintype V] (S : Finset V) : G.cut Sᶜ = G.cut S := by
  apply sum_congr rfl
  intro e _
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;>
    simp [crossing, hl, hr]

/-- The boundary cost is posimodular. -/
theorem cut_sdiff (A B : Finset V) :
    G.cut (A \ B) + G.cut (B \ A) ≤ G.cut A + G.cut B := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hl : G.left e ∈ A <;> by_cases hr : G.right e ∈ A <;>
    by_cases hL : G.left e ∈ B <;> by_cases hR : G.right e ∈ B <;>
    simp [crossing, hl, hr, hL, hR]

/-- At every set away from the source there is enough capacity
to receive the prescribed indices. -/
def Admissible (a : V → ℕ) (z : V) : Prop :=
  ∀ S : Finset V, z ∉ S → ∑ i ∈ S, a i ≤ G.cut S

variable [Fintype V] (a : V → ℕ)

/-- Every way of contracting the network in parts leaves some part whose
own indices together with the cut can contain all the indices. -/
def PassesPartitions : Prop :=
  ∀ P : Finpartition (univ : Finset V), ∃ A ∈ P.parts, ∑ i ∈ Aᶜ, a i ≤ G.cut A

/-- The obstructions at all possible sources can be made disjoint.
The result holds also for disconnected networks. -/
theorem exists_source_iff : (∃ z, G.Admissible a z) ↔ G.PassesPartitions a := by
  constructor
  · rintro ⟨z, hz⟩ P
    obtain ⟨A, ha, hv⟩ := P.exists_mem (mem_univ z)
    refine ⟨A, ha, ?_⟩
    rw [← cut_compl]
    exact hz Aᶜ (by simpa)
  · intro hp
    by_contra hn
    let bad := fun A : Finset V ↦ G.cut A < ∑ i ∈ Aᶜ, a i
    have hc (z : V) : ∃ A, z ∈ A ∧ bad A := by
      have hh : ¬ G.Admissible a z := fun h ↦ hn ⟨z, h⟩
      unfold Admissible at hh
      push Not at hh
      obtain ⟨S, hS, hlt⟩ := hh
      exact ⟨Sᶜ, mem_compl.mpr hS, by simpa [bad, cut_compl]⟩
    have hd (A B : Finset V) (ha : bad A) (hb : bad B) :
        bad (A \ B) ∨ bad (B \ A) := by
      have hsum (S T : Finset V) :
          ∑ i ∈ Sᶜ, a i ≤ ∑ i ∈ (S \ T)ᶜ, a i :=
        sum_le_sum_of_subset_of_nonneg (compl_le_compl (show S \ T ⊆ S from sdiff_subset))
          (fun _ _ _ ↦ Nat.zero_le _)
      have := G.cut_sdiff A B
      have h₁ := hsum A B
      have h₂ := hsum B A
      unfold bad at *
      omega
    obtain ⟨P, hb⟩ := exists_partition_of_cover bad hd hc
    obtain ⟨A, hA, hu⟩ := hp P
    exact (not_lt.mpr hu) (hb A hA)

end Graph
end TNLean.Network.Routing
