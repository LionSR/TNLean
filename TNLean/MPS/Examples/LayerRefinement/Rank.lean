/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Criterion
public import TNLean.MPS.Examples.LayerRefinement.ProbeBasis
public import TNLean.MPS.FundamentalTheorem.Refinement.GridLengths
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Exact ranks of all roots of the reflection and shift stacks

The four rays on each layer force a product grid. Its rank law fixes
the Choi rank of every root and of every intermediate power.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
* Bhat, Hillier, Mallick, Kumar, *Roots of completely positive maps*, arXiv:1812.08123,
  Definition 3.1 and Problem 3.11.
-/

@[expose] public section

open Matrix Finset Channel

namespace MPSTensor.ReflectionShift

open LayerCut

variable {ι : Type*} [Fintype ι] {t : ι → ℝ} {p : ℕ}

local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat

/-- The stack has minimal Kraus cardinality \(2^k\). -/
theorem choiRank_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    choiRank (Kraus.mapLM (stack t)) = 2 ^ Fintype.card ι := by
  classical
  exact (hasProductGrid_stack ht).choiRank

/-- Distinct physical configurations give linearly independent operators. -/
theorem linearIndependent_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    LinearIndependent ℂ (stack t) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← choiRank_mapLM_eq_finrank_span,
    choiRank_stack ht, Fintype.card_fin]

/-- Every completely positive root, including one with arbitrary couplings between
layers, has exactly the minimum rank allowed by submultiplicativity. -/
theorem choiRank_root (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {F : End} (hF : IsCPMap F) (hpow : F ^ p = Kraus.mapLM (stack t)) :
    choiRank F = 2 ^ (Fintype.card ι / p) := by
  classical
  have h : HasProductGrid ι (F ^ p) := hpow.symm ▸ hasProductGrid_stack ht
  exact (h.root_rank hp hF).2

/-- The first \(p\) iterates grow at the maximal rate, with no linear
dependencies among products of a minimal Kraus family. -/
theorem choiRank_root_pow (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {F : End} (hF : IsCPMap F) (hpow : F ^ p = Kraus.mapLM (stack t))
    {n : ℕ} (hn : n ≤ p) :
    choiRank (F ^ n) = 2 ^ (Fintype.card ι / p * n) := by
  classical
  have h : HasProductGrid ι (F ^ p) := hpow.symm ▸ hasProductGrid_stack ht
  rw [h.choiRank_pow_initial hF hn, choiRank_root ht hp hF hpow, pow_mul]

/-- On a nonempty stack no earlier iterate of any completely positive root
can be the target. -/
theorem root_proper [Nonempty ι] (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {F : End} (hF : IsCPMap F) (hpow : F ^ p = Kraus.mapLM (stack t))
    {n : ℕ} (hn : n < p) : F ^ n ≠ Kraus.mapLM (stack t) := by
  classical
  rw [← hpow]
  have h : HasProductGrid ι (F ^ p) := hpow.symm ▸ hasProductGrid_stack ht
  exact h.root_proper hF hn

/-- Proper discrete roots in the sense of Bhat et al., Definition 3.1,
arXiv:1812.08123. This answers their Problem 3.11 for the nonempty stacks. -/
theorem proper_root_iff [Nonempty ι] (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 1 < p) :
    (∃ F : End, IsCPMap F ∧ F 1 = 1 ∧ F ^ p = Kraus.mapLM (stack t) ∧
      ∀ n < p, F ^ n ≠ Kraus.mapLM (stack t)) ↔
      ∀ u, p ∣ Nat.card {i // t i = u} := by
  have hp₀ := Nat.zero_lt_of_lt hp
  refine ⟨fun ⟨_, hF, _, hpow, _⟩ ↦
    dvd_multiplicity_of_positive_root ht hp₀ hF.isPositiveMap hpow, fun h ↦ ?_⟩
  obtain ⟨F, hF, he⟩ := (isPDivisibleChannel_iff ht hp₀).mpr h
  exact ⟨F, hF.cp, positive_root_unital ht hp₀ hF.pos he.symm, he.symm,
    fun _ hn ↦ root_proper ht hF.cp he.symm hn⟩

end MPSTensor.ReflectionShift
