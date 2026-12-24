/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Set.Lattice.Bounded
public import TNLean.PEPS.AreaLaw.BirthRegions.RepairStages.RepairBirthRank
public import TNLean.PEPS.AreaLaw.BirthRegions.FinalRegions.RepairTermination
public import TNLean.PEPS.AreaLaw.BirthRegions.BirthTemplates.BirthSeparationRepair

/-!
# Retained current regions after an empty repair generation

An empty mark family removes no points. Every retained current region therefore
stays unchanged at each later generation under the canonical old-identifier
inclusions, since every later mark would have an ancestor in the empty family.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
Section 11, replacement instructions, lines 398–409, termination, lines
538–541, and current regions, lines 558–561. Source revision:
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- An empty mark family has empty removal union.
Source: area-law Section 11, `geometry:trim-radius`, lines 393–399,
and `geometry:repair-induction`, lines 538–541. -/
theorem repairRemovalSet_eq_empty {K : Type*} [IsEmpty K]
    (v : K → ℝ × ℝ) (S : K → ℝ) : repairRemovalSet v S = ∅ := by
  exact Set.iUnion_of_empty _

variable (o : ℝ × ℝ) (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ)
  (C k₀ : ℕ) (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (Sstar : ℝ)

local notation "𝔇" => repairStage o Λ A C k₀ hC h₀ Sstar

/-- After the mark family has become empty, an old current region is retained
unchanged at the next generation under the canonical inclusion.
Source: area-law Section 11, lines 398–409, 538–541 and 558–561. -/
theorem repairStage_current_oldInclusion_one_of_isEmpty (j : ℕ)
    [IsEmpty (𝔇 j).markIndex] (i : (𝔇 j).regionIndex) :
    (𝔇 (j + 1)).current
      (repairStageOldInclusion o Λ A C k₀ hC h₀ Sstar j 1 i) =
        (𝔇 j).current i := by
  change (𝔇 j).current i \ repairRemovalSet (𝔇 j).location (𝔇 j).scale =
    (𝔇 j).current i
  simp only [repairRemovalSet_eq_empty, Set.sdiff_empty]

/-- After an empty mark generation, every retained current region is unchanged at all
later generations under the canonical inclusions. Source: area-law Section 11,
replacement instructions, lines 398–409; termination, lines 538–541; and current
regions, lines 558–561, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem repairStage_current_oldInclusion_of_isEmpty (j n : ℕ)
    [IsEmpty (𝔇 j).markIndex] (i : (𝔇 j).regionIndex) :
    (𝔇 (j + n)).current
      (repairStageOldInclusion o Λ A C k₀ hC h₀ Sstar j n i) =
        (𝔇 j).current i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : IsEmpty (𝔇 (j + n)).markIndex :=
      isEmpty_repairStage_markIndex_add o Λ A C k₀ hC h₀ Sstar j n inferInstance
    exact (repairStage_current_oldInclusion_one_of_isEmpty o Λ A C k₀ hC h₀ Sstar
      (j + n) (repairStageOldInclusion o Λ A C k₀ hC h₀ Sstar j n i)).trans ih

/-- The retention map in the final-region intersection is the canonical
inclusion of old identifiers.
Source: area-law Section 11, lines 398–409 and 558–561. -/
theorem repairRegionLift_eq_oldInclusion (j n : ℕ) (i : (𝔇 j).regionIndex) :
    repairRegionLift o Λ A C k₀ hC h₀ Sstar j n i =
      repairStageOldInclusion o Λ A C k₀ hC h₀ Sstar j n i := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Sum.inl ih

/-- At a generation with no remaining repair marks, every final region equals
its current region. Source: area-law Section 11, lines 398–409, 558–561 and 584–591. -/
theorem repairFinalRegion_eq_current_of_isEmpty (j : ℕ)
    [IsEmpty (𝔇 j).markIndex] (i : (𝔇 j).regionIndex) :
    repairFinalRegion o Λ A C k₀ hC h₀ Sstar j i = (𝔇 j).current i := by
  simp only [repairFinalRegion, repairRegionLift_eq_oldInclusion,
    repairStage_current_oldInclusion_of_isEmpty, Set.iInter_const]

end TNLean.PEPS.AreaLaw.Geometry

end
