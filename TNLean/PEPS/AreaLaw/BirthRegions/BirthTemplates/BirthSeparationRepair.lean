/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairInduction
public import TNLean.PEPS.AreaLaw.BirthRegions.BirthTemplates.BirthSeparationReplacement
import TNLean.PEPS.AreaLaw.BirthRegions.BirthTemplates.BirthSeparationStar

/-!
# Birth separation of the actual replacements

Every identifier of a repair stage is retained at all later stages, and its
*final actual region* is the intersection of its current regions over all
later stages. Each replacement born at a parent mark of scale `S` is compared
with every other identifier of the same stage with the same label, that is,
with every older identifier and every peer replacement. Its closed birth has
distance at least `c₁ d(S)^ρ₀` from the final actual region of each, with one
constant `c₁ > 0` chosen before the repair data.

The proof reads the two properties required by the local separation theorem
from the actual stages:

* near the parent mark, an older region lies in the isolated star of that
  mark, so after the removal of the parent square it lies in the exterior
  trapezoids of the wedges assigned to it; a peer at the same parent lies in
  its own birth; a peer at another parent is far away;
* the next generation removes the squares about the nine marks of the parent
  square from every region, including terminal squares.

The isolated stars and the separation of distinct marks come from the uniform
repair induction (`geometry:repair-induction`).

The theorems here treat the births of replacements only; they are a step of
`geometry:birth-separation`, not the full statement. The births of initial belt
tiles are treated in `TNLean.PEPS.AreaLaw.BirthRegions.BirthTemplates.BirthSeparationInitial`, and
`birthSeparated_of_le` there combines both into `geometry:birth-separation`
(`docs/paper-gaps/arealaw2d_birth_separation_scope.tex`, resolved).

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `geometry:birth-separation`, lines 573–659;
`geometry:repair-induction`, lines 471–485; and open actual regions and closed
births, lines 558–561.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

section Stages

variable (o : ℝ × ℝ) (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ) (C k₀ : ℕ)
  (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (Sstar : ℝ)

local notation "𝔇" => repairStage o Λ A C k₀ hC h₀ Sstar

/-- An identifier of generation `j` retained at generation `j + n`.
Source: area-law Section 11, lines 398–407. -/
def repairRegionLift (j : ℕ) : (n : ℕ) → (𝔇 j).regionIndex → (𝔇 (j + n)).regionIndex
  | 0 => id
  | n + 1 => fun x ↦ (Sum.inl (repairRegionLift j n x) :
      RepairRegionIndex (j + n) (𝔇 (j + n)).scale Sstar (𝔇 (j + n)).color
        (letI : Nonempty (𝔇 (j + n)).regionIndex := ⟨(𝔇 (j + n)).dummy⟩
         repairCurrentAssignments (𝔇 (j + n)).current (𝔇 (j + n)).location
          (𝔇 (j + n)).scale))

/-- The final actual region of an identifier of generation `j`: the
intersection of its current regions at all later generations.
Source: area-law Section 11, lines 558–561 and 584–591. -/
def repairFinalRegion (j : ℕ) (x : (𝔇 j).regionIndex) : Set (ℝ × ℝ) :=
  ⋂ n, (𝔇 (j + n)).current (repairRegionLift o Λ A C k₀ hC h₀ Sstar j n x)

/-- The working-wedge assignment of generation `j`, read from its current
regions at each mark.
Source: area-law Section 11, lines 404–407 and 486–494. -/
def repairStageAssignment (j : ℕ) : (𝔇 j).markIndex → RepairFanSlot → (𝔇 j).regionIndex :=
  letI : Nonempty (𝔇 j).regionIndex := ⟨(𝔇 j).dummy⟩
  repairCurrentAssignments (𝔇 j).current (𝔇 j).location (𝔇 j).scale

/-- The final actual region lies in the current region.
Source: area-law Section 11, lines 558–561. -/
theorem repairFinalRegion_subset_current (j : ℕ) (x : (𝔇 j).regionIndex) :
    repairFinalRegion o Λ A C k₀ hC h₀ Sstar j x ⊆ (𝔇 j).current x :=
  Set.iInter_subset _ 0

/-- The final actual region avoids every removal square of its own generation.
Source: area-law Section 11, lines 398–399 and 653–657. -/
theorem repairFinalRegion_subset_remnant (j : ℕ) (x : (𝔇 j).regionIndex) :
    repairFinalRegion o Λ A C k₀ hC h₀ Sstar j x ⊆
      (𝔇 j).current x \ repairRemovalSet (𝔇 j).location (𝔇 j).scale :=
  Set.iInter_subset _ 1

/-- **Birth separation of replacements** with constant `c₁`: every replacement
born at a parent mark of scale `S` has closed birth at distance at least
`c₁ d(S)^ρ₀` from the final actual region of every other identifier of its
generation with the same label, that is, of every older identifier and every
peer replacement.
Source: area-law Section 11, `geometry:birth-separation`, lines 573–582. -/
def IsRepairBirthSeparated (c₁ : ℝ) : Prop :=
  ∀ j (x y : (𝔇 (j + 1)).regionIndex) (m : (𝔇 j).markIndex),
    repairRegionParent o Λ A C k₀ hC h₀ Sstar j x = some m → y ≠ x →
    (𝔇 (j + 1)).color y = (𝔇 (j + 1)).color x →
    ∀ z ∈ (𝔇 (j + 1)).birth x, ∀ w ∈ repairFinalRegion o Λ A C k₀ hC h₀ Sstar (j + 1) y,
      c₁ * repairHalfSide ((𝔇 j).scale m) ^ (Exponents.rho : ℝ) ≤ dist z w

end Stages

section Core

variable (o : ℝ × ℝ) (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ) (C k₀ : ℕ)
  (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) {Sstar : ℝ}

local notation "𝔇" => repairStage o Λ A C k₀ hC h₀ Sstar
local notation "σ𝔇" => repairStageAssignment o Λ A C k₀ hC h₀ Sstar

/-- **Birth separation of the actual replacements.** For every stopping scale
`S_* ≥ repairMarginThreshold (1/128)` and every lower layer index
`k₀ ≥ fineScaleIndexThreshold S_*`, every replacement born at a parent of scale
`S` is separated from the final actual regions of the older and peer identifiers
of its label by `birthSeparationConstant · d(S)^ρ₀`, with
`birthSeparationConstant = 1/28`.
Source: area-law Section 11, `geometry:birth-separation`, lines 573–659, with
`geometry:repair-induction`, lines 471–485, and the margins of
`geometry:trim-margins`, lines 380–394. -/
theorem isRepairBirthSeparated_of_le (hS : repairMarginThreshold (1 / 128) ≤ Sstar)
    (hK : fineScaleIndexThreshold Sstar ≤ k₀) :
    IsRepairBirthSeparated o Λ A C k₀ hC h₀ Sstar birthSeparationConstant := by
  have hM := repairMetricHypotheses_of_le (a₀ := 1 / 128) (by norm_num) (by norm_num) hS
    o Λ A C k₀ hC h₀ hK
  have hI := isUniformRepairInduction_of_le hS o Λ A C k₀ hC h₀ hK
  have hS1 : 1 ≤ Sstar := (one_le_repairMarginThreshold _).trans hS
  intro j x y m hxm hyx hcol z hz w hw
  have hstars := hI.hasIsolatedStars j
  -- The replacement `x` is a fresh identifier born at `m`.
  rcases x with i | ⟨⟨n, hn⟩, ⟨⟨P, hP⟩, Cx⟩⟩
  · cases hxm
  obtain rfl : P = m := Option.some_injective _ hxm
  have hu1 : 1 ≤ repairHalfSide ((𝔇 j).scale P) := hS1.trans hP
  have hu0 : 0 < repairHalfSide ((𝔇 j).scale P) := by linarith
  have hSP := hM.le_scale j P
  have hmarg := hM.margin _ hSP
  have hz' : z ∈ (fun z ↦ (𝔇 j).location P + repairHalfSide ((𝔇 j).scale P) • z) ''
      repairNormRunRegion (𝔇 j).color (σ𝔇 j P) Cx := hz
  -- The removal squares of the nine following marks.
  have htrim : ∀ w ∈ repairFinalRegion o Λ A C k₀ hC h₀ Sstar (j + 1) y,
      ∀ p : Fin 3 × Fin 3, w ∉ repairSquare ((𝔇 j).location P +
        repairHalfSide ((𝔇 j).scale P) • repairChildOffset p)
        (repairHalfSide ((𝔇 j).scale P)) := by
    intro w hw p hwp
    have hrem := repairFinalRegion_subset_remnant o Λ A C k₀ hC h₀ Sstar (j + 1) y hw
    exact hrem.2 (Set.mem_iUnion.mpr ⟨(⟨j + 1, rfl⟩, (⟨P, hP⟩, p)), hwp⟩)
  rw [dist_eq_norm]
  refine repairBirth_separation (𝔇 j).color (σ𝔇 j P) Cx ((𝔇 j).location P) hu1
    (repairFinalRegion o Λ A C k₀ hC h₀ Sstar (j + 1) y) (fun w hw hnear ↦ ?_) htrim z hz' w hw
  have hcur := repairFinalRegion_subset_current o Λ A C k₀ hC h₀ Sstar (j + 1) y hw
  rcases y with i | ⟨⟨n', hn'⟩, ⟨⟨P', hP'⟩, C'⟩⟩
  · -- An older identifier: the isolated star of the parent mark.
    have hwi : w ∈ (𝔇 j).current i \ repairRemovalSet (𝔇 j).location (𝔇 j).scale := hcur
    have hout : repairHalfSide ((𝔇 j).scale P) < ‖w - (𝔇 j).location P‖ := by
      by_contra hle
      push Not at hle
      exact hwi.2 (Set.mem_iUnion.mpr ⟨P, by
        rw [repairSquare, Metric.mem_closedBall, dist_eq_norm]; exact hle⟩)
    have h6 : 6 * repairHalfSide ((𝔇 j).scale P) ≤ 1 / 128 * (𝔇 j).scale P := by linarith
    let : Nonempty (𝔇 j).regionIndex := ⟨(𝔇 j).dummy⟩
    obtain ⟨t, ht, htrap⟩ := (hstars.2 P).exists_mem_repairExteriorTrapezoid hu0 h6
      hwi.1 hnear hout
    refine Or.inl (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨?_, htrap⟩⟩)
    have hcol' : (𝔇 j).color i = repairReplacementColor (𝔇 j).color (σ𝔇 j P) Cx := hcol
    have hσt : σ𝔇 j P t = i := ht
    simp only [repairExteriorColor, hσt, hcol', repairReplacementColor]
    generalize repairFanRunExteriorColor (𝔇 j).color (σ𝔇 j P) Cx = a
    fin_cases a <;> decide
  · by_cases hPP : P' = P
    · subst hPP
      -- A peer replacement at the same parent.
      have hC' : C' ≠ Cx := by
        rintro rfl
        apply hyx
        subst hn hn'
        rfl
      have hwb : w ∈ (fun z ↦ (𝔇 j).location P' + repairHalfSide ((𝔇 j).scale P') • z) ''
          repairNormRunRegion (𝔇 j).color (σ𝔇 j P') C' := interior_subset hcur
      obtain ⟨x', hx', rfl⟩ := hwb
      have hval : (repairHalfSide ((𝔇 j).scale P'))⁻¹ •
          ((𝔇 j).location P' + repairHalfSide ((𝔇 j).scale P') • x' - (𝔇 j).location P') =
            x' := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
      rw [hval]
      refine Or.inr (Set.mem_iUnion.mpr ⟨C', Set.mem_iUnion.mpr ⟨⟨hC', ?_⟩, hx'⟩⟩)
      have hcol' : repairReplacementColor (𝔇 j).color (σ𝔇 j P') C' =
          repairReplacementColor (𝔇 j).color (σ𝔇 j P') Cx := hcol
      simp only [repairReplacementColor] at hcol'
      generalize repairFanRunExteriorColor (𝔇 j).color (σ𝔇 j P') C' = a at hcol' ⊢
      generalize repairFanRunExteriorColor (𝔇 j).color (σ𝔇 j P') Cx = b at hcol' ⊢
      revert hcol'
      fin_cases a <;> fin_cases b <;> decide
    · -- A peer replacement at another parent is far from the parent mark.
      exfalso
      have hbirth := repairStage_birth_subset_repairSquare o Λ A C k₀ hC h₀ Sstar j
        (Sum.inr ⟨⟨n', hn'⟩, ⟨⟨P', hP'⟩, C'⟩⟩) P' rfl
      have hwb : w ∈ repairSquare ((𝔇 j).location P') ((𝔇 j).scale P') :=
        hbirth (interior_subset hcur)
      rw [repairSquare, Metric.mem_closedBall, dist_eq_norm] at hwb
      have hd := hstars.1 P P' (Ne.symm hPP)
      have hmarg' := hM.margin _ (hM.le_scale j P')
      have hSP' := hM.le_scale j P'
      rw [dist_eq_norm] at hd
      have htri : ‖(𝔇 j).location P - (𝔇 j).location P'‖ ≤
          ‖w - (𝔇 j).location P‖ + ‖w - (𝔇 j).location P'‖ := by
        calc ‖(𝔇 j).location P - (𝔇 j).location P'‖ =
              ‖(w - (𝔇 j).location P') - (w - (𝔇 j).location P)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have hmax1 := le_max_left ((𝔇 j).scale P) ((𝔇 j).scale P')
      have hmax2 := le_max_right ((𝔇 j).scale P) ((𝔇 j).scale P')
      linarith

end Core

end TNLean.PEPS.AreaLaw.Geometry
