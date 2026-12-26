/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.IsolatedStars
public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairInductionMetric
import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairStageStars
import TNLean.PEPS.AreaLaw.BirthRegions.Stars.InitialStars

/-!
# The uniform repair induction

The initial stage has isolated stars with constant `1/128`. Take the stopping
scale and the lower layer index so large that the scale margins and the initial
scale bound hold. One repair step turns isolated stars of one generation into
isolated stars of the next, with the same constant; the remaining assertions are
the metric invariants and the contact theorem for the actual repair stages.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, `geometry:initial-stars`, lines 332–349, and
`geometry:repair-induction`, lines 471–543.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Written from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

noncomputable section RepairInduction

namespace TNLean.PEPS.AreaLaw.Geometry

section Stages

variable (o : ℝ × ℝ) (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ) (C k₀ : ℕ)
  (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀) (Sstar : ℝ)

/-- The conclusion of the uniform repair induction for the actual repair stages
with stopping scale `S_*` and isolation constant `a₀`, the same at every
generation.
Source: area-law Section 11, `geometry:repair-induction`, lines 471–485. -/
structure IsUniformRepairInduction (a₀ : ℝ) : Prop where
  /-- Every generation has isolated stars, with the separation inequality.
  Source: area-law Section 11, lines 473–478. -/
  hasIsolatedStars : ∀ j, (repairStage o Λ A C k₀ hC h₀ Sstar j).HasIsolatedStars a₀
  /-- Every star avoids the closed terminal squares of earlier generations.
  Source: area-law Section 11, lines 474–476 and 526–536. -/
  disjoint_terminal : ∀ j p,
    Disjoint (Metric.closedBall ((repairStage o Λ A C k₀ hC h₀ Sstar j).location p)
      (a₀ * (repairStage o Λ A C k₀ hC h₀ Sstar j).scale p))
      (repairEarlierTerminalSquares o Λ A C k₀ hC h₀ Sstar j)
  /-- The simultaneous removal squares of one generation are disjoint.
  Source: area-law Section 11, line 478. -/
  disjoint_repairSquare : ∀ j p q, p ≠ q →
    Disjoint (repairSquare ((repairStage o Λ A C k₀ hC h₀ Sstar j).location p)
      ((repairStage o Λ A C k₀ hC h₀ Sstar j).scale p))
      (repairSquare ((repairStage o Λ A C k₀ hC h₀ Sstar j).location q)
      ((repairStage o Λ A C k₀ hC h₀ Sstar j).scale q))
  /-- A replacement meets a distinct identifier of the same label only at
  marks of the next generation. Since there are finitely many marks, every
  positive-length interface of a replacement with a distinct identifier joins
  opposite labels.
  Source: area-law Section 11, lines 479–482. -/
  contact_subset_marks : ∀ j x y m, x ≠ y →
    repairRegionParent o Λ A C k₀ hC h₀ Sstar j x = some m →
    (repairStage o Λ A C k₀ hC h₀ Sstar (j + 1)).color x =
      (repairStage o Λ A C k₀ hC h₀ Sstar (j + 1)).color y →
    closure ((repairStage o Λ A C k₀ hC h₀ Sstar (j + 1)).current x) ∩
      closure ((repairStage o Λ A C k₀ hC h₀ Sstar (j + 1)).current y) ⊆
      Set.range (repairStage o Λ A C k₀ hC h₀ Sstar (j + 1)).location
  /-- Every descendant mark of `(v, S)` lies within sup distance `2 d(S)` of `v`.
  Source: area-law Section 11, lines 482–484. -/
  dist_descendant_le : ∀ i n q,
    dist ((repairStage o Λ A C k₀ hC h₀ Sstar (i + n)).location q)
      ((repairStage o Λ A C k₀ hC h₀ Sstar i).location
        (repairMarkAncestor o Λ A C k₀ hC h₀ Sstar i n q)) ≤
      2 * repairHalfSide ((repairStage o Λ A C k₀ hC h₀ Sstar i).scale
        (repairMarkAncestor o Λ A C k₀ hC h₀ Sstar i n q))
  /-- Every descendant birth region of `(v, S)` lies within sup distance
  `2 d(S)` of `v`.
  Source: area-law Section 11, lines 482–484. -/
  birth_descendant_subset : ∀ i n x m,
    repairRegionParent o Λ A C k₀ hC h₀ Sstar (i + n) x = some m →
    (repairStage o Λ A C k₀ hC h₀ Sstar (i + n + 1)).birth x ⊆
      Metric.closedBall ((repairStage o Λ A C k₀ hC h₀ Sstar i).location
        (repairMarkAncestor o Λ A C k₀ hC h₀ Sstar i n m))
        (2 * repairHalfSide ((repairStage o Λ A C k₀ hC h₀ Sstar i).scale
          (repairMarkAncestor o Λ A C k₀ hC h₀ Sstar i n m)))
  /-- Each branch terminates after finitely many generations.
  Source: area-law Section 11, line 484. -/
  terminates : ∀ i p, ∃ n, ∀ q, repairMarkAncestor o Λ A C k₀ hC h₀ Sstar i n q ≠ p

end Stages

/-- **Uniform repair induction** (Lemma 11.4). With isolation constant `1/128`,
for every stopping scale `S_* ≥ repairMarginThreshold (1/128)`, every width and
every lower layer index `k₀ ≥ fineScaleIndexThreshold S_*`, the actual repair
stages have isolated stars with that constant at every generation, avoid earlier
terminal squares, have disjoint removal squares and same-label contacts only
at marks of the next generation, keep descendants within `2 d(S)`, and
terminate along every branch.
Source: area-law Section 11, `geometry:initial-stars`, lines 332–349, and
`geometry:repair-induction`, lines 471–543. -/
theorem isUniformRepairInduction_of_le {Sstar : ℝ}
    (hS : repairMarginThreshold (1 / 128) ≤ Sstar) (o : ℝ × ℝ) (Λ : Finset (ℤ × ℤ))
    (A : Finset ↥Λ) (C k₀ : ℕ) (hC : 2 ≤ C) (h₀ : 50000000 ≤ k₀)
    (hK : fineScaleIndexThreshold Sstar ≤ k₀) :
    IsUniformRepairInduction o Λ A C k₀ hC h₀ Sstar (1 / 128) := by
  have hM := repairMetricHypotheses_of_le (by norm_num) (by norm_num) hS o Λ A C k₀ hC h₀ hK
  have hstars : ∀ j (p : (repairStage o Λ A C k₀ hC h₀ Sstar j).markIndex),
      IsIsolatedStar (repairStage o Λ A C k₀ hC h₀ Sstar j).current
        (repairStage o Λ A C k₀ hC h₀ Sstar j).color
        ((repairStage o Λ A C k₀ hC h₀ Sstar j).location p)
        (1 / 128 * (repairStage o Λ A C k₀ hC h₀ Sstar j).scale p) := by
    intro j
    induction j with
    | zero => exact (initialRepairStage_hasIsolatedStars o Λ A C k₀ hC h₀).2
    | succ j ih => exact hM.isIsolatedStar_succ (by norm_num) j ih
  exact
    { hasIsolatedStars := fun j ↦ ⟨hM.separated j, hstars j⟩
      disjoint_terminal := hM.disjoint_earlierTerminalSquares
      disjoint_repairSquare := hM.disjoint_repairSquare
      contact_subset_marks := fun j x y m hxy hpar hcol ↦
        hM.contact_subset_marks j (hstars j) x y m hxy hpar hcol
      dist_descendant_le := hM.dist_descendant_le
      birth_descendant_subset := hM.birth_descendant_subset
      terminates := hM.terminates }

end TNLean.PEPS.AreaLaw.Geometry

end RepairInduction
