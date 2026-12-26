/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability

/-!
# The joint success event of the canonical sampled tree

The canonical sampled operation is an operation with one independent coordinate per interval,
whose parent is the literal interleaved iteration. The event of viability at the root and at
every internal interval of its midpoint recursion is therefore Borel, and its failure is bounded
by the fixed-child failure of the parents. No condition is imposed on unrelated or overlapping
intervals. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817, and Figure
`fig:merge-prime`, lines 1668–1670.
-/

@[expose] public section

open ManyBody (interval)
open MeasureTheory
open scoped ENNReal

namespace TNLean.MPS.AreaLaw

variable {L q width : ℕ} (D s : ℕ) (hwidth : 1 ≤ width) (N : LongIntervalIndex L width → ℕ)
  (F : IntervalOperatorFamily L q width N) (xi : ℝ)
  (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (delta : ℝ)

/-- The canonical sampled parent of every long interval: the literal interleaved iteration of
its family. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1668–1670. -/
noncomputable abbrev canonicalIntervalSamplingParent : IntervalParent L q width
    (fun J ↦ Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q))) :=
  fun J W v ↦ canonicalSampledIntervalInterleavedTrim L q J.val.1 J.val.2 D s (F J) xi W v

/-- True viability at the specified root and its actual internal
intervals. The sampled spaces and target are the existing ones.
Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
def canonicalIntervalSamplingTreeGood (p r : ℕ) : Set (IntervalSamplingChoices L q) :=
  {U | intervalViability (fun _ _ ↦ G) delta p r
      (balancedIntervalSpace (canonicalIntervalSamplingOperation D s N F xi U) width hwidth p r) ∧
    ∀ J ∈ balancedIntervalMergeList width hwidth p r,
      intervalViability (fun _ _ ↦ G) delta J.1 J.2 (balancedIntervalSpace
        (canonicalIntervalSamplingOperation D s N F xi U) width hwidth J.1 J.2)}

/-- The actual joint event is Borel; no measurability premise is placed
on the desired success condition. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
theorem measurableSet_canonicalIntervalSamplingTreeGood
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    MeasurableSet (canonicalIntervalSamplingTreeGood D s hwidth N F xi G delta p r) :=
  measurableSet_isViable_independentIntervalTree_mergeList
    (canonicalIntervalSamplingParent D s N F xi)
    (fun J W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalInterleavedTrim
      D s (F J) xi W hW) hwidth (fun _ _ ↦ G) delta p r hpr hrL

/-- Fixed-child bounds for the literal canonical parents imply a joint failure bound for one actual
root hierarchy. Only nonnegative viability error and the fixed-child analytic estimates are
required; short leaves, listed Borel events and true coordinate sections are derived. Conditional
auxiliary to ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
theorem intervalSamplingMeasure_canonical_tree_joint_failure_le
    (hdelta : 0 ≤ delta) (beta : ℝ≥0∞) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (hfixed : ∀ J U, FixedChildFailureLE (canonicalIntervalSamplingParent D s N F xi) hwidth
      (fun J ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L J.1.val J.2.val → Fin q)))
      (intervalViability (fun _ _ ↦ G) delta) beta J U) :
    intervalSamplingMeasure L q
        (canonicalIntervalSamplingTreeGood D s hwidth N F xi G delta p r)ᶜ ≤
      ((r - p - 1 : ℕ) : ℝ≥0∞) * beta :=
  ALVV.pi_independentIntervalTree_joint_failure_le_of_targets _
    (fun J W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalInterleavedTrim
      D s (F J) xi W hW) hwidth _ (fun _ _ ↦ G) delta hdelta beta p r hpr hrL hfixed

end TNLean.MPS.AreaLaw
