/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrim
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingChoices
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalSections
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The joint failure of the canonical merge tree with `k` rounds

ALVV, arXiv:1602.08828v2, Theorems `t:alg1` (lines 1777–1818) and `t:alg2` (lines 1869–1878),
samples afresh at every merge of the tree. This file runs the balanced tree whose long parents are
the canonical sampled parents with `k` rounds and one collective trim, with one independent
rank-independent Haar coordinate per interval.

The general node-indexed target engine measures each interval `[p, r)` against its own global
target `T p r` (as for the shrinking windows of the low-density tree in Theorem `t:alg2`), and the
single-target results for one global target `G` follow by specializing `T := fun _ _ ↦ G`. If every
parent of viable children of dimension at most `count` fails to be viable on a set of coordinates
of measure at most `β`, then the root and its internal nodes are all viable outside a measurable
set of measure at most `(L - 1) β`. Every node has dimension at most `count` for every coordinate.

**Source comparison (composition along the tree):** in the maintainer's reading of the arXiv v2
text, §6.2, the proof of Theorem 6.1 (`t:alg1`) obtains its overall success probability by this
union bound over the merges, from a per-merge failure probability at most `1/n²`. Here the
per-parent bound `β` is arbitrary. See `docs/paper-gaps/alvv16_approximation_parameters.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

@[expose] public section

open ManyBody (interval)

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- The balanced merge tree whose long parents are the canonical sampled parents with `power`
rounds and one collective trim, run on one independent coordinate per interval. Supporting
ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
noncomputable def canonicalWordTrimOperation {L q width : ℕ} (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (power s : ℕ) (xi : ℝ) (U : IntervalSamplingChoices L q) : IntervalMergeOperation L q :=
  independentIntervalOperation
    (Ω := fun J ↦ Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    (fun J W v ↦ canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi W v) U

/-- Viability of the root `[0, L)` and of all its internal intervals in the canonical tree, each
for its own target. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
def canonicalWordTrimTreeGoodOfTargets {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (power s : ℕ) (xi : ℝ) (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (delta : ℝ) : Set (IntervalSamplingChoices L q) :=
  {U | Submodule.IsViable delta
      (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L)
      ((T 0 L).map (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) ∧
    ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
      Submodule.IsViable delta
        (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U) width hwidth J.1 J.2)
        ((T J.1 J.2).map (Entropy.regionTensorCoordinates q
          (interval L J.1 J.2)).toLinearEquiv.toLinearMap)}

/-- Viability of the root `[0, L)` and of all its internal intervals in the canonical tree.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
def canonicalWordTrimTreeGood {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (power s : ℕ) (xi : ℝ) (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (delta : ℝ) :
    Set (IntervalSamplingChoices L q) :=
  canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi (fun _ _ ↦ G) delta

/-- Every node of the canonical tree has dimension at most `count`, for every coordinate, when
the leaves have dimension at most `count` and every family has at most `B` operators with
`B^k s ≤ count`. -/
theorem finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound
    {L q width B power s count : ℕ}
    (hwidth : 1 ≤ width) (hq : 1 ≤ q) (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ B) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : B ^ power * s ≤ count)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
      width hwidth p r) ≤ count := by
  refine balancedIntervalSpace_invariant (canonicalWordTrimOperation N F power s xi U) hwidth
    (fun p r S ↦ Module.finrank ℂ S ≤ count) ?_ ?_ p r hpr hrL
  · intro p r _ _ hshort
    exact (interval_top_dimension_and_rank_bounds (L := L) (xi := xi) hq hxi0 hxi1
      hleaf hshort).1
  · intro p j r hpj hjr hrL' hlong S1 S2 _ _
    change Module.finrank ℂ (independentIntervalOperation _ U p j r hpj hjr S1 S2) ≤ count
    unfold independentIntervalOperation
    rw [dite_eq_left hrL', dite_eq_left hlong]
    refine (finrank_canonicalSampledIntervalWordTrim_le _ power s xi _ _).trans
      (le_trans ?_ hcount)
    exact Nat.mul_le_mul_right s (Nat.pow_le_pow_left (hN _) power)

/-- Every node of the canonical tree has dimension at most `count`, for every coordinate, when
the leaves have dimension at most `count` and every family has at most `D²` operators with
`D^{2k} s ≤ count`. -/
theorem finrank_balancedIntervalSpace_canonicalWordTrimOperation_le {L q width D power s count : ℕ}
    (hwidth : 1 ≤ width) (hq : 1 ≤ q) (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ D ^ 2) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : D ^ (2 * power) * s ≤ count)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
      width hwidth p r) ≤ count :=
  finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound (B := D ^ 2)
    hwidth hq N F hN hxi0 hxi1 hleaf (by rwa [← pow_mul]) U p r hpr hrL

/-- The viability event of the canonical tree with one target per interval is Borel.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem measurableSet_canonicalWordTrimTreeGoodOfTargets {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (power s : ℕ) (xi : ℝ) (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (delta : ℝ) :
    MeasurableSet (canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi T delta) := by
  have hnode (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :=
    measurableSet_isViable_independentIntervalTree
      (Ω := fun J ↦ Matrix.rankUnitaryProduct
        (Fintype.card (interval L J.1.val J.2.val → Fin q)))
      (fun J W v ↦ canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi W v)
      (fun J W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalWordTrim
        (F J) power s xi W hW) hwidth (T p r) delta p r hpr hrL
  have hnodes (J : {J : ℕ × ℕ // J ∈ balancedIntervalMergeList width hwidth 0 L}) :=
    let ⟨_, h12, h2L, _⟩ :=
      bounds_of_mem_balancedIntervalMergeList width hwidth 0 L (Nat.zero_le L) J.property
    hnode J.val.1 J.val.2 h12 h2L
  convert (hnode 0 L (Nat.zero_le L) le_rfl).inter (MeasurableSet.iInter hnodes) using 1
  ext U
  simp only [canonicalWordTrimTreeGoodOfTargets, canonicalWordTrimOperation, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]

/-- The viability event of the root and its internal intervals in the canonical tree is Borel.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
theorem measurableSet_canonicalWordTrimTreeGood {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (power s : ℕ) (xi : ℝ) (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (delta : ℝ) :
    MeasurableSet (canonicalWordTrimTreeGood hwidth N F power s xi G delta) :=
  measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi (fun _ _ ↦ G) delta

/-- **The joint failure of the canonical tree with one target per interval for a single-base
bound.** If every family has at most `B` operators with `B^k s ≤ count`, leaves have dimension at
most `count`, and every canonical parent of `δ`-viable children of dimension at most `count`, cut
at the midpoint and each viable for its own target, fails to be `δ`-viable for the parent's target
on a set of measure at most `β`, then the root `[0, L)` and its internal intervals are all
`δ`-viable for their own targets outside a set of measure at most `(L - 1) β`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878, under the marker of this module. -/
theorem intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound
    {L q width B power s count : ℕ} (hwidth : 1 ≤ width) (hq : 1 ≤ q)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ B) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : B ^ power * s ≤ count)
    (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {delta : ℝ}
    (hdelta : 0 ≤ delta) (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width),
      let j := J.val.1 + (J.val.2 - J.val.1) / 2
      ∀ (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
      Submodule.IsViable delta S1
        ((T J.val.1 j).map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable delta S2
        ((T j J.val.2).map (Entropy.regionTensorCoordinates q
          (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable delta
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi
            (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) v)
          ((T J.val.1 J.val.2).map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤ beta) :
    intervalSamplingMeasure L q
        (canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi T delta)ᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * beta := by
  have hprofile := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth hq
    N F hN hxi0 hxi1 hleaf hcount
  have hroot := pi_independentIntervalTree_joint_failure_le_of_targets
    (Ω := fun J ↦ Matrix.rankUnitaryProduct
      (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    (fun J W v ↦ canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi W v)
    (fun J W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalWordTrim
      (F J) power s xi W hW) hwidth
    (fun J ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    T delta hdelta beta 0 L (Nat.zero_le L) le_rfl (by
      intro a b hab hbL hlong U j haj hjb J left right hleft hright
      exact hnode J haj hjb left right hleft hright
        (hprofile U a j haj (hjb.trans hbL)) (hprofile U j b hjb hbL))
  simpa only [canonicalWordTrimTreeGoodOfTargets, Set.compl_ofPred, Nat.sub_zero,
    intervalSamplingMeasure, canonicalWordTrimOperation] using hroot

/-- **The joint failure of the canonical tree with one target per interval.** If every canonical
parent of `δ`-viable children of dimension at most `count`, cut at the midpoint and each viable
for its own target, fails to be `δ`-viable for the parent's target on a set of measure at most
`β`, then the root `[0, L)` and its internal intervals are all `δ`-viable for their own targets
outside a set of measure at most `(L - 1) β`. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1878, under the marker of this module. -/
theorem intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le
    {L q width D power s count : ℕ} (hwidth : 1 ≤ width) (hq : 1 ≤ q)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ D ^ 2) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : D ^ (2 * power) * s ≤ count)
    (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {delta : ℝ}
    (hdelta : 0 ≤ delta) (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width),
      let j := J.val.1 + (J.val.2 - J.val.1) / 2
      ∀ (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
      Submodule.IsViable delta S1
        ((T J.val.1 j).map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable delta S2
        ((T j J.val.2).map (Entropy.regionTensorCoordinates q
          (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable delta
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi
            (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) v)
          ((T J.val.1 J.val.2).map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤ beta) :
    intervalSamplingMeasure L q
        (canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi T delta)ᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * beta :=
  intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound (B := D ^ 2)
    hwidth hq N F hN hxi0 hxi1 hleaf (by rwa [← pow_mul]) T hdelta beta hnode

/-- **The joint failure of the canonical tree for a general family-size bound.** If every family
has at most `B` operators with `B^k s ≤ count`, leaves have dimension at most `count`, and every
canonical parent of `δ`-viable children of dimension at most `count` fails to be `δ`-viable on a
set of coordinates of measure at most `β`, then the root `[0, L)` and its internal intervals are
all `δ`-viable outside a set of measure at most `(L - 1) β`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818. -/
theorem intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound
    {L q width B power s count : ℕ} (hwidth : 1 ≤ width) (hq : 1 ≤ q)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ B) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : B ^ power * s ≤ count)
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {delta : ℝ} (hdelta : 0 ≤ delta)
    (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width) (j : ℕ) (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
      Submodule.IsViable delta S1
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable delta S2
        (G.map (Entropy.regionTensorCoordinates q
          (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable delta
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi
            (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) v)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤ beta) :
    intervalSamplingMeasure L q (canonicalWordTrimTreeGood hwidth N F power s xi G delta)ᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * beta :=
  intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth hq N F hN
    hxi0 hxi1 hleaf hcount (fun _ _ ↦ G) hdelta beta (fun J ↦ hnode J _)

/-- **The joint failure of the canonical tree.** If every canonical parent of `δ`-viable children
of dimension at most `count` fails to be `δ`-viable on a set of coordinates of measure at most
`β`, then the root `[0, L)` and its internal intervals are all `δ`-viable outside a set of
measure at most `(L - 1) β`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:alg1`,
lines 1777–1818, under the marker of this module. -/
theorem intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le
    {L q width D power s count : ℕ} (hwidth : 1 ≤ width) (hq : 1 ≤ q)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ D ^ 2) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : D ^ (2 * power) * s ≤ count)
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {delta : ℝ} (hdelta : 0 ≤ delta)
    (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width) (j : ℕ) (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
      Submodule.IsViable delta S1
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable delta S2
        (G.map (Entropy.regionTensorCoordinates q
          (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable delta
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi
            (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) v)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤ beta) :
    intervalSamplingMeasure L q (canonicalWordTrimTreeGood hwidth N F power s xi G delta)ᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * beta :=
  intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound (B := D ^ 2)
    hwidth hq N F hN hxi0 hxi1 hleaf (by rwa [← pow_mul]) G hdelta beta hnode

/-- The depth of the interval tree is logarithmic: `⌈log₂ L⌉ + 1 ≤ 4 log (L + 2)`. -/
theorem clog_add_one_le_four_log_add_two {L : ℕ} (hL : 2 ≤ L) :
    (Nat.clog 2 L : ℝ) + 1 ≤ 4 * Real.log ((L : ℝ) + 2) := by
  have hclog1 : 1 ≤ Nat.clog 2 L := by
    have h0 : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 L - 1) < L :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
  have hpow_le : ((2 : ℝ) ^ (Nat.clog 2 L - 1)) ≤ (L : ℝ) + 2 := by
    have : (2 ^ (Nat.clog 2 L - 1) : ℕ) ≤ L + 2 := by omega
    exact_mod_cast this
  have hlog_pow : ((Nat.clog 2 L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((L : ℝ) + 2) := by
    have hlog := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpred : ((Nat.clog 2 L - 1 : ℕ) : ℝ) ≤ 2 * Real.log ((L : ℝ) + 2) := by
    nlinarith only [hlog_pow, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L - 1)]
  have hLL1 : (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((L : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have hcast : (Nat.clog 2 L : ℝ) = ((Nat.clog 2 L - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hclog1).symm
  linarith only [hcast, hpred, hLL1]

/-- Both halves of an interval of length `n ≥ 2` strictly decrease `Nat.clog 2`.
Supporting ALVV, arXiv:1602.08828v2, merge geometry, lines 1662–1677. -/
theorem clog_two_half_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hrec := Nat.clog_of_two_le (by norm_num : 1 < 2) hn
  exact ⟨by rw [hrec]; exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1,
    by rw [hrec, show n - n / 2 = (n + 2 - 1) / 2 by omega]⟩

/-- Monotonicity of the sampling failure envelope in the target dimension exponent.
Supporting ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
theorem samplingFailureBound_mono_dim {Q s a b : ℕ} (hab : a ≤ b) :
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * a) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) ≤
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * b) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) := by
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _))
      (Real.exp_pos _).le

/-- Elementary lower bound `2 ≤ ⌈4096 r (1 + log r + log D + log (1 / β))⌉₊` for `1 ≤ D`,
`1 ≤ r`, and `0 < β ≤ 1`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1` and
Theorem `t:unique`. -/
theorem two_le_uniform_sample_size {D r : ℕ} {beta : ℝ}
    (hD : 1 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) :
    2 ≤ Nat.ceil (4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta))) := by
  set s := Nat.ceil (4096 * (r : ℝ) *
    (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
  have h1r : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have h2r : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have h3r : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div hbeta).2 hbeta1)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : 1 ≤ 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta) := by
    linarith only [h1r, h2r, h3r]
  have hceil : 4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)) ≤ (s : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrR, hA, hceil])

/-- The canonical merge-tree trimming radius `1 / (1000 D_ref √(L + 1))` is at most `1` whenever
`1 ≤ D_ref`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem treeTrimRadius_le_one {L Dref : ℕ} (hDref : 1 ≤ Dref) :
    1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hprod := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hDref : (1 : ℝ) ≤ Dref) (Real.one_le_sqrt.mpr hL1)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hprod])

end TNLean.MPS.AreaLaw.ALVV
