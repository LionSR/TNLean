/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.IntervalCollectiveTrimming

/-!
# Recorded spanning vectors on an interval

The count and internal-cut ranks refer to the recorded spanning vectors.
They do not assign the same rank bound to an arbitrary vector in their
span. These facts support ALVV, arXiv:1602.08828v2, collective trimming,
lines 646–697, and the degenerate-ground-space construction,
lines 1777–1817.

## Unconditional recorded-rank bounds for the complete interval parent

Every finite seed sequence reaches the stated stopping threshold. The same
terminal full-family image and trim therefore have bounded dimension and
recorded internal-cut ranks. No target, gap or successful-sampling event
is required. Supporting ALVV, arXiv:1602.08828v2, lines 749–755 and
collective trimming at lines 660–697.

**Local fix (repeated sampling and terminal amplification):** The output
is the literal corrected parent, including its terminal image and trim;
see https://sirui-lu.com/QICLean/paper-gaps/alvv16_bootstrap_constants.pdf.

## Dimension and recorded-rank bounds for full short intervals

A full short interval has its original orthonormal basis as a recorded
spanning family. This common leaf argument is shared by the viable-tree
constructions. Source: ALVV, arXiv:1602.08828v2, initialization,
lines 1650–1662. No viability premise is required for these size bounds.
-/

@[expose] public section

section

open ManyBody (interval)

namespace TNLean.MPS.AreaLaw

/-- A space has at most `count` recorded generators whose internal-cut
Schmidt ranks, multiplied by `xi²`, are at most `count`. Supporting ALVV,
arXiv:1602.08828v2, collective trimming, lines 660–697. This is a property
of a spanning family, not a uniform rank bound on its entire span. -/
def IsIntervalSpanWithRankBound (L q p r count : ℕ) (xi : ℝ)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) : Prop :=
  ∃ n : ℕ, n ≤ count ∧
    ∃ u : Fin n → EuclideanSpace ℂ (interval L p r → Fin q),
      S = Submodule.span ℂ (Set.range u) ∧
      ∀ j : ℕ, j < r - p - 1 → ∀ i : Fin n,
        xi ^ 2 * Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (X := fun _ ↦ Fin q)
            (intervalTrimCut L p r j) (u i))) ≤ count

/-- The recorded generator count bounds the actual subspace dimension.
Supporting ALVV, arXiv:1602.08828v2, collective trimming, lines 662–663. -/
theorem IsIntervalSpanWithRankBound.finrank_le {L q p r count : ℕ} {xi : ℝ}
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))}
    (hS : IsIntervalSpanWithRankBound L q p r count xi S) :
    Module.finrank ℂ S ≤ count := by
  obtain ⟨n, hn, u, hu, _⟩ := hS
  rw [hu]
  apply le_trans ?_ hn
  convert _root_.finrank_range_le_card (R := ℂ) u using 1
  · rfl
  · exact (Fintype.card_fin n).symm

/-- The actual collective trim retains its explicit spanning vectors,
count and rank bounds. Supporting ALVV, arXiv:1602.08828v2,
`lem:trimming`, lines 660–697. -/
theorem isIntervalSpanWithRankBound_intervalTrimSubspace {L q p r n count : ℕ}
    {xi : ℝ} (hxi : 0 < xi)
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))}
    (u : OrthonormalBasis (Fin n) ℂ S) (hn : n ≤ count) :
    IsIntervalSpanWithRankBound L q p r count xi
      (intervalTrimSubspace L q p r xi (fun i ↦ (u i : _))) := by
  refine ⟨n, hn, intervalTrimVector L q p r xi (fun i ↦ (u i : _)), rfl, ?_⟩
  intro j hj i
  exact (schmidtRank_cutVector_intervalTrimVector_le hxi u hj i).trans (by exact_mod_cast hn)

/-- A full local space has bounded recorded generators whenever its
dimension fits the count budget and the trimming radius is at most one.
Supporting ALVV, arXiv:1602.08828v2, full local initialization,
lines 1650–1662. -/
theorem isIntervalSpanWithRankBound_top {L q p r count : ℕ} {xi : ℝ}
    (hcount : Module.finrank ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) ≤ count)
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    IsIntervalSpanWithRankBound L q p r count xi ⊤ := by
  classical
  let b := stdOrthonormalBasis ℂ (EuclideanSpace ℂ (interval L p r → Fin q))
  refine ⟨Module.finrank ℂ (EuclideanSpace ℂ (interval L p r → Fin q)),
    hcount, fun i ↦ b i, b.toBasis.span_eq.symm, ?_⟩
  intro j _hj i
  have hrank : Matrix.schmidtRank (WithLp.ofLp
      (ManyBody.cutVector (X := fun _ ↦ Fin q)
        (intervalTrimCut L p r j) (b i))) ≤
      Module.finrank ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) := by
    calc
      _ ≤ Fintype.card (intervalTrimCut L p r j → Fin q) :=
        Matrix.schmidtRank_le_left _
      _ = q ^ (intervalTrimCut L p r j).card := by simp
      _ ≤ q ^ (interval L p r).card := by
        have hle : (intervalTrimCut L p r j).card ≤ (interval L p r).card := by
          simpa only [Fintype.card_coe] using Finset.card_le_univ (intervalTrimCut L p r j)
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · have hpos : 0 < 0 ^ (interval L p r).card := by
            simpa only [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe] using i.pos
          have hcard : (interval L p r).card = 0 := of_not_not fun h ↦ by
            simp [zero_pow h] at hpos
          rw [hcard, Nat.le_zero.mp (hle.trans hcard.le)]
        · exact Nat.pow_le_pow_right hq hle
      _ = Module.finrank ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) := by
        rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hxiSq : xi ^ 2 ≤ 1 := pow_le_one₀ hxi0 hxi1
  calc
    _ ≤ (Matrix.schmidtRank (WithLp.ofLp
        (ManyBody.cutVector (X := fun _ ↦ Fin q)
          (intervalTrimCut L p r j) (b i))) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hxiSq
        (Nat.cast_nonneg (Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (X := fun _ ↦ Fin q)
            (intervalTrimCut L p r j) (b i)))))
    _ ≤ count := by exact_mod_cast hrank.trans hcount

end TNLean.MPS.AreaLaw

end

section

open ManyBody (card_interval_le interval)

namespace TNLean.MPS.AreaLaw

/-- The full short interval satisfies the common dimension and recorded
rank bounds whenever its full dimension fits the leaf count. -/
theorem interval_top_dimension_and_rank_bounds
    {L q p r width count : ℕ} {xi : ℝ}
    (hq : 1 ≤ q) (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hshort : r - p ≤ width) :
    Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) ≤ count ∧
      IsIntervalSpanWithRankBound L q p r count xi ⊤ := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) ≤ count := by
    calc
      _ = q ^ (interval L p r).card := by
        rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ q ^ width := Nat.pow_le_pow_right hq ((card_interval_le _ _).trans hshort)
      _ ≤ count := hleaf
  exact ⟨by simpa only [finrank_top] using hdim,
    isIntervalSpanWithRankBound_top hdim hxi0 hxi1⟩

end TNLean.MPS.AreaLaw

end
