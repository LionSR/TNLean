/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.IntervalMPSBounds
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# The bond dimension of the merge tree without trimming

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, lines 347–352, explain why the procedure
Merge is completed by a trimming step: the bond dimension may grow by a factor at each of the
`O(log n)` levels of the tree, "this only yields an `n^{O(log n)}` algorithm". This file proves the
corresponding bound for the tree of Merge procedures itself, which is the canonical tree with
trimming radius zero (`canonicalSampledIntervalWordTrim_zero`).

**Scope restriction (polynomial factor, bond dimension only):** the source states a running time.
Here the bond dimension is bounded, under the hypothesis that the factor lost at one merge is
polynomial in the length. See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

public section

open ManyBody (interval)

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- **Bond dimension without trimming** (ALVV, arXiv:1602.08828v2, lines 347–352). In the tree of
Merge procedures, without trimming, let every node apply the words of length `power` in at most
`D` operators of bond dimension at most `B` to a sample of dimension `s`. If
`q ^ width ≤ count` and `D ^ power * s ≤ count`, the vectors of the space on `[p, r)` have bond
dimension at most `q ^ width * (count ^ 3 * B ^ power) ^ ⌈log₂ (r - p)⌉`. -/
theorem isIntervalOpenMPS_balancedIntervalSpace_untrimmed {L q width D B power s count : ℕ}
    (hwidth : 1 ≤ width) (hq : 1 ≤ q) (hB : 1 ≤ B) (N : LongIntervalIndex L width → ℕ)
    (F : IntervalOperatorFamily L q width N) (hN : ∀ J, N J ≤ D)
    (hF : ∀ J i, IsIntervalOpenMPO J.property.1 J.property.2.1 B
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (F J i)))
    (hleaf : q ^ width ≤ count) (hcount : D ^ power * s ≤ count)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    {v : EuclideanSpace ℂ (interval L p r → Fin q)}
    (hv : v ∈ balancedIntervalSpace (canonicalWordTrimOperation N F power s 0 U) width hwidth p r) :
    IsIntervalOpenMPS hpr hrL
      (q ^ width * (count ^ 3 * B ^ power) ^ Nat.clog 2 (r - p)) v := by
  have hcount1 : 1 ≤ count := (Nat.one_le_pow _ _ hq).trans hleaf
  have hK : 1 ≤ count ^ 3 * B ^ power :=
    Nat.mul_pos (Nat.pow_pos hcount1) (Nat.pow_pos hB)
  refine (balancedIntervalSpace_invariant_of_midpoint
    (canonicalWordTrimOperation N F power s 0 U) hwidth
    (fun p r S ↦ Module.finrank ℂ S ≤ count ∧ ∀ (hpr : p ≤ r) (hrL : r ≤ L), ∀ v ∈ S,
      IsIntervalOpenMPS hpr hrL (q ^ width * (count ^ 3 * B ^ power) ^ Nat.clog 2 (r - p)) v)
    ?_ ?_ p r hpr hrL).2 hpr hrL v hv
  · intro p r _ _ hshort
    exact ⟨(interval_top_dimension_and_rank_bounds (L := L) (xi := 0) hq le_rfl zero_le_one
      hleaf hshort).1, fun hpr hrL v _ ↦ IsOpenMPS.mono
        (isIntervalOpenMPS_of_mem_top hq hpr hrL hshort v)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hK))⟩
  · intro p r hpk hkr hrL hlong S1 S2 h1 h2
    let J : LongIntervalIndex L width := ⟨(p, r), hpk.trans hkr, hrL, hlong⟩
    let W := adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2
    have hop : canonicalWordTrimOperation N F power s 0 U p _ r hpk hkr S1 S2 =
        ⨆ i, (canonicalIntervalRangeSample L q p r s W (U J.coordinate)).map
          (wordFamily (F J) power i).toLinearMap := by
      refine Eq.trans ?_ (canonicalSampledIntervalWordTrim_zero L q p r (F J) power s W _)
      rw [canonicalWordTrimOperation, independentIntervalOperation, dite_eq_left hrL,
        dite_eq_left hlong]
    rw [hop]
    -- Both halves have the same bound, at one level less.
    have hclog : Nat.clog 2 (r - p) = Nat.clog 2 ((r - p + 1) / 2) + 1 := by
      rw [Nat.clog_of_two_le one_lt_two (by omega)]
      rfl
    set b := q ^ width * (count ^ 3 * B ^ power) ^ Nat.clog 2 ((r - p + 1) / 2) with hb
    have hb1 : 1 ≤ b := Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hK)
    have hle (n : ℕ) (hn : n ≤ (r - p + 1) / 2) :
        q ^ width * (count ^ 3 * B ^ power) ^ Nat.clog 2 n ≤ b :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (Nat.clog_mono_right 2 hn))
    have hW : ∀ w ∈ W, IsIntervalOpenMPS (hpk.trans hkr) hrL (count * count * b) w := by
      intro w hw
      simpa only [max_self, max_eq_right hb1] using
        isIntervalOpenMPS_adjacentIntervalMerge hpk hkr hrL h1.1 h2.1
          (fun v hv ↦ IsOpenMPS.mono (h1.2 hpk (hkr.trans hrL) v hv) (hle _ (by omega)))
          (fun v hv ↦ IsOpenMPS.mono (h2.2 hkr hrL v hv) (hle _ (by omega))) hw
    have hdim := finrank_canonicalIntervalRangeSample L q p r s W (U J.coordinate)
    have hcard : N J ^ power * s ≤ count :=
      (Nat.mul_le_mul_right s (Nat.pow_le_pow_left (hN J) power)).trans hcount
    refine ⟨?_, fun _ _ v hv ↦ ?_⟩
    · have := canonicalSampledIntervalWordTrim_zero L q p r (F J) power s W (U J.coordinate)
      rw [← this]
      exact (finrank_canonicalSampledIntervalWordTrim_le (F J) power s 0 W _).trans hcard
    · refine IsOpenMPS.mono (isIntervalOpenMPS_iSup_wordFamily (hpk.trans hkr) hrL
        (fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (F J i)) (hF J) hdim
        (fun w hw ↦ hW w (canonicalIntervalRangeSample_le W _ hw))
        (by simpa only [StarAlgEquiv.apply_symm_apply] using hv)) ?_
      calc _ ≤ count * (B ^ power * (count * count * b)) := Nat.mul_le_mul_right _ hcard
        _ = _ := by rw [hclog, pow_succ, hb]; ring

/-- **Merge without trimming costs at most `n ^ O(log n)`** (ALVV, arXiv:1602.08828v2,
line 352). If the factor `count ^ 3 * B ^ power` lost at one merge is at most `L ^ a`, the vectors
returned by the tree of Merge procedures on `L` sites have bond dimension at most
`L ^ (a (⌈log₂ L⌉ + 1))`. -/
theorem isOpenMPS_balancedIntervalSpace_untrimmed {L q width D B power s count a : ℕ}
    (hwidth : 1 ≤ width) (hq : 1 ≤ q) (hB : 1 ≤ B) (N : LongIntervalIndex L width → ℕ)
    (F : IntervalOperatorFamily L q width N) (hN : ∀ J, N J ≤ D)
    (hF : ∀ J i, IsIntervalOpenMPO J.property.1 J.property.2.1 B
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (F J i)))
    (hleaf : q ^ width ≤ count) (hcount : D ^ power * s ≤ count)
    (hpoly : count ^ 3 * B ^ power ≤ L ^ a) (U : IntervalSamplingChoices L q)
    {v : EuclideanSpace ℂ (interval L 0 L → Fin q)}
    (hv : v ∈ balancedIntervalSpace (canonicalWordTrimOperation N F power s 0 U) width hwidth
      0 L) :
    IsOpenMPS L q (L ^ (a * (Nat.clog 2 L + 1))) (fullIntervalRead L q v) := by
  have h := isIntervalOpenMPS_balancedIntervalSpace_untrimmed hwidth hq hB N F hN hF hleaf hcount U
    0 L (Nat.zero_le L) le_rfl hv
  refine IsOpenMPS.mono ((isIntervalOpenMPS_fullInterval_iff v).mp h) ?_
  have hwidthL : q ^ width ≤ L ^ a := calc
    q ^ width ≤ count := hleaf
    _ ≤ count ^ 3 := Nat.le_self_pow (by decide) _
    _ ≤ count ^ 3 * B ^ power := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
    _ ≤ L ^ a := hpoly
  rw [Nat.sub_zero, mul_add, mul_one, pow_add, pow_mul, mul_comm (_ ^ _) (L ^ a)]
  exact Nat.mul_le_mul hwidthL (Nat.pow_le_pow_left hpoly _)

end TNLean.MPS.AreaLaw.ALVV
