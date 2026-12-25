/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.AdjacentIntervalMerge
public import QICLean.Probability.Sampling.RankUnitaryProductHaar
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.IntervalFamilyTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.IntervalFamilyTrimmingMeasurable
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Subspace.ViableSubspaceTensorTransport
import QICLean.Probability.Measurable.ViableSubspaceTensorProjectionMeasurable

/-!
# The canonical sampled parent with `k` rounds and one trim

ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, samples `s` vectors of a merged
space, applies `k` rounds of an improving family of operators and trims. This file realizes that
parent through one rank-independent Haar coordinate: the canonical range sample of the merged
space, the image under all words of length `k` in the family, and one collective trim of that
image. The coordinate is a product of unitary groups of every possible rank, fixed before the
merged space is known, so the parent is a jointly Borel function of the merged space and the
coordinate, as the independent-tree failure bound requires.

The fixed-input failure of the sample is Lemma `l:rs`, lines 530–558, with its rank-dependent
overlap `(1 - δ) min(s, Q) / (8 Q)`, transported from the canonical coordinates of the range to
the interval's own coordinates.

**Local fix (complex sphere net count):** the failure bound retains the corrected complex
sphere-net exponent of
https://sirui-lu.com/QICLean/paper-gaps/alvv16_random_sampling_net_count.pdf.
-/

@[expose] public section

open ManyBody (interval)

open MeasureTheory
open scoped TensorProduct Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The products of all words of length `power` in a finite family, indexed by one finite
type. Supporting ALVV, arXiv:1602.08828v2, `l:er`, lines 597–622. -/
noncomputable def wordFamily {N : ℕ} (F : Fin N → E →L[ℂ] E) (power : ℕ) :
    Fin (N ^ power) → E →L[ℂ] E :=
  fun i ↦ (List.ofFn (fun j ↦ F ((finFunctionFinEquiv.symm i) j))).prod

/-- The family of words spans the same image as the words themselves. -/
theorem iSup_map_wordFamily {N : ℕ} (F : Fin N → E →L[ℂ] E) (power : ℕ)
    (S : Submodule ℂ E) :
    ⨆ i, S.map (wordFamily F power i).toLinearMap =
      ⨆ w : Fin power → Fin N, S.map (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap :=
  finFunctionFinEquiv.symm.iSup_comp
    (g := fun w : Fin power → Fin N ↦ S.map (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)

/-- The canonical range sample of an interval subspace: the orthogonal projection is written in
one fixed finite chart, its range is sampled through the coordinate of its rank, and the sample is
carried back to the interval's coordinates. Supporting ALVV, arXiv:1602.08828v2, Lemma `l:rs`,
lines 530–558. -/
noncomputable def canonicalIntervalRangeSample (L q p r s : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) :=
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let P := (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm W.starProjection
  (Matrix.randomRangeSubspace (P.reindex e.symm e.symm) s U).map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap

/-- The canonical sampled parent: the canonical range sample, its image under all words of length
`power` in the family, and one collective trim of that image. Supporting ALVV,
arXiv:1602.08828v2, `l:rs`, lines 530–558, `l:er`, lines 597–622, `lem:trimming`,
lines 660–697, and `t:alg1`, lines 1777–1818. -/
noncomputable def canonicalSampledIntervalWordTrim (L q p r : ℕ) {N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q)) (power s : ℕ) (xi : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) :=
  intervalFamilyTrimStep L q p r (wordFamily F power) xi
    (canonicalIntervalRangeSample L q p r s W U)

/-- With trimming radius zero the canonical sampled parent is the image of the range sample under
all words of length `power`: the procedure Merge of ALVV, arXiv:1602.08828v2, lines 739–743, which
the source uses without trimming under low density (Figure `fig:algo1`, line 1630, and the proof
of Theorem `t:alg2`, line 1873). -/
theorem canonicalSampledIntervalWordTrim_zero (L q p r : ℕ) {N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q)) (power s : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    canonicalSampledIntervalWordTrim L q p r F power s 0 W U =
      ⨆ i, (canonicalIntervalRangeSample L q p r s W U).map
        (wordFamily F power i).toLinearMap := by
  rw [canonicalSampledIntervalWordTrim, intervalFamilyTrimStep, intervalTrimSubspace_zero]
  set V := ⨆ i, (canonicalIntervalRangeSample L q p r s W U).map
    (wordFamily F power i).toLinearMap
  have hspan := (stdOrthonormalBasis ℂ V).toBasis.span_eq
  rw [OrthonormalBasis.coe_toBasis] at hspan
  change Submodule.span ℂ (Set.range (V.subtype ∘ stdOrthonormalBasis ℂ V)) = V
  rw [Set.range_comp, Submodule.span_image, hspan, Submodule.map_top, Submodule.range_subtype]

/-- The canonical range sample has a jointly Borel orthogonal projection whenever the sampled
subspace does. -/
theorem measurable_projectionMatrix_canonicalIntervalRangeSample
    {X : Type*} [MeasurableSpace X] {L q p r : ℕ} (s : ℕ)
    (W : X → Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (W x).starProjection)) :
    Measurable (fun x : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) ↦
      (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
        (canonicalIntervalRangeSample L q p r s (W x.1) x.2).starProjection) := by
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let P := fun x ↦ ((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
    (W x).starProjection).reindex e.symm e.symm
  have hP : Measurable P := by
    have hc : Continuous (fun M : Matrix (interval L p r → Fin q)
        (interval L p r → Fin q) ℂ ↦ M.reindex e.symm e.symm) := by
      change Continuous (fun M : Matrix (interval L p r → Fin q)
        (interval L p r → Fin q) ℂ ↦ fun i j ↦ M (e i) (e j))
      fun_prop
    exact hc.measurable.comp hW
  have hsample0 := (Matrix.measurable_randomRangeSubspace_projection s).comp
    ((hP.comp measurable_fst).prodMk measurable_snd)
  convert Submodule.measurable_projectionMatrix_map_piLpCongrLeft e
    (fun x : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) ↦
      Matrix.randomRangeSubspace (P x.1) s x.2) (by convert hsample0; rfl)
  rfl

/-- The canonical sampled parent has a jointly Borel orthogonal projection whenever the merged
subspace does. -/
theorem measurable_projectionMatrix_canonicalSampledIntervalWordTrim
    {X : Type*} [MeasurableSpace X] {L q p r N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q)) (power s : ℕ) (xi : ℝ)
    (W : X → Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (W x).starProjection)) :
    Measurable (fun x : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) ↦
      (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
        (canonicalSampledIntervalWordTrim L q p r F power s xi (W x.1) x.2).starProjection) := by
  have hS := measurable_projectionMatrix_canonicalIntervalRangeSample (L := L) (q := q) (p := p)
    (r := r) s W hW
  have h := measurable_projectionMatrix_intervalFamilyTrimStep (wordFamily F power) xi
    (fun x : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) ↦
      canonicalIntervalRangeSample L q p r s (W x.1) x.2) hS
  unfold canonicalSampledIntervalWordTrim
  exact h

/-- The canonical range sample has dimension at most the sample size `s`, for every coordinate. -/
theorem finrank_canonicalIntervalRangeSample (L q p r s : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Module.finrank ℂ (canonicalIntervalRangeSample L q p r s W U) ≤ s := by
  unfold canonicalIntervalRangeSample
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [Matrix.finrank_randomRangeSubspace]
  exact min_le_left _ _

/-- For every coordinate, the canonical parent has dimension at most the number of words times
the sample size. -/
theorem finrank_canonicalSampledIntervalWordTrim_le {L q p r N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q)) (power s : ℕ) (xi : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Module.finrank ℂ (canonicalSampledIntervalWordTrim L q p r F power s xi W U) ≤
      N ^ power * s :=
  (finrank_intervalFamilyTrimStep_le (wordFamily F power) xi _).trans
    (Nat.mul_le_mul_left _ (finrank_canonicalIntervalRangeSample L q p r s W U))

/-- When the sampled subspace has dimension at most `s`, the canonical range sample is the whole
subspace, for every coordinate. -/
theorem canonicalIntervalRangeSample_eq_self_of_finrank_le {L q p r s : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW : Module.finrank ℂ W ≤ s)
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    canonicalIntervalRangeSample L q p r s W U = W := by
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  dsimp only [canonicalIntervalRangeSample]
  rw [Matrix.randomRangeSubspace_eq_range_of_rank_le _ s
      ((Matrix.rank_reindex_projectionMatrix e W).trans_le hW) U,
    Matrix.range_reindex_projectionMatrix e W, ← Submodule.map_comp]
  ext x
  simp only [Submodule.mem_map, LinearMap.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).apply_symm_apply y
  · intro hx
    exact ⟨x, hx, (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).apply_symm_apply x⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Lemma `l:rs` for the canonical range sample of an interval subspace `W` of dimension `Q`:
if `W` is `δ`-viable for `T`, the sample fails to be `(1 - c)`-viable, with
`c = (1 - δ) min(s, Q) / (8 Q)`, on a Haar set of measure at most
`(1 + 2 / √c)^{2 dim T} Q e^{-min(s, Q)/16}`. ALVV, arXiv:1602.08828v2, Lemma `l:rs`,
lines 530–558, under the local fix of this module. -/
theorem rankUnitaryHaar_not_isViable_canonicalIntervalRangeSample_le (L q p r s : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    {delta : ℝ} {T : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q) ⊗[ℂ] F)}
    (hT : Submodule.IsViable delta W T) :
    let Q := Module.finrank ℂ W
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {U | ¬Submodule.IsViable (1 - (1 - delta) * min s Q / (8 * (Q : ℝ)))
        (canonicalIntervalRangeSample L q p r s W U) T} ≤
      ENNReal.ofReal ((1 + 2 / Real.sqrt ((1 - delta) * min s Q / (8 * (Q : ℝ)))) ^
        (2 * Module.finrank ℂ T) * (Q : ℝ) * Real.exp (-(((min s Q : ℕ) : ℝ) / 16))) := by
  intro Q
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let J := TensorProduct.congrIsometry I.symm (LinearIsometryEquiv.refl ℂ F)
  let P := ((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  have hrange : LinearMap.range (Matrix.toEuclideanLin P) = W.map I.symm.toLinearMap :=
    Matrix.range_reindex_projectionMatrix e W
  have hPrank : P.rank = Q := by
    have hdim := Module.finrank_eq_card_basis (Matrix.rangeOrthonormalBasis ⟨P, rfl⟩).toBasis
    rw [hrange, I.symm.toLinearEquiv.finrank_map_eq] at hdim
    simpa only [Fintype.card_fin] using hdim.symm
  have hTfin : Submodule.IsViable delta (LinearMap.range (Matrix.toEuclideanLin P))
      (T.map J.toLinearMap) := by
    rw [hrange]
    exact (Submodule.isViable_map_congrIsometry_iff I.symm (LinearIsometryEquiv.refl ℂ F)
      W T).mpr hT
  have hfailure := Matrix.rankUnitaryHaar_not_isViable_randomRangeSubspace_le P s hTfin
  rw [hPrank, J.toLinearEquiv.finrank_map_eq] at hfailure
  have hsample (c : ℝ) (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
      Submodule.IsViable c ((Matrix.randomRangeSubspace P s U).map I.toLinearMap) T ↔
        Submodule.IsViable c (Matrix.randomRangeSubspace P s U) (T.map J.toLinearMap) := by
    have h := Submodule.isViable_map_congrIsometry_iff I.symm (LinearIsometryEquiv.refl ℂ F)
      (delta := c) ((Matrix.randomRangeSubspace P s U).map I.toLinearMap) T
    simpa only [← Submodule.map_comp, LinearIsometryEquiv.toLinearEquiv_symm,
      LinearEquiv.symm_comp, Submodule.map_id] using h.symm
  refine (measure_mono ?_).trans hfailure
  intro U hbad hgood
  exact hbad ((hsample _ U).mpr hgood)

/-- For fixed children of dimension at most `B^k s`, nested targets (`G` close to `Thi`, `Tlo`
close to `Gout`), a single-base family bound `B` (`2 ≤ B`) with `B⁶ Δ ≤ 10⁻⁵`, every number of
rounds `k ≥ 1` with `s ≤ B^k`, and the canonical range sample of the merged space, the image under
all words of length `k` fails to be viable for `Gout` with error `2 ((1024/9) · 10⁻⁵ + ε)` on a
set of coordinates of rank-independent Haar measure at most the failure probability of Lemma `l:rs`.
Auxiliary to ALVV, arXiv:1602.08828v2, Lemmas `l:rs` and `l:er`, lines 530–558 and 597–622, and
Theorems `t:alg1` and `t:alg2`, lines 1777–1878. -/
theorem rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
    {L q p k r B N s power : ℕ} (hpk : p ≤ k) (hkr : k ≤ r) (hB : 2 ≤ B) (hs : 1 ≤ s)
    (hpower : 1 ≤ power) (hspower : s ≤ B ^ power)
    (G Gout Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hG : G ≠ ⊥)
    {epsilon Delta : ℝ} (hepsilon1 : epsilon ≤ 1 / 10000)
    (hGT : Submodule.IsCloseTo epsilon G Thi) (hTG : Submodule.IsCloseTo epsilon Tlo Gout)
    (hDelta : 0 ≤ Delta) (htrade : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (himprove : ∀ (a : ℕ)
      (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
      Submodule.IsViable delta S
        (Thi.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) →
      delta < 1 →
      Submodule.IsViable (Delta ^ a / (1 - delta) ^ 2)
        (⨆ w : Fin a → Fin N, S.map (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Tlo.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (h1 : Submodule.IsViable (3 / 200 : ℝ) S1
      (G.map (Entropy.regionTensorCoordinates q (interval L p k)).toLinearEquiv.toLinearMap))
    (h2 : Submodule.IsViable (3 / 200 : ℝ) S2
      (G.map (Entropy.regionTensorCoordinates q (interval L k r)).toLinearEquiv.toLinearMap))
    (hd1 : Module.finrank ℂ S1 ≤ B ^ power * s)
    (hd2 : Module.finrank ℂ S2 ≤ B ^ power * s) :
    let C := Entropy.regionTensorCoordinates q (interval L p r)
    let W := adjacentIntervalMerge L q p k r hpk hkr S1 S2
    let Q := Module.finrank ℂ W
    let eta : ℝ := if Q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^
        (2 * Module.finrank ℂ (Thi.map C.toLinearEquiv.toLinearMap)) * Q *
          Real.exp (-(s / 16 : ℝ))
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {U | ¬Submodule.IsViable (2 * ((1024 / 9 : ℝ) * (1 / 100000) + epsilon))
        (⨆ w : Fin power → Fin N, (canonicalIntervalRangeSample L q p r s W U).map
          (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Gout.map C.toLinearEquiv.toLinearMap)} ≤ ENNReal.ofReal eta := by
  intro C W Q eta
  have hmerged := isViable_adjacentIntervalMerge hpk hkr G S1 S2 h1 h2
  have hGmap : G.map C.toLinearEquiv.toLinearMap ≠ ⊥ :=
    (Submodule.map_ne_bot_iff (e := C.toLinearEquiv)).mpr hG
  with_reducible_and_instances
    have hW : W ≠ ⊥ :=
      Submodule.isViable_ne_bot_of_target_ne_bot hmerged (by norm_num) hGmap
  have hQ0 : 0 < Q := Nat.zero_lt_of_lt (Submodule.one_le_finrank_iff.mpr hW)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQbound : Q ≤ (B ^ power * s) ^ 2 := by
    calc Q ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
          finrank_adjacentIntervalMerge_le hpk hkr S1 S2
      _ ≤ (B ^ power * s) * (B ^ power * s) := Nat.mul_le_mul hd1 hd2
      _ = (B ^ power * s) ^ 2 := by ring
  have hGTmap := (Submodule.isCloseTo_map_iff C).mpr hGT
  have hTGmap := (Submodule.isCloseTo_map_iff C).mpr hTG
  have hWT : Submodule.IsViable (1 / 4 : ℝ) W (Thi.map C.toLinearEquiv.toLinearMap) :=
    (Submodule.IsCloseTo.trans hmerged hGTmap (by norm_num)).of_le (by linarith only [hepsilon1])
  obtain ⟨hc, herror⟩ :=
    merge_single_base_power_error_le hB hpower hspower hQ0 hQbound hDelta htrade
  set c := (1 - (1 / 4 : ℝ)) * ((min s Q : ℕ) : ℝ) / (8 * Q) with hcdef
  have hcle : c ≤ 3 / 32 := by
    have hmin : ((min s Q : ℕ) : ℝ) ≤ Q := by exact_mod_cast min_le_right s Q
    rw [hcdef, div_le_iff₀ (by positivity)]
    nlinarith only [hmin, hQR]
  have hsub : {U | ¬Submodule.IsViable (2 * ((1024 / 9 : ℝ) * (1 / 100000) + epsilon))
        (⨆ w : Fin power → Fin N, (canonicalIntervalRangeSample L q p r s W U).map
          (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Gout.map C.toLinearEquiv.toLinearMap)} ⊆
      {U | ¬Submodule.IsViable (1 - c) (canonicalIntervalRangeSample L q p r s W U)
        (Thi.map C.toLinearEquiv.toLinearMap)} := by
    intro U hbad hsample
    apply hbad
    have hfiltered := himprove power _ (1 - c) hsample (by linarith only [hc])
    rw [sub_sub_cancel] at hfiltered
    exact (Submodule.IsCloseTo.trans hfiltered hTGmap (by positivity)).of_le
      (by linarith only [herror])
  refine (measure_mono hsub).trans ?_
  by_cases hQs : Q ≤ s
  · have hempty : {U | ¬Submodule.IsViable (1 - c) (canonicalIntervalRangeSample L q p r s W U)
        (Thi.map C.toLinearEquiv.toLinearMap)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      apply hU
      rw [canonicalIntervalRangeSample_eq_self_of_finrank_le W hQs U]
      exact hWT.of_le (by linarith only [hcle])
    rw [hempty, measure_empty]
    exact zero_le
  · have hmin : min s (Module.finrank ℂ W) = s := min_eq_left (le_of_lt (not_le.mp hQs))
    have hfailure := rankUnitaryHaar_not_isViable_canonicalIntervalRangeSample_le
      L q p r s W hWT
    refine hfailure.trans (le_of_eq ?_)
    simp only [eta, hQs, ↓reduceIte, hmin]
    rfl

/-- For fixed children of dimension at most `B^k s`, a single-base family bound `B` (`2 ≤ B`) with
`B⁶ Δ ≤ 10⁻⁵`, every number of rounds `k ≥ 1` with `s ≤ B^k`, and the canonical range sample of
the merged space, the image under all words of length `k` fails to be viable for the original
target `G` with error `2 ((1024/9) · 10⁻⁵ + ε)` on a set of coordinates of rank-independent Haar
measure at most the failure probability of Lemma `l:rs`. Auxiliary to ALVV, arXiv:1602.08828v2,
Lemmas `l:rs` and `l:er`, lines 530–558 and 597–622, and Theorem `t:alg1`, lines 1777–1818. -/
theorem rankUnitaryHaar_canonical_interval_word_image_failure_le_of_base
    {L q p k r B N s power : ℕ} (hpk : p ≤ k) (hkr : k ≤ r) (hB : 2 ≤ B) (hs : 1 ≤ s)
    (hpower : 1 ≤ power) (hspower : s ≤ B ^ power)
    (G T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hG : G ≠ ⊥)
    {epsilon Delta : ℝ} (hepsilon1 : epsilon ≤ 1 / 10000)
    (hGT : Submodule.IsCloseTo epsilon G T) (hTG : Submodule.IsCloseTo epsilon T G)
    (hDelta : 0 ≤ Delta) (htrade : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (himprove : ∀ (a : ℕ)
      (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
      Submodule.IsViable delta S
        (T.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) →
      delta < 1 →
      Submodule.IsViable (Delta ^ a / (1 - delta) ^ 2)
        (⨆ w : Fin a → Fin N, S.map (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (T.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (h1 : Submodule.IsViable (3 / 200 : ℝ) S1
      (G.map (Entropy.regionTensorCoordinates q (interval L p k)).toLinearEquiv.toLinearMap))
    (h2 : Submodule.IsViable (3 / 200 : ℝ) S2
      (G.map (Entropy.regionTensorCoordinates q (interval L k r)).toLinearEquiv.toLinearMap))
    (hd1 : Module.finrank ℂ S1 ≤ B ^ power * s)
    (hd2 : Module.finrank ℂ S2 ≤ B ^ power * s) :
    let C := Entropy.regionTensorCoordinates q (interval L p r)
    let W := adjacentIntervalMerge L q p k r hpk hkr S1 S2
    let Q := Module.finrank ℂ W
    let eta : ℝ := if Q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^
        (2 * Module.finrank ℂ (T.map C.toLinearEquiv.toLinearMap)) * Q *
          Real.exp (-(s / 16 : ℝ))
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {U | ¬Submodule.IsViable (2 * ((1024 / 9 : ℝ) * (1 / 100000) + epsilon))
        (⨆ w : Fin power → Fin N, (canonicalIntervalRangeSample L q p r s W U).map
          (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (G.map C.toLinearEquiv.toLinearMap)} ≤ ENNReal.ofReal eta :=
  rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base hpk hkr hB hs hpower
    hspower G G T T hG hepsilon1 hGT hTG hDelta htrade F himprove S1 S2 h1 h2 hd1 hd2

end TNLean.MPS.AreaLaw.ALVV
