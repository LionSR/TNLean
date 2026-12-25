/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingChoices
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import QICLean.ManyBody.Subspace.Sampling.SampleOnceMergePrime
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterIteration
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGSampleOnceParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGFilterTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.RegionalImprovingMPOFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import QICLean.Analysis.Parameter.ViableRefinementParameters
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalGroundReference
import QICLean.Analysis.Subspace.ViableSubspaceErrorReduction
import QICLean.Probability.Measurable.ViableSubspaceTensorProjectionMeasurable

/-!
# Physical sample-once interleaved `D s²` merge tree and Ritz output

Connects the abstract sample-once interleaved `fig:merge-prime` procedure in
`QICLean.ManyBody.Subspace.Sampling.SampleOnceMergePrime` to physical nearest-neighbour chains
satisfying Assumption (DG). With single-base count `D = D_inner ^ 2 = (m * ell ^ 2) ^ (44 * ell)`
from `DGSampleOnceParameters`, every interval carries a physical family of at most `D` operators
with `D ^ 6 * Delta = 1 / 200000 ≤ 1 / 100000`: the hard-clipped filter beyond `4 * ell` sites and
the matrix units otherwise. The leaves may have any width from `1` to `4 * ell`; width `1` is the
printed tree, begun at single sites. Running `k = Nat.clog D s` interleaved family-and-trim rounds
after one canonical Haar sample yields `M = D ^ k * s ≤ D * s ^ 2` unconditionally for every seed
and interval, with arbitrary per-merge failure `beta ∈ (0, 1)`, full `(L - 1) * beta` Borel tree
failure bound, strict `> 1 - 1 / L` success probability at `beta = 1 / L ^ 2` (`L ≥ 2`), and
per-sample final raw-filter-and-trim Ritz ground-space extraction.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and Theorem `t:alg1`,
lines 1777–1817.

**Local fix (ALVV16 Fig. `fig:merge-prime` and final refinement):** The sample-once interleaved loop
uses the recursive assignment, sharp normalized error reduction, quadratic reference accuracy, exit
tolerance `1 / 400`, single-base count `D = D_inner ^ 2` with `k = Nat.clog D s`, corrected complex
sphere-net exponent, and collective trimming constant `2 ξ √(m b)`; final refinement uses the
normalized raw-filter gain. See `docs/paper-gaps/alvv16_approximation_parameters.tex`,
`docs/paper-gaps/alvv16_final_filter_gain.tex`, and the companion QICLean notes
<https://sirui-lu.com/QICLean/paper-gaps/alvv16_bootstrap_constants.pdf>,
<https://sirui-lu.com/QICLean/paper-gaps/alvv16_random_sampling_net_count.pdf>, and
<https://sirui-lu.com/QICLean/paper-gaps/alvv16_trimming_constant.pdf>.

**Scope restriction (hard-clipped families, capped gap, and running time):** Families on
intervals of more than `4 * ell` sites act through the hard-clipped Hamiltonian, quantitative
parameters use `g = min gamma 1` and depend on `beta` through
`w = 1 + log r + log (1 / beta)`, and no algorithmic running time or soft-Hamiltonian Generate
identification is asserted. See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (interval)
open MeasureTheory
open scoped BigOperators ENNReal TensorProduct
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

section IntervalSampleOnceOperations

private theorem map_range_projectionMatrix_reindex_interval {σ : Type*} [Fintype σ]
    [DecidableEq σ] {d : ℕ} (e : Fin d ≃ σ) (W : Submodule ℂ (EuclideanSpace ℂ σ)) :
    let P := ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm W.starProjection).reindex
      e.symm e.symm
    P.rank = Module.finrank ℂ W ∧ (Matrix.toEuclideanLin P).range.map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap = W := by
  intro P; let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hproj : P = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
      (W.map I.symm.toLinearMap).starProjection := by
    simpa only [P, I, LinearIsometryEquiv.piLpCongrLeft_symm] using
      (Submodule.projectionMatrix_map_piLpCongrLeft e.symm W).symm
  have hrange : (Matrix.toEuclideanLin P).range = W.map I.symm.toLinearMap := by
    rw [hproj]
    change ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) ((Matrix.toEuclideanCLM (n := Fin d)
      (𝕜 := ℂ)).symm (W.map I.symm.toLinearMap).starProjection)).toLinearMap.range = _
    rw [StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]
  have hmap : (Matrix.toEuclideanLin P).range.map I.toLinearMap = W := by
    rw [hrange, ← Submodule.map_comp, show I.toLinearMap.comp I.symm.toLinearMap = LinearMap.id
      from LinearMap.ext fun x ↦ I.apply_symm_apply x, Submodule.map_id]
  have hdim := Module.finrank_eq_card_basis (Matrix.rangeOrthonormalBasis ⟨P, rfl⟩).toBasis
  rw [hrange, I.symm.toLinearEquiv.finrank_map_eq] at hdim
  exact ⟨by simpa only [Fintype.card_fin] using hdim.symm, hmap⟩

private theorem isCloseTo_prodExt_iSup_map_of_tensor_decomposition_sharp {L q N : ℕ}
    (J : Finset (Fin L)) {Delta : ℝ} (hDelta0 : 0 ≤ Delta)
    (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (F : Fin N → EuclideanSpace ℂ (↥J → Fin q) →L[ℂ] EuclideanSpace ℂ (↥J → Fin q))
    (Rop : Fin N → EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
      EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
    (K : (EuclideanSpace ℂ (↥J → Fin q) ⊗[ℂ] EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (↥J → Fin q) ⊗[ℂ] EuclideanSpace ℂ ({v // v ∉ J} → Fin q)))
    (hdec : K = ∑ i, TensorProduct.mapL (F i) (Rop i))
    {Tc : Submodule ℂ (EuclideanSpace ℂ (↥J → Fin q) ⊗[ℂ]
      EuclideanSpace ℂ ({v // v ∉ J} → Fin q))}
    (hTc : Tc = T.map (Entropy.regionTensorCoordinates q J).toLinearEquiv.toLinearMap)
    (hKT : ∀ x ∈ Tc, K x ∈ Tc) (hKTo : ∀ z ∈ Tcᗮ, K z ∈ Tcᗮ)
    (hlow : ∀ x ∈ Tc, ‖x‖ ≤ ‖K x‖) (hhigh : ∀ z ∈ Tcᗮ, ‖K z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) :
    ∀ delta, 0 ≤ delta → delta < 1 →
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (↥J → Fin q)),
      Submodule.IsCloseTo delta (Submodule.prodExt S ({v // v ∉ J} → Fin q))
        (T.map (Entropy.regionConfigurationSplit q J).toLinearEquiv.toLinearMap) →
      Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
        (Submodule.prodExt (⨆ i, S.map (F i).toLinearMap) ({v // v ∉ J} → Fin q))
        (T.map (Entropy.regionConfigurationSplit q J).toLinearEquiv.toLinearMap) := by
  subst hTc
  exact fun delta hdelta0 hdelta1 S hS ↦
    (Entropy.isCloseTo_prodExt_region_iff_isViable J _ T).mpr
      (((Entropy.isCloseTo_prodExt_region_iff_isViable J S T).mp hS
        ).map_of_tensor_decomposition_sharp F Rop hdec hdelta0 hdelta1 hDelta0 hKT hKTo
        hlow hhigh).2

/-- Canonical sample-once interleaved parent on `[p, r)`, instantiating
`Entropy.canonicalSampleOnceInterleavedTrim` with `intervalTrimCut L p r` and `k` rounds
of `Entropy.familyTrimStep` (definitionally `intervalFamilyTrimStep`). Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673. -/
noncomputable def canonicalSampleOnceIntervalParent (L q p r : ℕ) {N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (k s : ℕ) (xi : ℝ) (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) :=
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let P := ((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  Entropy.canonicalSampleOnceInterleavedTrim (n := fun _ : interval L p r ↦ q)
    e (intervalTrimCut L p r) xi (r - p - 1) k s F P U

/-- Joint Borel measurability of the ambient orthogonal projection of
`canonicalSampleOnceIntervalParent`. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1664–1673. -/
theorem measurable_projectionMatrix_canonicalSampleOnceIntervalParent
    {X : Type*} [MeasurableSpace X] {L q p r N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (k s : ℕ) (xi : ℝ) (W : X → Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (W x).starProjection)) :
    Measurable (fun x : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) ↦
      (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
        (canonicalSampleOnceIntervalParent L q p r F k s xi (W x.1) x.2).starProjection) := by
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  have hreindex : Continuous (fun M : Matrix (interval L p r → Fin q)
      (interval L p r → Fin q) ℂ ↦ M.reindex e.symm e.symm) := by fun_prop
  let input : X × Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) →
      Matrix (Fin (Fintype.card (interval L p r → Fin q)))
        (Fin (Fintype.card (interval L p r → Fin q))) ℂ ×
      Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)) := fun x ↦
    (((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
      (W x.1).starProjection).reindex e.symm e.symm, x.2)
  have hinput : Measurable input :=
    ((hreindex.measurable.comp hW).comp measurable_fst).prodMk measurable_snd
  exact (Entropy.measurable_projectionMatrix_canonicalSampleOnceInterleavedTrim
    (n := fun _ : interval L p r ↦ q) e (intervalTrimCut L p r) xi (r - p - 1) k s F).comp
    (f := input) hinput

/-- Unconditional dimension and recorded-generator cutwise Schmidt-rank profile of
`canonicalSampleOnceIntervalParent` for every candidate `W` and every seed `U`.
Supporting ALVV, arXiv:1602.08828v2, Lemma `lem:trimming`, lines 660–697, and
Figure `fig:merge-prime`, lines 1664–1673. -/
theorem canonicalSampleOnceIntervalParent_profile {L q p r N D k s : ℕ} (hN : N ≤ D) (hk : 1 ≤ k)
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    {xi : ℝ} (hxi : 0 < xi) (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Module.finrank ℂ (canonicalSampleOnceIntervalParent L q p r F k s xi W U) ≤ D ^ k * s ∧
      IsIntervalSpanWithRankBound L q p r (D ^ k * s) xi
        (canonicalSampleOnceIntervalParent L q p r F k s xi W U) := by
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let P := ((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  let S0 := (Matrix.randomRangeSubspace P s U).map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap
  have hpow : Fintype.card (Fin N) ^ k * Module.finrank ℂ S0 ≤ D ^ k * s := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hN k)
      (Matrix.finrank_map_randomRangeSubspace_le P s U _)
  obtain ⟨t, v, ht, hspan, hrank⟩ :=
    Entropy.exists_spanning_schmidtRank_familyTrimIterate_succ (intervalTrimCut L p r)
      (intervalTrimCut_mono L p r) hxi (r - p - 1) F S0 hk
  exact ⟨(Entropy.finrank_familyTrimIterate_le _ xi (r - p - 1) F S0 k).trans hpow,
    t, ht.trans hpow, v, hspan.symm, fun j hj i ↦
      ((le_div_iff₀' (pow_pos hxi 2)).mp (hrank i j hj)).trans (by exact_mod_cast hpow)⟩

/-- Balanced interval merge operation built from `canonicalSampleOnceIntervalParent` with one
independent rank-independent Haar coordinate per interval. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817. -/
noncomputable def canonicalSampleOnceOperation {L q width : ℕ}
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (k s : ℕ) (xi : ℝ) (U : IntervalSamplingChoices L q) : IntervalMergeOperation L q :=
  independentIntervalOperation
    (Ω := fun J ↦ Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    (fun J W v ↦ canonicalSampleOnceIntervalParent L q J.val.1 J.val.2 (F J) k s xi W v) U

/-- Joint viability event at `[0, L)` and all listed internal intervals of the balanced tree
driven by `canonicalSampleOnceOperation`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1`,
lines 1777–1817. -/
def canonicalSampleOnceTreeGood {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (k s : ℕ) (xi : ℝ) (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (delta : ℝ) :
    Set (IntervalSamplingChoices L q) :=
  {U | Submodule.IsViable delta
      (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi U) width hwidth 0 L)
      (G.map (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) ∧
    ∀ J ∈ balancedIntervalMergeList width hwidth 0 L, Submodule.IsViable delta
      (balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi U) width hwidth J.1 J.2)
      (G.map (Entropy.regionTensorCoordinates q (interval L J.1 J.2)).toLinearEquiv.toLinearMap)}

/-- Joint Borel measurability of `canonicalSampleOnceTreeGood`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1817. -/
theorem measurableSet_canonicalSampleOnceTreeGood {L q width : ℕ} (hwidth : 1 ≤ width)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (k s : ℕ) (xi : ℝ) (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (delta : ℝ) :
    MeasurableSet (canonicalSampleOnceTreeGood hwidth N F k s xi G delta) := by
  have hnode (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :=
    Submodule.measurableSet_isViable_of_measurable_projectionMatrix
      (σ := interval L p r → Fin q) (β := {v // v ∉ interval L p r} → Fin q)
      (fun U ↦ balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi U) width hwidth p r)
      (measurable_projectionMatrix_and_dependsOn_independentIntervalTree
        (Ω := fun J ↦ Matrix.rankUnitaryProduct
          (Fintype.card (interval L J.1.val J.2.val → Fin q)))
        (fun J W v ↦ canonicalSampleOnceIntervalParent L q J.val.1 J.val.2 (F J) k s xi W v)
        (fun J W hW ↦ measurable_projectionMatrix_canonicalSampleOnceIntervalParent
          (F J) k s xi W hW) hwidth p r hpr hrL).1
      delta (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap)
  have hnodes (J : {J : ℕ × ℕ // J ∈ balancedIntervalMergeList width hwidth 0 L}) :=
    have hb := bounds_of_mem_balancedIntervalMergeList width hwidth 0 L (Nat.zero_le L) J.property
    hnode J.val.1 J.val.2 hb.2.1 hb.2.2.1
  convert (hnode 0 L (Nat.zero_le L) le_rfl).inter (MeasurableSet.iInter hnodes) using 1
  ext U; simp only [canonicalSampleOnceTreeGood, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_iInter, Subtype.forall]

/-- Every node of the sample-once interleaved balanced tree unconditionally obeys the dimension
and recorded-generator cutwise Schmidt-rank bound `D ^ k * s` for every seed. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and `t:alg1`, lines 1777–1817. -/
theorem canonicalSampleOnceTree_profile {L q width D k s : ℕ}
    (hwidth : 1 ≤ width) (hq : 1 ≤ q) (hk : 1 ≤ k) (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ D) {xi : ℝ} (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hleaf : q ^ width ≤ D ^ k * s)
    (U : IntervalSamplingChoices L q) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi U) width hwidth p r
    Module.finrank ℂ S ≤ D ^ k * s ∧ IsIntervalSpanWithRankBound L q p r (D ^ k * s) xi S := by
  apply balancedIntervalSpace_invariant (canonicalSampleOnceOperation N F k s xi U) hwidth
    (fun a b S ↦ Module.finrank ℂ S ≤ D ^ k * s ∧
      IsIntervalSpanWithRankBound L q a b (D ^ k * s) xi S)
    (fun _ _ _ _ hshort ↦ interval_top_dimension_and_rank_bounds hq hxi.le hxi1 hleaf hshort)
    ?_ p r hpr hrL
  intro a mid b ham hmb hbL hlong S1 S2 _ _
  let J : LongIntervalIndex L width := ⟨(a, b), ham.trans hmb, hbL, hlong⟩
  have hop : canonicalSampleOnceOperation N F k s xi U a mid b ham hmb S1 S2 =
      canonicalSampleOnceIntervalParent L q a b (F J) k s xi
        (adjacentIntervalMerge L q a mid b ham hmb S1 S2) (U (LongIntervalIndex.coordinate J)) := by
    dsimp only [canonicalSampleOnceOperation, independentIntervalOperation]
    rw [dite_eq_left hbL, dite_eq_left hlong]
  rw [hop]; exact canonicalSampleOnceIntervalParent_profile (hN J) hk (F J) hxi _ _

end IntervalSampleOnceOperations

section RegionalMergePrimeStep

private theorem subregionCut_interval_mono (L p : ℕ) (J : Finset (Fin L)) :
    Monotone (fun j : ℕ ↦ Entropy.subregionCut J (interval L p (p + j + 1))) := fun _ _ hj _ hv ↦
  Entropy.mem_subregionCut.mpr
    (ManyBody.interval_mono le_rfl (by omega) (Entropy.mem_subregionCut.mp hv))

private theorem schmidtRank_cutEnvVector_region_eq_interval {L q Dref p endR : ℕ}
    (hDref : 1 ≤ Dref) {Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    (hUref : ∀ z ∈ Uref, IsOpenMPS L q Dref (fun x ↦ z x)) {J : Finset (Fin L)}
    (hJ : J = interval L p endR) {t : EuclideanSpace ℂ ((J → Fin q) × ({v // v ∉ J} → Fin q))}
    (ht : t ∈ Uref.map (Entropy.regionConfigurationSplit q J).toLinearEquiv.toLinearMap)
    (j : ℕ) (hj : j < endR - p - 1) :
    Matrix.schmidtRank (WithLp.ofLp (Entropy.cutEnvVector (n := fun _ : J ↦ q)
      (Entropy.subregionCut J (interval L p (p + j + 1))) t)) ≤ Dref ^ 2 := by
  subst hJ; exact schmidtRank_cutEnvVector_interval_reference_le hDref hUref p endR ht j hj

/-- Adaptive binary sample-once merge step on adjacent chain intervals
`interval L p mid` and `interval L mid endR`, directly instantiating QICLean's
`Entropy.prod_binary_failure_canonicalRegionalMergePrime_half_scale` from a physical
tensor-decomposed filter `K = ∑ i, F i ⊗ Rop i` and open-MPS reference `Uref`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and
Theorem `t:alg1`, lines 1777–1817. -/
theorem prod_binary_failure_physical_dg_sampleOnce_step
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L q p mid endR N d D r Dref s k : ℕ} {beta Delta tau xi : ℝ} {p1 p2 : ℝ≥0∞}
    (hpm : p ≤ mid) (hmr : mid ≤ endR) (hD : 2 ≤ D) (hr : 1 ≤ r) (hDref : 1 ≤ Dref)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hsEq : s = Entropy.uniformMergeSampleSize D r beta) (hkEq : k = Nat.clog D s)
    (hN : N ≤ D) (hDelta0 : 0 ≤ Delta) (hDelta : (D : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (htau0 : 0 ≤ tau) (htauSmall : tau ≤ 1 / 200) (hxi : 0 < xi)
    (htauRef : 4 * tau ≤ (3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt (((endR - p - 1 : ℕ) : ℝ) * ((Dref ^ 2 : ℕ) : ℝ)) ≤
      3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (G T Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hTdim : Module.finrank ℂ T ≤ r)
    (hTG : Submodule.IsCloseTo tau T G) (hGT : Submodule.IsCloseTo tau G T)
    (hTU : Submodule.IsCloseTo (4 * tau) T Uref) (hUT : Submodule.IsCloseTo (4 * tau) Uref T)
    (hUref : ∀ z ∈ Uref, IsOpenMPS L q Dref (fun x ↦ z x))
    (e : Fin d ≃ (↥(interval L p mid ∪ interval L mid endR) → Fin q))
    (F : Fin N → EuclideanSpace ℂ (↥(interval L p mid ∪ interval L mid endR) → Fin q) →L[ℂ]
      EuclideanSpace ℂ (↥(interval L p mid ∪ interval L mid endR) → Fin q))
    (Rop : Fin N → EuclideanSpace ℂ ({v // v ∉ interval L p mid ∪ interval L mid endR} → Fin q)
      →L[ℂ] EuclideanSpace ℂ ({v // v ∉ interval L p mid ∪ interval L mid endR} → Fin q))
    (K : (EuclideanSpace ℂ (↥(interval L p mid ∪ interval L mid endR) → Fin q) ⊗[ℂ]
        EuclideanSpace ℂ ({v // v ∉ interval L p mid ∪ interval L mid endR} → Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (↥(interval L p mid ∪ interval L mid endR) → Fin q) ⊗[ℂ]
        EuclideanSpace ℂ ({v // v ∉ interval L p mid ∪ interval L mid endR} → Fin q)))
    (hdec : K = ∑ i, TensorProduct.mapL (F i) (Rop i))
    (hKT : ∀ x ∈ T.map (Entropy.regionTensorCoordinates q
      (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap, K x ∈ T.map
      (Entropy.regionTensorCoordinates q
        (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap)
    (hKTo : ∀ z ∈ (T.map (Entropy.regionTensorCoordinates q
      (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap)ᗮ, K z ∈ (T.map
      (Entropy.regionTensorCoordinates q
        (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap)ᗮ)
    (hlow : ∀ x ∈ T.map (Entropy.regionTensorCoordinates q
      (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap, ‖x‖ ≤ ‖K x‖)
    (hhigh : ∀ z ∈ (T.map (Entropy.regionTensorCoordinates q
      (interval L p mid ∪ interval L mid endR)).toLinearEquiv.toLinearMap)ᗮ,
      ‖K z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2)
    (V1 : α → Submodule ℂ (EuclideanSpace ℂ (interval L p mid → Fin q)))
    (V2 : γ → Submodule ℂ (EuclideanSpace ℂ (interval L mid endR → Fin q)))
    (hV1Meas : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L p mid → Fin q) (𝕜 := ℂ)).symm (V1 x).starProjection))
    (hV2Meas : Measurable (fun y ↦ (Matrix.toEuclideanCLM
      (n := interval L mid endR → Fin q) (𝕜 := ℂ)).symm (V2 y).starProjection))
    (hp1 : μ {x | ¬ Submodule.IsViable (3 / 200) (V1 x) (G.map (Entropy.regionTensorCoordinates q
      (interval L p mid)).toLinearEquiv.toLinearMap)} ≤ p1)
    (hp2 : ν {y | ¬ Submodule.IsViable (3 / 200) (V2 y) (G.map (Entropy.regionTensorCoordinates q
      (interval L mid endR)).toLinearEquiv.toLinearMap)} ≤ p2)
    (hdim1 : ∀ x, Module.finrank ℂ (V1 x) ≤ D ^ k * s)
    (hdim2 : ∀ y, Module.finrank ℂ (V2 y) ≤ D ^ k * s) :
    let J := interval L p mid ∪ interval L mid endR
    let C := fun j : ℕ ↦ Entropy.subregionCut J (interval L p (p + j + 1))
    let merge := Entropy.canonicalRegionalMergePrime (interval L p mid) (interval L mid endR)
      (ManyBody.disjoint_interval_interval p mid endR) e C xi (endR - p - 1) k s F
    1 ≤ k ∧ 2 ≤ s ∧ D ^ k * s ≤ D * s ^ 2 ∧
    (∀ ω : (α × γ) × Matrix.rankUnitaryProduct d,
      Module.finrank ℂ (merge (V1 ω.1.1) (V2 ω.1.2) ω.2) ≤ D ^ k * s ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (↥J → Fin q)), t ≤ D ^ k * s ∧
        Submodule.span ℂ (Set.range v) = merge (V1 ω.1.1) (V2 ω.1.2) ω.2 ∧
        ∀ i c, c < endR - p - 1 →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            ((D ^ k * s : ℕ) : ℝ) / xi ^ 2) ∧
    ((μ.prod ν).prod (Matrix.rankUnitaryHaar d))
      {ω : (α × γ) × Matrix.rankUnitaryProduct d |
        ¬ Submodule.IsViable (3 / 200) (merge (V1 ω.1.1) (V2 ω.1.2) ω.2)
          (G.map (Entropy.regionTensorCoordinates q J).toLinearEquiv.toLinearMap)} ≤
      p1 + p2 + ENNReal.ofReal beta := by
  intro J C merge
  let split := Entropy.regionConfigurationSplit q (interval L p mid ∪ interval L mid endR)
  have hF := isCloseTo_prodExt_iSup_map_of_tensor_decomposition_sharp
    (interval L p mid ∪ interval L mid endR) hDelta0 T F Rop K hdec rfl hKT hKTo hlow hhigh
  have hTdim' : Module.finrank ℂ (T.map split.toLinearEquiv.toLinearMap) ≤ r := by
    rwa [LinearEquiv.finrank_map_eq]
  have hN' : Fintype.card (Fin N) ≤ D := by simpa only [Fintype.card_fin] using hN
  with_reducible_and_instances
    exact Entropy.prod_binary_failure_canonicalRegionalMergePrime_half_scale
      (interval L p mid) (interval L mid endR) (ManyBody.disjoint_interval_interval p mid endR)
      e G (T.map split.toLinearEquiv.toLinearMap) (Uref.map split.toLinearEquiv.toLinearMap) F
      hDelta0 hF C (subregionCut_interval_mono L p _) hxi (mul_nonneg (by norm_num) htau0)
      ((Submodule.isCloseTo_map_iff split).mpr hTU) ((Submodule.isCloseTo_map_iff split).mpr hUT)
      (fun t ht j hj ↦ schmidtRank_cutEnvVector_region_eq_interval hDref hUref
        (ManyBody.interval_union_interval hpm hmr) ht j hj)
      (((Submodule.isCloseTo_map_iff split).mpr hGT).of_le htauSmall)
      (((Submodule.isCloseTo_map_iff split).mpr hTG).of_le htauSmall)
      μ ν hD hr hbeta hbeta1 hTdim' V1 V2 hV1Meas hV2Meas hp1 hp2
      hsEq hkEq hN' hDelta htauRef hbudget hdim1 hdim2

end RegionalMergePrimeStep

section PhysicalSampleOnceTree

/-- On every interval there are at most `D` operators that improve viability for a target close to
the ground space: the hard-clipped filter beyond `4 * ell` sites, the matrix units otherwise.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1621–1643. -/
private theorem exists_interval_target_word_family
    {L q m ell D : ℕ} {g tau t Delta : ℝ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu : ℝ) (hmu : mu ∈ spectrum ℝ Φ.hamiltonian)
    (hgapg : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = mu ∨ mu + g ≤ z)
    (hq2 : 2 ≤ q) (hqm : q ≤ m) (hell : 1 ≤ ell) (ht : 21 ≤ t) (hg : 0 < g) (hg1 : g ≤ 1)
    (hfilter : (200 * tau ≤ 1) ∧
      ((288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ (200 * tau) * g / 1000000) ∧
      ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta)
    (hDEq : D = ((m * ell ^ 2) ^ (22 * ell)) ^ 2) (hDelta0 : 0 ≤ Delta) (htau0 : 0 < tau)
    (hH : Φ.hamiltonian.IsHermitian) (p endR : ℕ) (hpr : p ≤ endR) (hrL : endR ≤ L) :
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
      (F : Fin N → EuclideanSpace ℂ (interval L p endR → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L p endR → Fin q)),
      N ≤ D ∧ Module.finrank ℂ T = Module.finrank ℂ G ∧
      Submodule.IsCloseTo tau T G ∧ Submodule.IsCloseTo tau G T ∧
      (∀ (power : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q))) (delta : ℝ),
        Submodule.IsViable delta S (T.map (Entropy.regionTensorCoordinates q
          (interval L p endR)).toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ w : Fin power → Fin N,
          S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
          Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
      ∀ delta, 0 ≤ delta → delta < 1 →
        ∀ S : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q)),
        Submodule.IsCloseTo delta (Submodule.prodExt S ({v // v ∉ interval L p endR} → Fin q))
          (T.map (Entropy.regionConfigurationSplit q
            (interval L p endR)).toLinearEquiv.toLinearMap) →
        Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
          (Submodule.prodExt (⨆ i, S.map (F i).toLinearMap)
            ({v // v ∉ interval L p endR} → Fin q))
          (T.map (Entropy.regionConfigurationSplit q
            (interval L p endR)).toLinearEquiv.toLinearMap) := by
  classical
  intro G
  rcases hfilter with ⟨heps1, htail, hcheb⟩
  rcases lt_or_ge (4 * ell) (endR - p) with hlong | hshort
  · obtain ⟨T, N, F, hNraw, hTG, hGT, hdimT, Kphys, Rop, hdec, hKT, hKTo, hlow, hhigh, hwords⟩ :=
      exists_independent_long_middle_actual_dg_filter_family m q ell t g (200 * tau) Delta
        hq2 hqm hell ht hg hg1 (by positivity) heps1 htail hcheb
        L p endR hpr hrL hlong Φ h0 h1 mu hmu hgapg
    rw [show (200 * tau) / 200 = tau by ring] at hTG hGT
    exact ⟨T, N, F, hDEq ▸ hNraw, by with_reducible exact hdimT, hTG, hGT,
      fun power S delta hS hdelta1 ↦ hDEq ▸ hwords power S delta hS hdelta1,
      isCloseTo_prodExt_iSup_map_of_tensor_decomposition_sharp (interval L p endR) hDelta0
        T F Rop Kphys hdec rfl hKT hKTo hlow hhigh⟩
  have hK : q ^ (2 * (interval L p endR).card) ≤ D := by
    have hcard : (interval L p endR).card ≤ endR - p := ManyBody.card_interval_le _ _
    have hsq : 1 ≤ ell ^ 2 := Nat.one_le_pow _ _ hell
    have hbase : q ≤ m * ell ^ 2 := hqm.trans (Nat.le_mul_of_pos_right m hsq)
    rw [hDEq, ← pow_mul]
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right ((by omega : 0 < q).trans_le hbase) (by omega))
  have hGG : Submodule.IsCloseTo tau G G := Submodule.isCloseTo_of_le htau0.le le_rfl
  obtain ⟨F, hF⟩ := ALVV.exists_matrixUnit_target_word_family hpr hrL hK hDelta0 G
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  with_reducible exact ⟨G, D, F, le_rfl, rfl, hGG, hGG, hF⟩

private theorem physical_dg_sampleOnce_fixed_child_failure
    {L q m ell D rG s k Dref : ℕ} {g beta a tau t Delta xiMax : ℝ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu : ℝ) (hmu : mu ∈ spectrum ℝ Φ.hamiltonian)
    (hgapg : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = mu ∨ mu + g ≤ z)
    (hq2 : 2 ≤ q) (hqm : q ≤ m) (hell : 1 ≤ ell) (ht : 21 ≤ t) (hg : 0 < g) (hg1 : g ≤ 1)
    (hfilter : (200 * tau ≤ 1) ∧
      ((288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ (200 * tau) * g / 1000000) ∧
      ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta)
    (hDEq : D = ((m * ell ^ 2) ^ (22 * ell)) ^ 2)
    (hscale : 2 ≤ D ∧ 1 ≤ rG ∧ 2 ≤ s ∧ 0 < beta ∧ beta ≤ 1 ∧
      s = Entropy.uniformMergeSampleSize D rG beta ∧ 1 ≤ k ∧ s ≤ D ^ k ∧
      D ^ k * s ≤ D * s ^ 2 ∧ 0 ≤ Delta ∧ (D : ℝ) ^ 6 * Delta ≤ 1 / 100000 ∧
      0 < a ∧ a ≤ 3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) ∧
      0 < tau ∧ tau ≤ 1 / 10000 ∧ 4 * tau ≤ a ^ 2 / 16384 ∧ 1 ≤ Dref ∧
      xiMax = a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    (hH : Φ.hamiltonian.IsHermitian) (Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (hUMPS : ∀ z ∈ Uref, IsOpenMPS L q Dref (fun x ↦ z x))
    (hrGeq : rG = Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu))
    (htargets : ∀ T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Submodule.IsCloseTo tau (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu) T →
      Submodule.IsCloseTo tau T (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu) →
      Submodule.IsCloseTo (4 * tau) T Uref ∧ Submodule.IsCloseTo (4 * tau) Uref T)
    (p endR : ℕ) (hpr : p ≤ endR) (hrL : endR ≤ L) :
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
      (F : Fin N → EuclideanSpace ℂ (interval L p endR → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L p endR → Fin q)),
      N ≤ D ∧ Module.finrank ℂ T = rG ∧
      Submodule.IsCloseTo tau T G ∧ Submodule.IsCloseTo tau G T ∧
      Submodule.IsCloseTo (4 * tau) T Uref ∧ Submodule.IsCloseTo (4 * tau) Uref T ∧
      (∀ (power : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q))) (delta : ℝ),
        Submodule.IsViable delta S (T.map (Entropy.regionTensorCoordinates q
          (interval L p endR)).toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ w : Fin power → Fin N,
          S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
          Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      ∀ (mid : ℕ) (hpm : p ≤ mid) (hmr : mid ≤ endR)
        (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p mid → Fin q)))
        (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L mid endR → Fin q))),
      Submodule.IsViable (3 / 200 : ℝ) S1 (G.map
        (Entropy.regionTensorCoordinates q (interval L p mid)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable (3 / 200 : ℝ) S2 (G.map
        (Entropy.regionTensorCoordinates q (interval L mid endR)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ D ^ k * s → Module.finrank ℂ S2 ≤ D ^ k * s →
      Matrix.rankUnitaryHaar (Fintype.card (interval L p endR → Fin q))
        {U | ¬ Submodule.IsViable (3 / 200 : ℝ)
          (canonicalSampleOnceIntervalParent L q p endR F k s xi
            (adjacentIntervalMerge L q p mid endR hpm hmr S1 S2) U)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap)} ≤
        ENNReal.ofReal beta := by
  classical
  intro G
  rcases hscale with ⟨hD2, hrG, hs2, hbeta, hbeta1, hsEq, hk1, hBk, hMle, hDelta0, hDelta,
    ha0, haLe, htau0, htauSmall, htauRef, hDref, hxiMaxEq⟩
  obtain ⟨T, N, F, hN, hdimT, hTG, hGT, hwords, hA⟩ :=
    exists_interval_target_word_family Φ h0 h1 mu hmu hgapg hq2 hqm hell ht hg hg1 hfilter
      hDEq hDelta0 htau0 hH p endR hpr hrL
  obtain ⟨hTU, hUT⟩ := htargets T hGT hTG
  have hdimT' : Module.finrank ℂ T = rG := by with_reducible exact hdimT.trans hrGeq.symm
  refine ⟨T, N, F, hN, hdimT', hTG, hGT, hTU, hUT, hwords, ?_⟩
  intro xi hxi hxiMax mid hpm hmr S1 S2 hS1 hS2 hd1 hd2
  let split := Entropy.regionConfigurationSplit q (interval L p endR)
  let e := (Fintype.equivFin (interval L p endR → Fin q)).symm
  let W := adjacentIntervalMerge L q p mid endR hpm hmr S1 S2
  let P := ((Matrix.toEuclideanCLM (n := interval L p endR → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  obtain ⟨hPrank, hPrange⟩ := map_range_projectionMatrix_reindex_interval e W
  have hWclose : Submodule.IsCloseTo (1 / 4)
      (Submodule.prodExt ((Matrix.toEuclideanLin P).range.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap)
        ({v // v ∉ interval L p endR} → Fin q))
      (T.map split.toLinearEquiv.toLinearMap) := by
    rw [hPrange]
    have hWG := (Entropy.isCloseTo_prodExt_region_iff_isViable (interval L p endR) W G).mpr
      (isViable_adjacentIntervalMerge hpm hmr G S1 S2 hS1 hS2)
    exact (hWG.trans ((Submodule.isCloseTo_map_iff split).mpr hGT) (by norm_num)).of_le
      (by linarith only [htauSmall])
  have hepsRef : 4 * tau ≤ (3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384 :=
    htauRef.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0.le haLe 2) (by norm_num))
  have hbudget : xi * Real.sqrt (((endR - p - 1 : ℕ) : ℝ) * ((Dref ^ 2 : ℕ) : ℝ)) ≤
      3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) / 256 := by
    have hDref0 : (0 : ℝ) < Dref := by exact_mod_cast (Nat.zero_lt_one.trans_le hDref)
    have hsqPos : 0 < Real.sqrt ((L : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hroot : Real.sqrt (((endR - p - 1 : ℕ) : ℝ) * ((Dref ^ 2 : ℕ) : ℝ)) ≤
        (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
      rw [Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hDref0.le, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast (show endR - p - 1 ≤ L + 1 by omega))) hDref0.le
    exact (mul_le_mul hxiMax hroot (Real.sqrt_nonneg _) (hxi.le.trans hxiMax)).trans
      ((show xiMax * ((Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) = a / 256 by
        rw [hxiMaxEq]; field_simp [hDref0.ne', hsqPos.ne']).trans_le
        (div_le_div_of_nonneg_right haLe (by norm_num)))
  have hP : P.rank ≤ (D ^ k * s) ^ 2 := by
    rw [hPrank, sq]
    exact (finrank_adjacentIntervalMerge_le hpm hmr S1 S2).trans (Nat.mul_le_mul hd1 hd2)
  have hPpoly : P.rank ≤ D ^ 12 * s ^ 6 :=
    hP.trans ((Nat.pow_le_pow_left hMle 2).trans
      ((show (D * s ^ 2) ^ 2 = D ^ 2 * s ^ 4 by ring).trans_le
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
          (Nat.pow_le_pow_right (by omega) (by decide)))))
  have hprob := (Entropy.rankUnitaryHaar_not_isCloseTo_canonicalSampleOnceInterleavedTrim_uniform_le
    (n := fun _ : interval L p endR ↦ q) e F (by simpa only [Fintype.card_fin] using hN)
    hD2 hk1 hDelta0 hDelta hA (intervalTrimCut L p endR) (intervalTrimCut_mono L p endR)
    hxi (by positivity) ((Submodule.isCloseTo_map_iff split).mpr hTU)
    ((Submodule.isCloseTo_map_iff split).mpr hUT)
    (fun t ht j hj ↦ schmidtRank_cutEnvVector_interval_reference_le hDref hUMPS p endR ht j hj)
    (((Submodule.isCloseTo_map_iff split).mpr hTG).of_le (by linarith only [htauSmall]))
    P hWclose hD2 hrG hbeta hbeta1 hsEq hBk hepsRef hbudget
    (by rw [LinearEquiv.finrank_map_eq, hdimT, hrGeq]) hP hPpoly).2.2
  refine (measure_mono ?_).trans hprob
  intro U hbad hGood
  exact hbad ((Entropy.isCloseTo_prodExt_region_iff_isViable (interval L p endR) _ G).mp hGood.2)

/-- **Multi-level physical sample-once interleaved `D s²` merge tree retaining clipped targets and
ordered-word viability certificates.** Same construction as
`exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le`, also exposing on every
interval `J` of more than `width` sites its clipped target `T J` (mutually `tau`-close to `G`,
mutually `4 * tau`-close to `Uref`) and the ordered-word viability certificate of `F J` at error
`Delta = (1 / 200000) / D ^ 6`. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`,
lines 1664–1673, Figure `fig:algo1`, line 1631, and Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le_with_words :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
      (mu nu gamma : ℝ), 0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 6
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ (s : ℝ) ≤ 4097 * (rG : ℝ) * (Real.log (D : ℝ) + w) ∧
      1 ≤ k ∧ M ≤ D * s ^ 2 ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      Real.log (D : ℝ) ≤ 44 * (C + 1) * (14 + 2 * Real.log (C + 1)) *
        (v ^ 7 / g + Real.sqrt w * v ^ 4 / Real.sqrt g)) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Bref : ℕ, 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤
      Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)), Module.finrank ℂ Uref = rG ∧
      (∀ z ∈ Uref, IsOpenMPS L q (rG ^ 2 * Bref) (fun x ↦ z x)) ∧
    let xiMax := a / (256 * ((rG ^ 2 * Bref : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (width : ℕ) (hwidth : 1 ≤ width), width ≤ 4 * ell →
      ∃ (T : LongIntervalIndex L width → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
        (N : LongIntervalIndex L width → ℕ)
        (F : ∀ J : LongIntervalIndex L width,
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      (∀ J, Module.finrank ℂ (T J) = rG ∧
        Submodule.IsCloseTo tau (T J) G ∧ Submodule.IsCloseTo tau G (T J) ∧
        Submodule.IsCloseTo (4 * tau) (T J) Uref ∧ Submodule.IsCloseTo (4 * tau) Uref (T J) ∧
        ∀ (power : ℕ)
          (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) (delta : ℝ),
          Submodule.IsViable delta S ((T J).map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ w : Fin power → Fin (N J),
            S.map ((List.ofFn (fun j ↦ F J (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
              ((T J).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good := by
  classical
  obtain ⟨Ctail, C, hCtail, hC, hparams⟩ :=
    Real.exists_interleaved_single_base_physical_scalar_parameters
  obtain ⟨Kref, hKref, hreference⟩ := exists_physical_dg_common_reference_for_clipped_targets
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap beta hbeta hbeta1
    G rG g m w v ell D s k M a tau Delta
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  have hq2 : 2 ≤ q := hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num); have hg1 : g ≤ 1 := min_le_right gamma 1
  obtain ⟨hell, _, hD4, hs2, hsUpper, hk1, hBk, _, hMle, ha, haSmall, haLe, htau, htauSmall,
    htauRef, _, heps1, ht21, htail, _, hDeltaLe, hlogD, hleafAll, hfilter⟩ :=
    hparams m rG g beta (Nat.le_max_right q 50) hrG hg hg1 hbeta hbeta1.le
  change 21 ≤ ell at hell; change 4 ≤ D at hD4; change 2 ≤ s at hs2
  change 1 ≤ k at hk1; change M ≤ D * s ^ 2 at hMle
  refine ⟨⟨hell, hD4, hs2, hsUpper, hk1, hMle, ha, haSmall, hlogD⟩, ?_⟩
  intro u bref
  obtain ⟨Bref, hBref, hlogBref, Uref, hdimUref, _, _, hUMPS, _, htargets⟩ :=
    hreference L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap a ha (haSmall.trans (by norm_num))
  with_reducible refine ⟨Bref, hBref, hlogBref, Uref, hdimUref, hUMPS, ?_⟩
  intro xiMax
  have hDref : 1 ≤ rG ^ 2 * Bref := by
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBref
  have hDref0 : (0 : ℝ) < (rG ^ 2 * Bref : ℕ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hDref)
  refine ⟨div_pos ha (mul_pos (mul_pos (by norm_num) hDref0) (Real.sqrt_pos.mpr
    (Nat.cast_add_one_pos L))), fun width hwidth hwidth4 ↦ ?_⟩
  have hgapg : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + g ≤ z := fun z hz ↦
    (hgap z hz).imp_right fun hge ↦ by dsimp only [g]; linarith only [min_le_left gamma 1, hge]
  have hfamilies := fun J : LongIntervalIndex L width ↦
    physical_dg_sampleOnce_fixed_child_failure (D := D) (s := s) (k := k) (Dref := rG ^ 2 * Bref)
      (a := a) (tau := tau) (t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau)))
      (Delta := Delta) (xiMax := xiMax)
      Φ h0 h1 mu hmu hgapg hq2 (Nat.le_max_left q 50) ((by decide : 1 ≤ 21).trans hell) ht21
      hg hg1 ⟨heps1, htail, hfilter⟩ rfl
      ⟨(by decide : 2 ≤ 4).trans hD4, hrG, hs2, hbeta, hbeta1.le, rfl, hk1, hBk, hMle,
        div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg D) 6), hDeltaLe, ha, haLe, htau,
        htauSmall, htauRef, hDref, rfl⟩
      hH Uref (by with_reducible exact hUMPS) (by with_reducible rfl)
      (by with_reducible exact htargets) J.val.1 J.val.2 J.property.1 J.property.2.1
  choose T N F hN hTdim hTG hGT hTU hUT hWords hFixed using hfamilies
  clear hparams hreference
  refine ⟨T, N, F, hN, fun J ↦ ⟨hTdim J, hTG J, hGT J, hTU J, hUT J, hWords J⟩, ?_⟩
  intro xi hxi hxiMax
  have hxi1 : xi ≤ 1 := by
    have hden : 1 ≤ 256 * ((rG ^ 2 * Bref : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hDref))
        (Real.one_le_sqrt.mpr (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))
    exact hxiMax.trans ((div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr
      (haSmall.trans ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans hden)))
  have hleaf : q ^ width ≤ M :=
    (Nat.pow_le_pow_right (by omega) hwidth4).trans <|
      (hleafAll q (Nat.le_max_left q 50)).1.trans (hleafAll q (Nat.le_max_left q 50)).2
  have hprofile := canonicalSampleOnceTree_profile hwidth ((by decide : 1 ≤ 2).trans hq2)
    hk1 N F hN hxi hxi1 hleaf
  refine ⟨hprofile, ?_⟩
  intro Good
  have hGood : MeasurableSet Good :=
    measurableSet_canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
  have hCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    have hroot := pi_independentIntervalTree_joint_failure_le
      (Ω := fun J ↦ Matrix.rankUnitaryProduct (Fintype.card (interval L J.1.val J.2.val → Fin q)))
      (fun J W v ↦ canonicalSampleOnceIntervalParent L q J.val.1 J.val.2 (F J) k s xi W v)
      (fun J W hW ↦ measurable_projectionMatrix_canonicalSampleOnceIntervalParent
        (F J) k s xi W hW) hwidth
      (fun J ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L J.1.val J.2.val → Fin q)))
      G (3 / 200) (by norm_num) (ENNReal.ofReal beta) 0 L (Nat.zero_le L) le_rfl (by
        intro p' r' hp'r' hr'L hlong seed mid hpm hmr J left right hleft hright
        exact hFixed J xi hxi hxiMax mid hpm hmr left right hleft hright
          (hprofile seed p' mid hpm (hmr.trans hr'L)).1 (hprofile seed mid r' hmr hr'L).1)
    simpa only [Good, canonicalSampleOnceTreeGood, Set.compl_ofPred, Nat.sub_zero,
      intervalSamplingMeasure, canonicalSampleOnceOperation] using hroot
  exact ⟨hGood, hCompl,
    ALVV.one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGood hCompl⟩

/-- **Multi-level physical sample-once interleaved `D s²` merge tree with `(L - 1) β` Borel failure
bound.** Specializes
`exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le_with_words` by hiding the
per-interval clipped targets and ordered-word certificates. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
      (mu nu gamma : ℝ), 0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ (s : ℝ) ≤ 4097 * (rG : ℝ) * (Real.log (D : ℝ) + w) ∧
      1 ≤ k ∧ M ≤ D * s ^ 2 ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      Real.log (D : ℝ) ≤ 44 * (C + 1) * (14 + 2 * Real.log (C + 1)) *
        (v ^ 7 / g + Real.sqrt w * v ^ 4 / Real.sqrt g)) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Bref : ℕ, 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤
      Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)), Module.finrank ℂ Uref = rG ∧
      (∀ z ∈ Uref, IsOpenMPS L q (rG ^ 2 * Bref) (fun x ↦ z x)) ∧
    let xiMax := a / (256 * ((rG ^ 2 * Bref : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (width : ℕ) (hwidth : 1 ≤ width), width ≤ 4 * ell →
      ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)), (∀ J, N J ≤ D) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good := by
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, htree⟩ :=
    exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le_with_words
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma _ _ hmu hnu hmunu hgap beta hbeta hbeta1
  obtain ⟨hSc, Bref, hBref, hlogBref, Uref, hdimUref, hUMPS, hxiMax, hwidths⟩ :=
    htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap beta hbeta hbeta1
  with_reducible refine ⟨hSc, Bref, hBref, hlogBref, Uref, hdimUref, hUMPS, hxiMax, ?_⟩
  intro width hwidth hwidth4
  obtain ⟨_, N, F, hN, _, hxiAll⟩ := hwidths width hwidth hwidth4
  with_reducible exact ⟨N, F, hN, hxiAll⟩

/-- **High-probability corollary at `beta = 1 / L ^ 2` (`L ≥ 2`).** Specializes
`exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le` to `beta = 1 / L ^ 2`,
giving strict overall success probability `> 1 - 1 / L` (in `ℝ≥0∞` and `Measure.real`).
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`, lines 1664–1673, and
Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_printed_node_tree_high_prob :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ), 2 ≤ L →
    ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
      (mu nu gamma : ℝ), 0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → let beta : ℝ := 1 / (L : ℝ) ^ 2
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ k ∧ M ≤ D * s ^ 2) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Bref : ℕ, 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤
      Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    let xiMax := a / (256 * ((rG ^ 2 * Bref : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (width : ℕ) (hwidth : 1 ≤ width), width ≤ 4 * ell →
      ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧ ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      MeasurableSet Good ∧ intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
        1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
        1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good := by
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, htree⟩ :=
    exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q hL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap beta
    G rG g m w v ell D s k M a tau
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hSc, Bref, hBref, hlogBref, _, _, _, hxiMax, hwidths⟩ :=
    htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap beta
      (by dsimp only [beta]; positivity)
      (by dsimp only [beta]; exact (div_lt_one (by positivity)).mpr (by nlinarith only [hLR]))
  with_reducible refine ⟨⟨hSc.1, hSc.2.1, hSc.2.2.1, hSc.2.2.2.2.1, hSc.2.2.2.2.2.1⟩,
    Bref, hBref, hlogBref, hxiMax, fun width hwidth hwidth4 ↦ ?_⟩
  obtain ⟨N, F, hN, hxiAll⟩ := by with_reducible exact hwidths width hwidth hwidth4
  with_reducible refine ⟨N, F, hN, ?_⟩
  intro xi hxi hxiMax'
  have hx := hxiAll xi hxi (by with_reducible exact hxiMax')
  let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
  have hGood : MeasurableSet Good := by with_reducible exact hx.2.1
  have hCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) := by
    with_reducible exact hx.2.2.1
  have hALVV :=
    ALVV.one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hGood hCompl
  with_reducible exact ⟨hx.1, hGood, hALVV.1, hALVV.2.2.1, hALVV.2.2.2⟩

end PhysicalSampleOnceTree

section PhysicalSampleOnceRitz

/-- **Per-sample Ritz ground-space extraction from the sample-once interleaved `D s²` tree.**
Constructs the physical families (`N J ≤ D`) before every `eta > 0` and all seeds. For every
`eta > 0`, chooses one common trimming radius `xi ∈ (0, xiMax]` serving both the sample-once
interleaved tree (`finrank ≤ M = D ^ k * s ≤ D * s ^ 2`) and literal final raw-filter-and-trim
refinement. On the Borel event `Good` (measure `≥ 1 - (L - 1) * beta`), every seed's root `S0`
refines to `S`, `W`, and `R = W.ritzSubspace _ rG` with `finrank S ≤ M`, `R ≤ W`,
`finrank R = rG`, mutual `eta / 2`-closeness to `G`, and every `z ∈ R` an open MPS of explicit
bond `1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2`. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1664–1673, and Theorem `t:alg1`, lines 1777–1817. -/
theorem exists_physical_dg_canonical_sampleOnce_printed_node_tree_ritz :
    ∃ Ctail C Ktree Kfinal : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Ktree ∧ 0 < Kfinal ∧
    ∀ (L q : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
      (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ), 0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) → ∀ beta : ℝ, 0 < beta → beta < 1 →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G; let g := min gamma 1; let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + Real.log (1 / beta)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := ((m * ell ^ 2) ^ (22 * ell)) ^ 2; let s := Entropy.uniformMergeSampleSize D rG beta
    let k := Nat.clog D s; let M := D ^ k * s
    let a := 3 / (32 * (D : ℝ) ^ 2 * (s : ℝ) ^ 3); let tau := a ^ 2 / 1048576
    (21 ≤ ell ∧ 4 ≤ D ∧ 2 ≤ s ∧ 1 ≤ k ∧ M ≤ D * s ^ 2) ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ Btree : ℕ, 1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log bref) ∧
    let Dref := rG ^ 2 * Btree; let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (width : ℕ) (hwidth : 1 ≤ width), width ≤ 4 * ell →
      ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Dtree := Dref * Nat.ceil (1 / a); let A := ‖H‖ - mu; let c := gamma / A
      let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
      ∀ eta : ℝ, 0 < eta → let rho := eta * gamma / (2 * A + eta * gamma)
      let n := Nat.ceil (4 / c * Real.log (1 / rho)) + 1; let epsilonFinal := c ^ 2 * rho / 32768
      let bfinal := 16 + Real.log (1 / g) +
        Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonFinal)
      ∃ Bfinal : ℕ, 1 ≤ Bfinal ∧ Real.log (Bfinal : ℝ) ≤
        Kfinal * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bfinal ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bfinal) ∧
      let b := rG ^ 2 * Bfinal; let Dcommon := max Dtree b
      let Nfinal := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rho))
      let xi := 1 / (1000 * ((Dcommon * Nfinal : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
      0 < xi ∧ xi ≤ xiMax ∧
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ M ∧ IsIntervalSpanWithRankBound L q p r M xi S) ∧
      let Good := canonicalSampleOnceTreeGood hwidth N F k s xi G (3 / 200)
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤ intervalSamplingMeasure L q Good ∧
      ∀ seed ∈ Good,
        let S0 := balancedIntervalSpace (canonicalSampleOnceOperation N F k s xi seed)
          width hwidth 0 L
        let W0 := nativeFullIntervalSpace L q S0
        Submodule.IsCloseTo (3 / 200 : ℝ) W0 G ∧
          (∀ z ∈ W0, IsOpenMPS L q
            (1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2) (fun x ↦ z x)) ∧
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) rG
          0 < n ∧ Submodule.IsCloseTo rho W G ∧ Module.finrank ℂ S ≤ M ∧
          R ≤ W ∧ Module.finrank ℂ R = rG ∧
          Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
          ∀ z ∈ R, IsOpenMPS L q
            (1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2) (fun x ↦ z x) := by
  classical
  obtain ⟨Ctail, C, Ktree, hCtail, hC, hKtree, htree⟩ :=
    exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le
  obtain ⟨Kfinal, hKfinal, hauto⟩ := exists_physical_dg_automatic_same_candidate_refinement
  refine ⟨Ctail, C, Ktree, Kfinal, hCtail, hC, hKtree, hKfinal, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap beta hbeta hbeta1
    G rG g m w v ell D s k M a tau
  with_reducible_and_instances
    obtain ⟨hSc, Btree, hBtree, hlogBtree, _, _, _, hxiMax, hwidths⟩ :=
      htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap beta hbeta hbeta1
  have hD4 : 4 ≤ D := by with_reducible exact hSc.2.1
  have ha : 0 < a := by with_reducible exact hSc.2.2.2.2.2.2.1
  with_reducible refine ⟨⟨hSc.1, hD4, hSc.2.2.1, hSc.2.2.2.2.1, hSc.2.2.2.2.2.1⟩,
    Btree, hBtree, hlogBtree, hxiMax, fun width hwidth hwidth4 ↦ ?_⟩
  obtain ⟨N, F, hN, hxiAll⟩ := by with_reducible exact hwidths width hwidth hwidth4
  with_reducible refine ⟨N, F, hN, ?_⟩
  intro Dtree A c Kraw eta heta rho n epsilonFinal bfinal
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  have hDref : 1 ≤ rG ^ 2 * Btree := by
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBtree
  have hNtree : 1 ≤ Nat.ceil (1 / a) := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr ha)
  have hDtree : 1 ≤ Dtree := by simpa only [Dtree, one_mul] using Nat.mul_le_mul hDref hNtree
  have hD1 : 1 ≤ D := (by decide : 1 ≤ 4).trans hD4
  refine (hauto L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap Dtree D hDtree hD1 eta
    heta).elim fun Bfinal hB ↦ ?_
  with_reducible refine ⟨Bfinal, hB.1, hB.2.1, ?_⟩
  intro b Dcommon Nfinal xi
  refine Exists.elim hB.2.2 fun U hU ↦ ?_
  have hxi : 0 < xi := by with_reducible exact hU.2.2.2.2.1
  have hxiCoarse : xi ≤ 1 / (1000 * (Dtree : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
    with_reducible exact hU.2.2.2.2.2.1
  have hterminal := hU.2.2.2.2.2.2.2
  have hxiTree : xi ≤ a / (256 * ((rG ^ 2 * Btree : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1)) :=
    hxiCoarse.trans (Real.interleaved_single_base_tree_radius_le hDref ha)
  have hx := hxiAll xi hxi (by with_reducible exact hxiTree)
  have hprofile := hx.1
  with_reducible refine ⟨hxi, hxiTree, hprofile, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  intro seed hseed S0 W0
  have hrootProfile := hprofile seed 0 L (Nat.zero_le L) le_rfl
  have hrootDim : Module.finrank ℂ S0 ≤ M := by with_reducible exact hrootProfile.1
  have hrootSpan : IsIntervalSpanWithRankBound L q 0 L M xi S0 := by
    with_reducible exact hrootProfile.2
  have hcloseRoot : Submodule.IsCloseTo (3 / 200 : ℝ) W0 G :=
    (isViable_fullInterval_iff_isCloseTo S0 G).mp hseed.1
  have hDN : 1 ≤ Dcommon * Nfinal := by
    have hNf : 1 ≤ Nfinal := by
      obtain ⟨_, hA, hc, hc1, _⟩ :=
        physical_dg_normalized_ground_filter_spec Φ h0 mu nu gamma hgamma hmu hnu hmunu hgap
      have hrho :=
        (Real.viable_refinement_error_parameters hgamma ((div_le_one hA).mp hc1) heta).2.2.1
      have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.zero_lt_one.trans_le hD1
      exact Nat.one_le_ceil_iff.mpr
        (div_pos (mul_pos (by norm_num) (pow_pos hD0 12)) (mul_pos hc hrho))
    simpa only [one_mul] using Nat.mul_le_mul (hDtree.trans (Nat.le_max_left Dtree b)) hNf
  have hrootMPS : ∀ z ∈ W0, IsOpenMPS L q
      (1000000 * (Dcommon * Nfinal) ^ 2 * (L + 1) * M ^ 2) (fun x ↦ z x) := fun z hz ↦
    isOpenMPS_of_mem_nativeFullIntervalSpace_of_trimming_rank_bound hDN hrootSpan hz
  with_reducible exact ⟨hcloseRoot, hrootMPS, hterminal M S0 hrootDim hcloseRoot⟩

end PhysicalSampleOnceRitz

end TNLean.MPS.AreaLaw
