/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalSections
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingChoices
import QICLean.Probability.Sampling.ViableSubspaceBootstrap

/-!
# True failure sections and joint failure bounds under independent interval laws

An actual fixed-child parent estimate bounds the corresponding guarded failure section of the same
balanced tree, both for a node-indexed family of global targets `T p r` (needed for the shrinking
windows of the low-density tree in ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878)
and for a single global target `G` (`T := fun _ _ ↦ G`, ALVV, Figure `fig:algo1`,
lines 1777–1817). The independent coordinate laws may contain repeated samples. Measurability and
shorter-child independence follow from the parent construction, while the fixed-child failure
estimate remains an explicit analytic hypothesis.

Main declarations:
* `TNLean.MPS.AreaLaw.measure_guarded_independentIntervalTree_update_le` and
  `TNLean.MPS.AreaLaw.ALVV.pi_independentIntervalTree_joint_failure_le_of_targets`: the
  fresh-coordinate guarded section bound, and the joint failure bound `(r - p - 1) β` for one
  target `T p r` per interval.
* `TNLean.MPS.AreaLaw.pi_independentIntervalTree_joint_failure_le`: the joint failure bound for
  one global target.
* `TNLean.MPS.AreaLaw.ALVV.one_sub_le_probMeasure_of_compl_le` and
  `TNLean.MPS.AreaLaw.ALVV.one_sub_inv_lt_probMeasure_of_inv_sq_compl_le`: complement-to-success
  high-probability conversions.

**Source comparison (composition along the tree):** in the maintainer's reading of the arXiv v2
text, §6.2, the proof of Theorem 6.1 (`t:alg1`) obtains its overall success probability by this
union bound over the merges, from a per-merge failure probability at most `1/n²`. Here the
per-parent bound `β` is arbitrary. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

@[expose] public section

section IndependentIntervalProbability

open ManyBody (interval)
open MeasureTheory
open scoped ENNReal

namespace TNLean.MPS.AreaLaw

variable {L q width : ℕ} {Ω : Fin (L + 1) × Fin (L + 1) → Type*} [∀ J, MeasurableSpace (Ω J)]
  (parent : IntervalParent L q width Ω) (hparent : HasMeasurableParent parent)
  (hwidth : 1 ≤ width) (μ : ∀ I, Measure (Ω I))

/-- The fixed-child estimate at a long interval: if the two midpoint children determined by `U`
satisfy `P`, the parent fails `P` on a set of its own coordinate of measure at most `β`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
abbrev FixedChildFailureLE
    (P : ∀ a b : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q)) → Prop)
    (beta : ℝ≥0∞) (J : LongIntervalIndex L width) (U : ∀ I, Ω I) : Prop :=
  let k := J.val.1 + (J.val.2 - J.val.1) / 2
  have hJ := J.property
  let left := balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.val.1 k
  let right := balancedIntervalSpace (independentIntervalOperation parent U) width hwidth k J.val.2
  P J.val.1 k left → P k J.val.2 right →
    μ (LongIntervalIndex.coordinate J) {v | ¬P J.val.1 J.val.2 (parent J
      (adjacentIntervalMerge L q J.val.1 k J.val.2 (by omega) (by omega) left right) v)} ≤ beta

include hparent

/-- The fresh-coordinate section of the guarded failure is bounded by the parent's fixed-child
failure. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
theorem measure_guarded_independentIntervalTree_update_le
    (P : ∀ a b : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q)) → Prop)
    (beta : ℝ≥0∞) (J : LongIntervalIndex L width) (U : ∀ I, Ω I)
    (hfixed : FixedChildFailureLE parent hwidth μ P beta J U) :
    μ (LongIntervalIndex.coordinate J)
      {v | Function.update U (LongIntervalIndex.coordinate J) v ∈
        guardedIntervalFailure (independentIntervalOperation parent) width hwidth P J.val} ≤
      beta := by
  obtain ⟨⟨p, r⟩, hpr, hrL, hlong⟩ := J
  dsimp only at hpr hrL hlong hfixed ⊢
  set k := p + (r - p) / 2 with hk
  have hleft := fun v ↦ independentIntervalTree_update_of_length_lt parent hparent hwidth p k
    (by omega) (by omega) U (LongIntervalIndex.coordinate ⟨(p, r), hpr, hrL, hlong⟩) v
    (by dsimp only [LongIntervalIndex.coordinate]; omega)
  have hright := fun v ↦ independentIntervalTree_update_of_length_lt parent hparent hwidth k r
    (by omega) hrL U (LongIntervalIndex.coordinate ⟨(p, r), hpr, hrL, hlong⟩) v
    (by dsimp only [LongIntervalIndex.coordinate]; omega)
  have hnode := independentIntervalTree_update_parent parent hparent hwidth p r hpr hrL hlong U
  by_cases hchildren :
      P p k (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth p k) ∧
      P k r (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth k r)
  · refine (measure_mono fun v hfailure ↦ ?_).trans (hfixed hchildren.1 hchildren.2)
    have h := hfailure.2.2
    rwa [hnode] at h
  · have hempty : {v | Function.update U (LongIntervalIndex.coordinate
          (⟨(p, r), hpr, hrL, hlong⟩ : LongIntervalIndex L width)) v ∈
        guardedIntervalFailure (independentIntervalOperation parent) width hwidth P (p, r)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hfailure ↦
        hchildren ⟨hleft v ▸ hfailure.1, hright v ▸ hfailure.2.1⟩
    rw [hempty, measure_empty]
    exact bot_le

variable [∀ I, IsProbabilityMeasure (μ I)]

/-- Fixed-child parent bounds imply the joint failure bound of the root and its internal
intervals, each measured against its own target. Auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, lines 1777–1817, under the marker of this module. -/
theorem ALVV.pi_independentIntervalTree_joint_failure_le_of_targets
    (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (delta : ℝ) (hdelta : 0 ≤ delta) (beta : ℝ≥0∞) (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (hfixed : ∀ J U, FixedChildFailureLE parent hwidth μ (intervalViability T delta) beta J U) :
    Measure.pi μ
      {U | ¬(intervalViability T delta p r
          (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth p r) ∧
        ∀ J ∈ balancedIntervalMergeList width hwidth p r, intervalViability T delta J.1 J.2
          (balancedIntervalSpace (independentIntervalOperation parent U) width hwidth J.1 J.2))} ≤
      ((r - p - 1 : ℕ) : ℝ≥0∞) * beta :=
  have hlong (J : {J : ℕ × ℕ // J ∈ balancedIntervalMergeList width hwidth p r}) :
      J.val.1 ≤ J.val.2 ∧ J.val.2 ≤ L ∧ width < J.val.2 - J.val.1 :=
    let h := bounds_of_mem_balancedIntervalMergeList width hwidth p r hpr J.property
    ⟨h.2.1, h.2.2.1.trans hrL, h.2.2.2⟩
  pi_balancedIntervalSpace_joint_failure_le μ _ width hwidth _
    (fun _ _ _ _ _ ↦ Submodule.isViable_top delta hdelta _) p r hpr hrL
    (fun J ↦ LongIntervalIndex.coordinate ⟨J.val, hlong J⟩) beta
    (fun J ↦ measurableSet_guardedIntervalFailure_independentIntervalTree parent hparent hwidth
      T delta J.val.1 J.val.2 (hlong J).1 (hlong J).2.1)
    (fun J U ↦ measure_guarded_independentIntervalTree_update_le parent hparent hwidth μ _ beta
      ⟨J.val, hlong J⟩ U (hfixed _ U))

/-- Fixed-child parent bounds imply the joint root and listed-descendant failure bound for one
global target. The fixed-child estimates and parent measurability remain explicit analytic
hypotheses. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817. -/
theorem pi_independentIntervalTree_joint_failure_le
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (delta : ℝ) (hdelta : 0 ≤ delta) (beta : ℝ≥0∞)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let operation := independentIntervalOperation parent
    let P := fun (a b : ℕ) (S : Submodule ℂ
      (EuclideanSpace ℂ (interval L a b → Fin q))) ↦
      Submodule.IsViable delta S
        (G.map (Entropy.regionTensorCoordinates q (interval L a b)).toLinearEquiv.toLinearMap)
    (∀ (a b : ℕ) (hab : a ≤ b) (hbL : b ≤ L) (hlong : width < b - a)
      (U : ∀ I, Ω I),
      let k := a + (b - a) / 2
      let hak : a ≤ k := by dsimp only [k]; omega
      let hkb : k ≤ b := by dsimp only [k]; omega
      let J : LongIntervalIndex L width := ⟨(a, b), hab, hbL, hlong⟩
      let left := balancedIntervalSpace (operation U) width hwidth a k
      let right := balancedIntervalSpace (operation U) width hwidth k b
      P a k left → P k b right →
        μ (LongIntervalIndex.coordinate J)
          {v | ¬P a b (parent J (adjacentIntervalMerge L q a k b hak hkb left right) v)} ≤ beta) →
    Measure.pi μ
      {U | ¬(P p r (balancedIntervalSpace (operation U) width hwidth p r) ∧
        ∀ J ∈ balancedIntervalMergeList width hwidth p r,
          P J.1 J.2 (balancedIntervalSpace (operation U) width hwidth J.1 J.2))} ≤
      ((r - p - 1 : ℕ) : ℝ≥0∞) * beta :=
  fun hfixed ↦ ALVV.pi_independentIntervalTree_joint_failure_le_of_targets
    parent hparent hwidth μ (fun _ _ ↦ G) delta hdelta beta p r hpr hrL
    fun J ↦ hfixed J.val.1 J.val.2 J.property.1 J.property.2.1 J.property.2.2

end TNLean.MPS.AreaLaw

end IndependentIntervalProbability

section HighProbabilityTreeBounds

open MeasureTheory
open scoped ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

/-- Passing from an upper bound on the complement of a measurable event under any probability
measure to a lower bound on the event itself. ALVV, arXiv:1602.08828v2, `t:alg2`,
lines 1869–1878. -/
theorem one_sub_le_probMeasure_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {p : ℝ≥0∞}
    (hcompl : μ Sᶜ ≤ p) : 1 - p ≤ μ S := by
  rw [MeasureTheory.prob_compl_eq_one_sub hS] at hcompl
  exact tsub_le_iff_right.mpr (by simpa [add_comm] using tsub_le_iff_right.mp hcompl)

/-- At the per-merge failure rate `β = 1 / L ^ (m + 1)` (`L ≥ 2`), `(L - 1) β < 1 / L ^ m`, so any
measurable event under a probability measure `μ` with complement measure at most `(L - 1) β`
has measure at least `1 - (L - 1) β` and strictly greater than `1 - 1 / L ^ m` (in `ℝ≥0∞` and
`Measure.real`). ALVV, arXiv:1602.08828v2, Theorem `t:alg1` and its footnote. -/
theorem one_sub_inv_pow_lt_probMeasure_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ} (hL : 2 ≤ L) (m : ℕ) {S : Set Ω}
    (hS : MeasurableSet S)
    (hcompl : μ Sᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ (m + 1))) :
    μ Sᶜ < ENNReal.ofReal (1 / (L : ℝ) ^ m) ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ (m + 1)) ≤ μ S ∧
      1 - ENNReal.ofReal (1 / (L : ℝ) ^ m) < μ S ∧
      1 - 1 / (L : ℝ) ^ m < μ.real S := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set p : ℝ := ((L - 1 : ℕ) : ℝ) * (1 / (L : ℝ) ^ (m + 1))
  set r : ℝ := 1 / (L : ℝ) ^ m
  have hp_lt : p < r := by
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ L)
    dsimp only [p, r]; rw [hLm1, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_pos hLpos m, pow_succ (L : ℝ) m, sub_mul (L : ℝ) 1 (L ^ m),
      mul_comm (L : ℝ) (L ^ m)]
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hprod :
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ (m + 1)) = ENNReal.ofReal p := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h1sub {t : ℝ} (ht : 0 ≤ t) :
      (1 : ℝ≥0∞) - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 ht]
  have hsucc_ge := one_sub_le_probMeasure_of_compl_le μ hS hcompl
  have hstrict : 1 - ENNReal.ofReal r < μ S := by
    refine lt_of_lt_of_le ?_ hsucc_ge; rw [hprod, h1sub (by positivity), h1sub (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hp_lt, hr1])).mpr (by linarith)
  have hlt := ENNReal.toReal_strict_mono (measure_ne_top μ S) hstrict
  rw [h1sub (by positivity), ENNReal.toReal_ofReal (by linarith only [hr1])] at hlt
  exact ⟨lt_of_le_of_lt hcompl
      (hprod ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hp_lt),
    hsucc_ge, hstrict, hlt⟩

/-- The case `β = 1 / L²` of `one_sub_inv_pow_lt_probMeasure_of_compl_le`: a complement of measure
at most `(L - 1) / L²` leaves measure strictly greater than `1 - 1 / L`. ALVV, arXiv:1602.08828v2,
§6.2, Theorems `t:alg1` and `t:alg2`. -/
theorem one_sub_inv_lt_probMeasure_of_inv_sq_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ} (hL : 2 ≤ L) {S : Set Ω}
    (hS : MeasurableSet S)
    (hcompl : μ Sᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2)) :
    μ Sᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤ μ S ∧
      1 - ENNReal.ofReal (1 / (L : ℝ)) < μ S ∧
      1 - 1 / (L : ℝ) < μ.real S := by
  simpa only [pow_one] using one_sub_inv_pow_lt_probMeasure_of_compl_le μ hL 1 hS hcompl

end TNLean.MPS.AreaLaw.ALVV

end HighProbabilityTreeBounds
