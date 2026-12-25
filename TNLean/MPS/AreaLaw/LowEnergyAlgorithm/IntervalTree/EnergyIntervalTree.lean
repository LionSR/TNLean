/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.BalancedIntervalFailureProbability
import QICLean.Probability.Measure.FiniteProductSectionProbability

/-!
# Merge trees that carry an energy estimate

In the algorithm of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1620–1645), a node of the
merge tree passes on two things: a space of vectors on its interval `I`, and an estimate of the
least energy of `I`. At a merge the sum of the estimates of the two halves is an input of
`Generate`; the operators found in this way produce both the new space, with the help of fresh
random choices, and the new estimate, without them.

Here the estimates are integers. An interval too short to be split has the full space and the
estimate `0`. At every other interval, with `W` the tensor product of the spaces of the two halves
and `e` the sum of their estimates, the new space is a given function of `e`, `W` and the random
choice of the interval, and the new estimate is a given function of `e` and `W`.

If both functions are Borel for each fixed `e`, the pair at every interval is Borel in the random
choices and depends only on those of intervals that are no longer. If, moreover, a property of the
pair passes from two halves to their union except with probability `β`, it holds at the root and
at all its merges except with probability `(n - 1) β`, where `n` is the number of sites.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.energyIntervalTree`: the pairs along the tree.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.pi_interval_events_joint_failure_le`: the union bound for events
  indexed by intervals.
* `TNLean.MPS.AreaLaw.ALVV.measurable_and_dependsOn_energyIntervalTree`
* `TNLean.MPS.AreaLaw.ALVV.pi_energyIntervalTree_joint_failure_le`
-/

@[expose] public section

open ManyBody (interval)
open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- **The union bound along a merge tree.** Let `Q a b` be events, one for each interval, that are
certain on short intervals. If at every merge of the tree with root `[p, r)` the event that both
halves succeed and the union fails is measurable and has probability at most `β` conditioned on the
other choices, then all events of the tree hold except with probability `(r - p - 1) β`. ALVV,
arXiv:1602.08828v2, proof of Theorem `t:alg1`, lines 1777–1817. -/
theorem pi_interval_events_joint_failure_le {L width : ℕ}
    {Ω : Fin (L + 1) × Fin (L + 1) → Type*} [∀ J, MeasurableSpace (Ω J)]
    (μ : ∀ J, Measure (Ω J)) [∀ J, IsProbabilityMeasure (μ J)] (hwidth : 1 ≤ width)
    (Q : ℕ → ℕ → Set (∀ J, Ω J))
    (hleaf : ∀ a b : ℕ, a ≤ b → b ≤ L → b - a ≤ width → Q a b = Set.univ)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (beta : ℝ≥0∞)
    (hQ : ∀ a b : ℕ, a ≤ b → b ≤ L → MeasurableSet (Q a b))
    (hsection : ∀ J : LongIntervalIndex L width, ∀ ω : ∀ I, Ω I,
      let k := J.val.1 + (J.val.2 - J.val.1) / 2
      μ J.coordinate {u | Function.update ω J.coordinate u ∈
        Q J.val.1 k ∩ (Q k J.val.2 ∩ (Q J.val.1 J.val.2)ᶜ)} ≤ beta) :
    Measure.pi μ {ω | ¬(ω ∈ Q p r ∧ ∀ J ∈ balancedIntervalMergeList width hwidth p r,
      ω ∈ Q J.1 J.2)} ≤ ((r - p - 1 : ℕ) : ℝ≥0∞) * beta := by
  classical
  let E : ℕ × ℕ → Set (∀ J, Ω J) := fun J ↦
    let k := J.1 + (J.2 - J.1) / 2
    Q J.1 k ∩ (Q k J.2 ∩ (Q J.1 J.2)ᶜ)
  have hsub : {ω | ¬(ω ∈ Q p r ∧ ∀ J ∈ balancedIntervalMergeList width hwidth p r,
      ω ∈ Q J.1 J.2)} ⊆ ⋃ J ∈ balancedIntervalMergeList width hwidth p r, E J := by
    intro ω hω
    obtain ⟨J, hJ, hfail⟩ := Set.mem_iUnion₂.mp
      (joint_failure_subset_iUnion_guardedIntervalFailure (L := L) (q := 1)
        (fun _ : Unit ↦ fun _ _ _ _ _ _ _ ↦ ⊤) width hwidth (fun a b _ ↦ ω ∈ Q a b)
        (fun a b hab hbL h ↦ by rw [hleaf a b hab hbL h]; trivial) p r hpr hrL
        (show () ∈ _ from hω))
    exact Set.mem_iUnion₂.mpr ⟨J, hJ, hfail⟩
  let toIndex (J : {J : ℕ × ℕ // J ∈ balancedIntervalMergeList width hwidth p r}) :
      LongIntervalIndex L width :=
    let hb := bounds_of_mem_balancedIntervalMergeList width hwidth p r hpr J.property
    ⟨J.val, hb.2.1, hb.2.2.1.trans hrL, hb.2.2.2⟩
  have hbound := Measure.pi_biUnion_list_le_of_update_sections μ
    (balancedIntervalMergeList width hwidth p r).attach (fun J ↦ (toIndex J).coordinate)
    (fun J ↦ E J.val) beta
    (fun J _ ↦ by
      obtain ⟨h1, h2, -⟩ := (toIndex J).property
      change J.val.1 ≤ J.val.2 at h1
      change J.val.2 ≤ L at h2
      exact (hQ _ _ (by omega) (by omega)).inter
        ((hQ _ _ (by omega) h2).inter (hQ _ _ h1 h2).compl))
    (fun J _ ω ↦ hsection (toIndex J) ω)
  have hlisted : Measure.pi μ (⋃ J ∈ balancedIntervalMergeList width hwidth p r, E J) ≤
      ((balancedIntervalMergeList width hwidth p r).length : ℝ≥0∞) * beta := by
    simpa only [List.mem_attach, Set.iUnion_true, Set.iUnion_subtype, List.length_attach]
      using hbound
  exact ((measure_mono hsub).trans hlisted).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast length_balancedIntervalMergeList_le width hwidth p r) zero_le)

/-- A countable family of measurable functions may be indexed by a measurable integer. -/
private theorem measurable_int_family {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℤ → α → β} (hf : ∀ i, Measurable (f i)) {e : α → ℤ} (he : Measurable e) :
    Measurable fun a ↦ f (e a) a :=
  (measurable_from_prod_countable_right (f := fun x : ℤ × α ↦ f x.1 x.2) hf).comp
    (he.prodMk measurable_id)

section Tree

variable {L q width : ℕ} {Ω : Fin (L + 1) × Fin (L + 1) → Type*}

/-- The space and the energy estimate of an interval `[p, r)` in the merge tree. An interval of at
most `width` sites has the full space and the estimate `0`. Otherwise let `W` be the tensor product
of the spaces of the two halves and `e` the sum of their estimates; the space is `space e W u`,
where `u` is the random choice of the interval, and the estimate is `energy e W`. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1620–1645. -/
noncomputable def energyIntervalTree (hwidth : 1 ≤ width)
    (space : ∀ J : LongIntervalIndex L width, ℤ →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → Ω J.coordinate →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (energy : ∀ J : LongIntervalIndex L width, ℤ →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → ℤ)
    (U : ∀ I, Ω I) (p r : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) × ℤ :=
  if h : p ≤ r ∧ r ≤ L ∧ width < r - p then
    let k := p + (r - p) / 2
    let left := energyIntervalTree hwidth space energy U p k
    let right := energyIntervalTree hwidth space energy U k r
    let W := adjacentIntervalMerge L q p k r (by omega) (by omega) left.1 right.1
    let J : LongIntervalIndex L width := ⟨(p, r), h⟩
    (space J (left.2 + right.2) W (U J.coordinate), energy J (left.2 + right.2) W)
  else (⊤, 0)
termination_by r - p
decreasing_by all_goals omega

variable (hwidth : 1 ≤ width)
  (space : ∀ J : LongIntervalIndex L width, ℤ →
    Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → Ω J.coordinate →
    Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
  (energy : ∀ J : LongIntervalIndex L width, ℤ →
    Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → ℤ)

/-- A short interval has the full space and the estimate `0`. -/
theorem energyIntervalTree_of_short (U : ∀ I, Ω I) {p r : ℕ} (h : r - p ≤ width) :
    energyIntervalTree hwidth space energy U p r = (⊤, 0) := by
  rw [energyIntervalTree, dite_eq_right (by omega)]

/-- The recursion at a merge. -/
theorem energyIntervalTree_of_long (U : ∀ I, Ω I) (J : LongIntervalIndex L width) :
    let k := J.val.1 + (J.val.2 - J.val.1) / 2
    let left := energyIntervalTree hwidth space energy U J.val.1 k
    let right := energyIntervalTree hwidth space energy U k J.val.2
    let W := adjacentIntervalMerge L q J.val.1 k J.val.2 (by omega)
      (by have := J.property; omega) left.1 right.1
    energyIntervalTree hwidth space energy U J.val.1 J.val.2 =
      (space J (left.2 + right.2) W (U J.coordinate), energy J (left.2 + right.2) W) := by
  intro k left right W
  rw [energyIntervalTree, dite_eq_left J.property]

/-- A property of the pairs that holds at short intervals and passes from two halves to their
union holds throughout the tree. -/
theorem energyIntervalTree_induction (U : ∀ I, Ω I)
    (P : ∀ p r : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) → ℤ → Prop)
    (hleaf : ∀ p r : ℕ, p ≤ r → r ≤ L → r - p ≤ width → P p r ⊤ 0)
    (hnode : ∀ J : LongIntervalIndex L width,
      let k := J.val.1 + (J.val.2 - J.val.1) / 2
      let left := energyIntervalTree hwidth space energy U J.val.1 k
      let right := energyIntervalTree hwidth space energy U k J.val.2
      let W := adjacentIntervalMerge L q J.val.1 k J.val.2 (by omega)
        (by have := J.property; omega) left.1 right.1
      P J.val.1 k left.1 left.2 → P k J.val.2 right.1 right.2 →
      P J.val.1 J.val.2 (space J (left.2 + right.2) W (U J.coordinate))
        (energy J (left.2 + right.2) W))
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    P p r (energyIntervalTree hwidth space energy U p r).1
      (energyIntervalTree hwidth space energy U p r).2 := by
  suffices ∀ n p r : ℕ, r - p = n → p ≤ r → r ≤ L →
      P p r (energyIntervalTree hwidth space energy U p r).1
        (energyIntervalTree hwidth space energy U p r).2 from this (r - p) p r rfl hpr hrL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hlen hpr hrL
    by_cases hshort : r - p ≤ width
    · rw [energyIntervalTree_of_short hwidth space energy U hshort]
      exact hleaf p r hpr hrL hshort
    · have h := hnode ⟨(p, r), hpr, hrL, by omega⟩
        (ih _ (by dsimp only; omega) p _ rfl (by dsimp only; omega) (by dsimp only; omega))
        (ih _ (by dsimp only; omega) _ r rfl (by dsimp only; omega) hrL)
      have heq := energyIntervalTree_of_long hwidth space energy U ⟨(p, r), hpr, hrL, by omega⟩
      dsimp only at h heq
      rw [heq]
      exact h

variable [∀ J, MeasurableSpace (Ω J)]
  (hspace : ∀ (J : LongIntervalIndex L width) (e : ℤ)
    (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))),
    Measurable (fun U ↦ (Matrix.toEuclideanCLM
      (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection) →
    Measurable (fun x : (∀ I, Ω I) × Ω J.coordinate ↦
      (Matrix.toEuclideanCLM (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm
        (space J e (W x.1) x.2).starProjection))
  (henergy : ∀ (J : LongIntervalIndex L width) (e : ℤ)
    (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))),
    Measurable (fun U ↦ (Matrix.toEuclideanCLM
      (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection) →
    Measurable (fun U ↦ energy J e (W U)))

include hspace henergy

/-- The two outputs of a merge are Borel if its two inputs are. -/
private theorem measurable_energyIntervalTree_node (J : LongIntervalIndex L width)
    (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hW : Measurable (fun U ↦ (Matrix.toEuclideanCLM
      (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection))
    {e : (∀ I, Ω I) → ℤ} (he : Measurable e) :
    Measurable (fun U ↦ (Matrix.toEuclideanCLM
      (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm
        (space J (e U) (W U) (U J.coordinate)).starProjection) ∧
    Measurable (fun U ↦ energy J (e U) (W U)) := by
  have hpair : Measurable fun U : ∀ I, Ω I ↦ (U, U J.coordinate) :=
    measurable_id.prodMk (measurable_pi_apply J.coordinate)
  have h1 (i : ℤ) := (hspace J i W hW).comp hpair
  have h2 (i : ℤ) := henergy J i W hW
  exact ⟨measurable_int_family h1 he, measurable_int_family h2 he⟩

/-- The projection onto the space of an interval and its energy estimate are Borel functions of
the random choices, and depend only on the choices of intervals that are no longer. Supporting
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1620–1645. -/
theorem measurable_and_dependsOn_energyIntervalTree (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let T := fun U ↦ energyIntervalTree hwidth space energy U p r
    Measurable (fun U ↦ (Matrix.toEuclideanCLM
      (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (T U).1.starProjection) ∧
    Measurable (fun U ↦ (T U).2) ∧
    DependsOn T {J : Fin (L + 1) × Fin (L + 1) | J.2.val - J.1.val ≤ r - p} := by
  classical
  let T := fun (p r : ℕ) (U : ∀ I, Ω I) ↦ energyIntervalTree hwidth space energy U p r
  suffices ∀ n p r : ℕ, r - p = n → p ≤ r → r ≤ L →
      Measurable (fun U ↦ (Matrix.toEuclideanCLM
        (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (T p r U).1.starProjection) ∧
      Measurable (fun U ↦ (T p r U).2) ∧
      DependsOn (T p r) {J : Fin (L + 1) × Fin (L + 1) | J.2.val - J.1.val ≤ r - p} from
    this (r - p) p r rfl hpr hrL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hlen hpr hrL
    by_cases hshort : r - p ≤ width
    · have hT : T p r = fun _ ↦ (⊤, 0) :=
        funext fun U ↦ energyIntervalTree_of_short hwidth space energy U hshort
      rw [hT]
      exact ⟨measurable_const, measurable_const, fun _ _ _ ↦ rfl⟩
    · let J : LongIntervalIndex L width := ⟨(p, r), hpr, hrL, by omega⟩
      let k := p + (r - p) / 2
      have hpk : p ≤ k := by omega
      have hkr : k ≤ r := by omega
      obtain ⟨hleft, hleftE, hleft_dep⟩ := ih (k - p) (by omega) p k rfl hpk (hkr.trans hrL)
      obtain ⟨hright, hrightE, hright_dep⟩ := ih (r - k) (by omega) k r rfl hkr hrL
      let W := fun U ↦ adjacentIntervalMerge L q p k r hpk hkr (T p k U).1 (T k r U).1
      let e := fun U ↦ (T p k U).2 + (T k r U).2
      have hW := measurable_projectionMatrix_adjacentIntervalMerge hpk hkr
        (fun U ↦ (T p k U).1) (fun U ↦ (T k r U).1) hleft hright
      have he : Measurable e := hleftE.add hrightE
      have hvalue (U : ∀ I, Ω I) :
          T p r U = (space J (e U) (W U) (U J.coordinate), energy J (e U) (W U)) :=
        energyIntervalTree_of_long hwidth space energy U J
      refine ⟨?_, ?_, ?_⟩
      · rw [show (fun U ↦ (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
          (T p r U).1.starProjection) = _ from funext fun U ↦ by rw [hvalue U]]
        exact (measurable_energyIntervalTree_node space energy hspace henergy J W hW he).1
      · rw [show (fun U ↦ (T p r U).2) = _ from funext fun U ↦ by rw [hvalue U]]
        exact (measurable_energyIntervalTree_node space energy hspace henergy J W hW he).2
      · intro U V hcoords
        have h1 : T p k U = T p k V := hleft_dep fun I hI ↦
          hcoords I (hI.trans (by omega : k - p ≤ r - p))
        have h2 : T k r U = T k r V := hright_dep fun I hI ↦
          hcoords I (hI.trans (by omega : r - k ≤ r - p))
        have h3 : U J.coordinate = V J.coordinate := hcoords J.coordinate (le_refl (r - p))
        rw [hvalue U, hvalue V]
        simp only [W, e, h1, h2, h3]

/-- **Success of a merge tree that carries energy estimates.** Let `P` be a property of a space
and an estimate on an interval that is Borel for each value of the estimate and holds for the full
space and the estimate `0` on short intervals. Suppose that whenever the pairs of both halves of an
interval have it, the pair of the interval fails it with probability at most `β` over the choice of
that interval. Then the root `[p, r)` and all its merges have it except with probability
`(r - p - 1) β`. ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, lines 1777–1817. -/
theorem pi_energyIntervalTree_joint_failure_le
    (μ : ∀ I, Measure (Ω I)) [∀ I, IsProbabilityMeasure (μ I)]
    (P : ∀ p r : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) → ℤ → Prop)
    (hP : ∀ (a b : ℕ) (e : ℤ)
      (S : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L a b → Fin q))),
      Measurable (fun U ↦ (Matrix.toEuclideanCLM
        (n := interval L a b → Fin q) (𝕜 := ℂ)).symm (S U).starProjection) →
      MeasurableSet {U | P a b (S U) e})
    (hleaf : ∀ a b : ℕ, a ≤ b → b ≤ L → b - a ≤ width → P a b ⊤ 0) (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width) (U : ∀ I, Ω I),
      let k := J.val.1 + (J.val.2 - J.val.1) / 2
      let left := energyIntervalTree hwidth space energy U J.val.1 k
      let right := energyIntervalTree hwidth space energy U k J.val.2
      let W := adjacentIntervalMerge L q J.val.1 k J.val.2 (by omega)
        (by have := J.property; omega) left.1 right.1
      P J.val.1 k left.1 left.2 → P k J.val.2 right.1 right.2 →
      μ J.coordinate {v | ¬P J.val.1 J.val.2 (space J (left.2 + right.2) W v)
        (energy J (left.2 + right.2) W)} ≤ beta)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    let T := fun U ↦ energyIntervalTree hwidth space energy U
    let Good := {U | P p r (T U p r).1 (T U p r).2 ∧
      ∀ J ∈ balancedIntervalMergeList width hwidth p r, P J.1 J.2 (T U J.1 J.2).1 (T U J.1 J.2).2}
    MeasurableSet Good ∧ Measure.pi μ Goodᶜ ≤ ((r - p - 1 : ℕ) : ℝ≥0∞) * beta := by
  classical
  intro T Good
  let Q : ℕ → ℕ → Set (∀ I, Ω I) := fun a b ↦ {U | P a b (T U a b).1 (T U a b).2}
  have hQ (a b : ℕ) (hab : a ≤ b) (hbL : b ≤ L) : MeasurableSet (Q a b) := by
    obtain ⟨hS, hE, -⟩ := measurable_and_dependsOn_energyIntervalTree hwidth space energy
      hspace henergy a b hab hbL
    have hset : Q a b = ⋃ e : ℤ, {U | (T U a b).2 = e} ∩ {U | P a b (T U a b).1 e} := by
      ext U; simp [Q]
    rw [hset]
    exact MeasurableSet.iUnion fun e ↦
      (hE (measurableSet_singleton e)).inter (hP a b e _ hS)
  refine ⟨?_, pi_interval_events_joint_failure_le μ hwidth Q (fun a b hab hbL h ↦ ?_) p r hpr hrL
    beta hQ fun J U ↦ ?_⟩
  · have hset : Good = Q p r ∩
        ⋂ J ∈ (balancedIntervalMergeList width hwidth p r).toFinset, Q J.1 J.2 := by
      ext U; simp [Good, Q]
    rw [hset]
    refine (hQ p r hpr hrL).inter (Finset.measurableSet_biInter _ fun J hJ ↦ ?_)
    obtain ⟨-, h1, h2, -⟩ :=
      bounds_of_mem_balancedIntervalMergeList width hwidth p r hpr (List.mem_toFinset.mp hJ)
    exact hQ J.1 J.2 h1 (h2.trans hrL)
  · refine Set.eq_univ_of_forall fun U ↦ ?_
    change P a b (energyIntervalTree hwidth space energy U a b).1
      (energyIntervalTree hwidth space energy U a b).2
    rw [energyIntervalTree_of_short hwidth space energy U h]
    exact hleaf a b hab hbL h
  · obtain ⟨⟨a, b⟩, hab, hbL, hlong⟩ := J
    dsimp only at hab hbL hlong
    set J : LongIntervalIndex L width := ⟨(a, b), hab, hbL, hlong⟩ with hJ
    let k := a + (b - a) / 2
    have hchild (c d : ℕ) (hcd : c ≤ d) (hdL : d ≤ L) (hlt : d - c < b - a)
        (v : Ω J.coordinate) : T (Function.update U J.coordinate v) c d = T U c d :=
      (measurable_and_dependsOn_energyIntervalTree hwidth space energy hspace henergy c d hcd
        hdL).2.2 fun I hI ↦ Function.update_of_ne (fun h ↦ by
          subst h
          exact absurd (show b - a ≤ d - c from hI) (by omega)) v U
    have h1 := hchild a k (by omega) (by omega) (by omega)
    have h2 := hchild k b (by omega) hbL (by omega)
    have h3 (v : Ω J.coordinate) : T (Function.update U J.coordinate v) a b = _ :=
      energyIntervalTree_of_long hwidth space energy (Function.update U J.coordinate v) J
    by_cases hc : U ∈ Q a k ∧ U ∈ Q k b
    · refine (measure_mono fun v hv ↦ ?_).trans (hnode J U hc.1 hc.2)
      have hv3 := hv.2.2
      change ¬P a b (T _ a b).1 (T _ a b).2 at hv3
      rw [h3 v] at hv3
      dsimp only at hv3
      change ¬P a b (space J ((T _ a k).2 + (T _ k b).2)
        (adjacentIntervalMerge L q a k b _ _ (T _ a k).1 (T _ k b).1) _)
        (energy J ((T _ a k).2 + (T _ k b).2)
          (adjacentIntervalMerge L q a k b _ _ (T _ a k).1 (T _ k b).1)) at hv3
      rw [h1 v, h2 v, Function.update_self] at hv3
      exact hv3
    · refine le_of_eq_of_le (measure_mono_null (fun v hv ↦ hc ⟨?_, ?_⟩) measure_empty) zero_le
      · have := hv.1
        change P a k (T _ a k).1 (T _ a k).2 at this
        rwa [h1 v] at this
      · have := hv.2.1
        change P k b (T _ k b).1 (T _ k b).2 at this
        rwa [h2 v] at this

end Tree

end TNLean.MPS.AreaLaw.ALVV
