/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Collar.Defs
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualEntropySampling
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualEnergyTerms
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.SubsystemDimension
import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualRoundSplits
import QICLean.ManyBody.Replica.BandMetric.SplitEntropy
import TNLean.PEPS.AreaLaw.Scanner.Rounds.TransportDimension
import TNLean.PEPS.AreaLaw.Scanner.Rounds.SupportCompatibility

/-!
# Leaf Hölder accounting and actual charge energy from the literal entropy defect

At a scan round the energy estimate of Proposition 7.4 is bounded leaf by leaf: old good
leaves by Hölder's inequality against the charge defect, old bad leaves by the classical
bad-old-history mass, and new leaves by their total weight `p`. Applying this single-round
accounting to the actual charge trees and their Fourier--coherent leaf measures bounds
`actualChargeData.energyError` by `actualChargeEntropyDefect` and the bad-old mass.

`actualCharge_energyError_le_planeDomainGraph` assumes the numerical margin
`4 * (D + 2 * r₀) ≤ m`, an explicit form of the source's requirement `r₀ ≪ D ≪ m`
(`08-scanner.tex`, lines 51–52); it is used only for the labelled split count.

## Main results

* `TNLean.PEPS.AreaLaw.Scan.integral_rpow_le_of_holder`: Hölder for `η^{1/8}` against a finite
  measure.
* `TNLean.PEPS.AreaLaw.Scan.ScanRound.goodOld_le_capacity`,
  `TNLean.PEPS.AreaLaw.Scan.ScanRound.energySum_le_of_leaf_bounds`: the single-round leaf
  accounting from finite leaf bounds, with capacities allowed to vanish.
* `TNLean.PEPS.AreaLaw.Scan.CollarScan.actualCharge_energyError_le_planeDomainGraph`: the
  actual charge energy error bound from the literal entropy defect and bad-old mass.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  section file `08-scanner.tex`, lines 416–440 and 492–528.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

namespace TNLean.PEPS.AreaLaw.Scan

open MeasureTheory Set

/-- Hölder's inequality for the eighth root against a finite measure:
`∫ η^{1/8} dν ≤ ν(univ)^{7/8} (∫ η dν)^{1/8}` for bounded measurable `η ≥ 0`
(lines 497–501). -/
theorem integral_rpow_le_of_holder {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {η : Ω → ℝ} (hη : Measurable η) (hη0 : ∀ x, 0 ≤ η x) {B : ℝ}
    (hηB : ∀ x, η x ≤ B) :
    ∫ x, η x ^ (1 / 8 : ℝ) ∂ν ≤ ν.real univ ^ (7 / 8 : ℝ) * (∫ x, η x ∂ν) ^ (1 / 8 : ℝ) := by
  have hpq : (8 / 7 : ℝ).HolderConjugate 8 := by
    rw [Real.holderConjugate_iff]; exact ⟨by norm_num, by norm_num⟩
  have hgb : ∀ x, ‖η x ^ (1 / 8 : ℝ)‖ ≤ B ^ (1 / 8 : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hη0 x) _)]
    exact Real.rpow_le_rpow (hη0 x) (hηB x) (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq (f := fun _ ↦ (1 : ℝ))
    (g := fun x ↦ η x ^ (1 / 8 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hη0 x) _) (memLp_const 1)
    (MemLp.of_bound (hη.pow_const _).aestronglyMeasurable _ (Filter.Eventually.of_forall hgb))
  have hcongr : ∫ x, (η x ^ (1 / 8 : ℝ)) ^ (8 : ℝ) ∂ν = ∫ x, η x ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [← Real.rpow_mul (hη0 x)]
    norm_num
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one, hcongr] at h
  convert h using 2; norm_num

/-- The eighth-root integral of a function bounded by `E` against a measure of mass `1/2`. -/
lemma integral_rpow_le_half {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (hν : ν.real univ = 1 / 2) {η : Ω → ℝ} (hη0 : ∀ x, 0 ≤ η x) {E : ℝ}
    (hηE : ∀ x, η x ≤ E) :
    ∫ x, η x ^ (1 / 8 : ℝ) ∂ν ≤ E ^ (1 / 8 : ℝ) / 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x ↦ η x ^ (1 / 8 : ℝ))
    (C := E ^ (1 / 8 : ℝ)) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hη0 x) _)]
      exact Real.rpow_le_rpow (hη0 x) (hηE x) (by norm_num))
  rw [hν] at h
  linarith [le_abs_self (∫ x, η x ^ (1 / 8 : ℝ) ∂ν), Real.norm_eq_abs (∫ x, η x ^ (1 / 8 : ℝ) ∂ν)]

/-- Pulling a common factor out of a filtered sum. -/
lemma sum_ite_mul_eq {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (a : ℝ)
    (f : ι → ℝ) :
    ∑ i, (if P i then a * f i else 0) = a * ∑ i, (if P i then f i else 0) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- A filtered sum of terms `a f i` with `f ≤ b` on at most `N` indices. -/
lemma sum_ite_mul_le {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] {a : ℝ}
    (ha : 0 ≤ a) (f : ι → ℝ) {b N : ℝ} (hb : 0 ≤ b) (hf : ∀ i, P i → f i ≤ b)
    (hcard : ((Finset.univ.filter P).card : ℝ) ≤ N) :
    ∑ i, (if P i then a * f i else 0) ≤ a * (N * b) := by
  rw [sum_ite_mul_eq]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [← Finset.sum_filter]
  calc ∑ i ∈ Finset.univ.filter P, f i ≤ ∑ _i ∈ Finset.univ.filter P, b :=
        Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_filter.1 hi).2
    _ = (Finset.univ.filter P).card * b := by simp
    _ ≤ N * b := mul_le_mul_of_nonneg_right hcard hb

namespace ScanRound

section LeafBounds

variable {ι Θ : Type} [Fintype ι] [MeasurableSpace Θ]

open Classical in
/-- Good-old Hölder accounting with a nonnegative capacity, including zero.
The Fourier mass is bounded before the finite weighted Hölder inequality. -/
theorem goodOld_le_capacity (R : ScanRound ι Θ) (k : ℕ) (p : ℝ)
    [∀ h, IsFiniteMeasure (R.μOld k p h)]
    (hw : ∀ h, 0 ≤ R.w h) (hsumw : ∑ h, R.w h = 1)
    (hmass : ∀ h, (R.μOld k p h).real univ = 1 / 2)
    (hη : ∀ i h, Measurable (R.etaOld i h))
    (hη0 : ∀ i h θ, 0 ≤ R.etaOld i h θ) {B N : ℝ}
    (hηB : ∀ i h θ, R.etaOld i h θ ≤ B) (hN : 0 ≤ N)
    (hcard : ∀ h, ((Finset.univ.filter fun i ↦ R.splitOld i h).card : ℝ) ≤ N) :
    (∑ h, if R.good h then R.w h * ∑ i,
        (if R.splitOld i h then
          ∫ θ, R.etaOld i h θ ^ (1 / 8 : ℝ) ∂(R.μOld k p h) else 0)
      else 0) ≤ N ^ (7 / 8 : ℝ) * R.chargeDefect k p ^ (1 / 8 : ℝ) := by
  let J : R.H × ι → ℝ := fun x ↦ ∫ θ, R.etaOld x.2 x.1 θ ^ (1 / 8 : ℝ) ∂(R.μOld k p x.1)
  let I : R.H × ι → ℝ := fun x ↦ ∫ θ, R.etaOld x.2 x.1 θ ∂(R.μOld k p x.1)
  let c : R.H × ι → ℝ := fun x ↦ if R.good x.1 ∧ R.splitOld x.2 x.1 then R.w x.1 else 0
  have hc0 : ∀ x, 0 ≤ c x := fun x ↦ by
    simp only [c]; split_ifs
    · exact hw x.1
    · exact le_rfl
  have hJ0 : ∀ x, 0 ≤ J x := fun x ↦ integral_nonneg fun θ ↦ Real.rpow_nonneg (hη0 x.2 x.1 θ) _
  have hI0 : ∀ x, 0 ≤ I x := fun x ↦ integral_nonneg fun θ ↦ hη0 x.2 x.1 θ
  -- Each `J ≤ I^{1/8}`, by Hölder against the mass `1/2`.
  have hJI : ∀ x, J x ≤ I x ^ (1 / 8 : ℝ) := fun x ↦ by
    have h := integral_rpow_le_of_holder (R.μOld k p x.1) (hη x.2 x.1)
      (hη0 x.2 x.1) (hηB x.2 x.1)
    rw [hmass x.1] at h
    have h1 : (1 / 2 : ℝ) ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num)
      (by norm_num)
    calc J x ≤ _ := h
      _ ≤ 1 * I x ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hI0 x) _)
      _ = _ := one_mul _
  have hJ8 : ∀ x, J x ^ (8 : ℝ) ≤ I x := fun x ↦ by
    calc J x ^ (8 : ℝ) ≤ (I x ^ (1 / 8 : ℝ)) ^ (8 : ℝ) :=
          Real.rpow_le_rpow (hJ0 x) (hJI x) (by norm_num)
      _ = I x := by rw [← Real.rpow_mul (hI0 x)]; norm_num
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := 8) (by norm_num) c J hc0
    hJ0
  -- Identify the three sums.
  have hsplit : ∀ f : R.H × ι → ℝ, ∑ x, c x * f x =
      ∑ h, if R.good h then R.w h * ∑ i, (if R.splitOld i h then f (h, i) else 0) else 0 := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hg : R.good h
    · simp only [hg, ↓reduceIte, true_and, c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · simp [hg, c]
  have hsumc : ∑ x, c x ≤ N := by
    have := hsplit fun _ ↦ 1
    simp only [mul_one] at this
    rw [this]
    calc (∑ h, if R.good h then R.w h * ∑ i, (if R.splitOld i h then (1 : ℝ) else 0) else 0)
        ≤ ∑ h, R.w h * N := Finset.sum_le_sum fun h _ ↦ by
          split_ifs
          · refine mul_le_mul_of_nonneg_left ?_ (hw h)
            rw [Finset.sum_boole]; exact hcard h
          · exact mul_nonneg (hw h) hN
      _ = N := by rw [← Finset.sum_mul, hsumw, one_mul]
  have hQ : ∑ x, c x * J x ^ (8 : ℝ) ≤ R.chargeDefect k p := by
    calc ∑ x, c x * J x ^ (8 : ℝ) ≤ ∑ x, c x * I x :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hJ8 x) (hc0 x)
      _ = R.chargeDefect k p := by rw [hsplit]; rfl
  have hlhs := hsplit J
  rw [hlhs] at hH
  refine hH.trans ?_
  have e1 : (1 - (8 : ℝ)⁻¹) = 7 / 8 := by norm_num
  have e2 : ((8 : ℝ)⁻¹) = 1 / 8 := by norm_num
  rw [e1, e2]
  have hsc0 : 0 ≤ ∑ x, c x := Finset.sum_nonneg fun x _ ↦ hc0 x
  have hcJ0 : 0 ≤ ∑ x, c x * J x ^ (8 : ℝ) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hc0 x) (Real.rpow_nonneg (hJ0 x) _)
  exact mul_le_mul (Real.rpow_le_rpow hsc0 hsumc (by norm_num))
    (Real.rpow_le_rpow hcJ0 hQ (by norm_num)) (Real.rpow_nonneg hcJ0 _)
    (Real.rpow_nonneg hN _)

open Classical in
/-- A single-round energy bound retaining the exact old and new interpolation
factors. All capacities may vanish; the conclusion never divides by them. -/
theorem energySum_le_of_leaf_bounds (R : ScanRound ι Θ) (k : ℕ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1)
    [∀ h, IsFiniteMeasure (R.μOld k p h)]
    [∀ h c, IsFiniteMeasure (R.μNew k p h c)]
    (hw : ∀ h, 0 ≤ R.w h) (hsumw : ∑ h, R.w h = 1)
    (hq : ∀ h c, 0 ≤ R.q h c) (hsumq : ∀ h, ∑ c, R.q h c = 1)
    (hmassOld : ∀ h, (R.μOld k p h).real univ = 1 / 2)
    (hmassNew : ∀ h c, (R.μNew k p h c).real univ = 1 / 2)
    (hη : ∀ i h, Measurable (R.etaOld i h))
    (hηOld0 : ∀ i h θ, 0 ≤ R.etaOld i h θ)
    (hηNew0 : ∀ i h c θ, 0 ≤ R.etaNew i h c θ)
    {B N d : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hηOldB : ∀ i h θ, R.etaOld i h θ ≤ B)
    (hηNewB : ∀ i h c θ, R.etaNew i h c θ ≤ B)
    (hcardOld : ∀ h, ((Finset.univ.filter fun i ↦ R.splitOld i h).card : ℝ) ≤ N)
    (hcardNew : ∀ h c, ((Finset.univ.filter fun i ↦ R.splitNew i h c).card : ℝ) ≤ N)
    (hsplit : ∀ i, R.splitWeight p i ≤ d) :
    R.energySum k p ≤ d * ((1 - p) * N ^ (7 / 8 : ℝ) *
      R.chargeDefect k p ^ (1 / 8 : ℝ) +
      N * B ^ (1 / 8 : ℝ) / 2 * ((1 - p) * R.badWeight + p)) := by
  have hpOld : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hB8 : 0 ≤ B ^ (1 / 8 : ℝ) / 2 := by positivity
  have hOld0 (i : ι) (h : R.H) :
      0 ≤ ∫ θ, R.etaOld i h θ ^ (1 / 8 : ℝ) ∂(R.μOld k p h) :=
    integral_nonneg fun θ ↦ Real.rpow_nonneg (hηOld0 i h θ) _
  have hNew0 (i : ι) (h : R.H) (c : R.Ch h) :
      0 ≤ ∫ θ, R.etaNew i h c θ ^ (1 / 8 : ℝ) ∂(R.μNew k p h c) :=
    integral_nonneg fun θ ↦ Real.rpow_nonneg (hηNew0 i h c θ) _
  have hterm (i : ι) : 0 ≤ R.termEnergy k p i := by
    unfold termEnergy
    refine add_nonneg (Finset.sum_nonneg fun h _ ↦ ?_)
      (Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun c _ ↦ ?_)
    · split_ifs
      · exact mul_nonneg (mul_nonneg hpOld (hw h)) (hOld0 i h)
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg hp.1 (hw h)) (hq h c)) (hNew0 i h c)
      · exact le_rfl
  have hgood := R.goodOld_le_capacity k p hw hsumw hmassOld hη hηOld0 hηOldB hN hcardOld
  have hnew : (∑ i, ∑ h, ∑ c, if R.splitNew i h c then
      p * R.w h * R.q h c *
        ∫ θ, R.etaNew i h c θ ^ (1 / 8 : ℝ) ∂(R.μNew k p h c) else 0) ≤
      p * (N * (B ^ (1 / 8 : ℝ) / 2)) := by
    rw [Finset.sum_comm]
    calc _ = ∑ h, ∑ c, ∑ i, (if R.splitNew i h c then
          p * R.w h * R.q h c *
            ∫ θ, R.etaNew i h c θ ^ (1 / 8 : ℝ) ∂(R.μNew k p h c) else 0) :=
          Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
      _ ≤ ∑ h, ∑ c, p * R.w h * R.q h c * (N * (B ^ (1 / 8 : ℝ) / 2)) :=
          Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun c _ ↦
            sum_ite_mul_le _ (mul_nonneg (mul_nonneg hp.1 (hw h)) (hq h c)) _ hB8
              (fun i _ ↦ integral_rpow_le_half _ (hmassNew h c)
                (hηNew0 i h c) (hηNewB i h c)) (hcardNew h c)
      _ = ∑ h, p * (N * (B ^ (1 / 8 : ℝ) / 2)) * R.w h * ∑ c, R.q h c :=
          Finset.sum_congr rfl fun h _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ h, p * (N * (B ^ (1 / 8 : ℝ) / 2)) * R.w h :=
          Finset.sum_congr rfl fun h _ ↦ by rw [hsumq h, mul_one]
      _ = p * (N * (B ^ (1 / 8 : ℝ) / 2)) := by
          rw [← Finset.mul_sum, hsumw, mul_one]
  have hold (h : R.H) : (∑ i, if R.splitOld i h then
      (1 - p) * R.w h * ∫ θ, R.etaOld i h θ ^ (1 / 8 : ℝ) ∂(R.μOld k p h) else 0) ≤
      (1 - p) * (if R.good h then R.w h * ∑ i,
        (if R.splitOld i h then
          ∫ θ, R.etaOld i h θ ^ (1 / 8 : ℝ) ∂(R.μOld k p h) else 0) else 0) +
      (1 - p) * (N * (B ^ (1 / 8 : ℝ) / 2)) * (if R.good h then 0 else R.w h) := by
    by_cases hg : R.good h
    · simp only [hg, ↓reduceIte, mul_zero, add_zero]
      rw [sum_ite_mul_eq]
      exact le_of_eq (_root_.mul_assoc _ _ _)
    · simp only [hg, ↓reduceIte, mul_zero, zero_add]
      calc _ ≤ (1 - p) * R.w h * (N * (B ^ (1 / 8 : ℝ) / 2)) :=
            sum_ite_mul_le _ (mul_nonneg hpOld (hw h)) _ hB8
              (fun i _ ↦ integral_rpow_le_half _ (hmassOld h)
                (hηOld0 i h) (hηOldB i h)) (hcardOld h)
        _ = _ := by ring
  have holdsum := Finset.sum_le_sum (s := Finset.univ) fun h _ ↦ hold h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at holdsum
  have holdgood := mul_le_mul_of_nonneg_left hgood hpOld
  calc
    R.energySum k p ≤ d * ∑ i, R.termEnergy k p i := by
      rw [energySum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hsplit i) (hterm i)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hd
      unfold termEnergy
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      refine (add_le_add (holdsum.trans (add_le_add holdgood (le_refl _))) hnew).trans_eq ?_
      unfold badWeight
      ring

end LeafBounds

end ScanRound

section ActualChargeEnergyBound

open ManyBody (AdmissibleSupport ambientDilation ambientDepth designatedSupport planeDomainGraph
  PlaneInteraction supDist)
open scoped BigOperators Matrix
open TensorPower TensorPower.ReplicaTransport Entropy

noncomputable section

namespace CollarScan

open Classical in
/-- The literal charge energy is controlled by its actual entropy defect and
classical bad-old mass. The split capacity and replica count may be zero. -/
theorem actualCharge_energyError_le_planeDomainGraph
    {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} {J : ℝ} [NeZero q]
    [LinearOrder (AdmissibleSupport Λ R)]
    (hT : T.Nonempty) (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (aux : Bool → ℕ) [∀ b, NeZero (aux b)]
    (h : PlaneInteraction Λ q R) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ)
    {s L μ : ℕ} (hn : 2 ≤ S.n) (hs : s + 1 ≤ S.n * S.m)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D)
    (hmargin : 4 * (S.D + 2 * S.r₀) ≤ S.m)
    (hL : 8 * S.K * S.m ≤ L) (hC : 0 < S.C₁)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hmult : ∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (pre : (r : ℕ) → Config r
      (fun v ↦ Fin (augmentedDimensions (V := ↥Λ) q aux v)) → ℂ)
    (hsym : pre k ∈ symmetricSubspace k
      (fun v ↦ Fin (augmentedDimensions (V := ↥Λ) q aux v)))
    (hpre : pre k ≠ 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let hm : 0 < S.m := by omega
    let hM : 0 < S.M := chargeSlotCount_pos hC (by omega) hDpos
    let n := augmentedDimensions (V := ↥Λ) q aux
    let E := S.actualEnergyTerms h Ω J Δ L aux
    let A : ℝ := 10 * S.K * S.n * S.D * μ
    let ℓ := transportLogDimBound q S.r₀
    let b := ∑ hist : History S.K S.m S.M s,
      if S.IsGoodOldHistory hist then 0 else historyWeight hist
    (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p ≤
      (10 * (S.D : ℝ) / S.m) *
        ((1 - p) * A ^ (7 / 8 : ℝ) *
          (S.actualChargeEntropyDefect hm hM s n E (a / 2) k (pre k) p) ^ (1 / 8 : ℝ) +
          A * (2 * ℓ) ^ (1 / 8 : ℝ) / 2 * ((1 - p) * b + p)) := by
  let hm : 0 < S.m := by omega
  let hM : 0 < S.M := chargeSlotCount_pos hC (by omega) hDpos
  let n := augmentedDimensions (V := ↥Λ) q aux
  let E := S.actualEnergyTerms h Ω J Δ L aux
  let D := S.actualChargeData hm hM s
  let Rd := S.actualChargeScanRound hm hM s n E a pre
  let A : ℝ := 10 * S.K * S.n * S.D * μ
  let ℓ := transportLogDimBound q S.r₀
  have hD : 4 * S.D ≤ S.m := by omega
  have hm2 : 2 ≤ S.m := by omega
  have hq : 1 ≤ q := NeZero.pos q
  have hℓ : 0 ≤ ℓ := (zero_le_one.trans (one_le_transportLogDimBound hq S.r₀))
  have hA : 0 ≤ A := by positivity
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hcompat : D.SupportCompatible E :=
    S.chargeTransportData_supportCompatible_planeDomainGraph hT hgraph hdepth
      (historyMeanTree S.K S.m S.M hm hM s) (fun _ ↦ chargeChoiceTree S.K S.M hM)
      (by omega) hs hr hDpos hD hL hrows hclear n E (fun _ ↦ rfl)
  have hsupp : ∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ :=
    S.chargeTransportData_logDim_support_le_planeDomainGraph hgraph
      (historyMeanTree S.K S.m S.M hm hM s) (fun _ ↦ chargeChoiceTree S.K S.M hM)
      n hq (fun _ ↦ rfl) hL E (fun _ ↦ rfl)
  have hadm : D.IsAdmissible := S.actualChargeData_isAdmissible hm hM s
  have hsupport : ∀ i, E.support i =
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)).map
        ⟨Sum.inl, Sum.inl_injective⟩ := fun _ ↦ rfl
  have hcardOld (hist : Rd.H) :
      ((Finset.univ.filter fun i ↦ Rd.splitOld i hist).card : ℝ) ≤ A :=
    S.actualChargeScanRound_card_splitOld_le hT hm hM n E a pre hgraph hdepth hsupport
      hn hm2 hs hr hDpos hmargin hL hrows hclear hmult hist
  have hcardNew (hist : Rd.H) (c : Rd.Ch hist) :
      ((Finset.univ.filter fun i ↦ Rd.splitNew i hist c).card : ℝ) ≤ A :=
    S.actualChargeScanRound_card_splitNew_le hT hm hM n E a pre hgraph hdepth hsupport
      hn hm2 hs hr hDpos hmargin hL hrows hclear hmult hist c
  have hw (hist : Rd.H) : Rd.w hist = historyWeight hist :=
    historyMeanTree_weight S.K S.m S.M hm hM s hist
  have hc (hist : Rd.H) (c : Rd.Ch hist) : Rd.q hist c = chargeWeight c :=
    chargeChoiceTree_weight S.K S.M hM c
  have hsplit (i : AdmissibleSupport Λ R) : Rd.splitWeight p i ≤ 10 * (S.D : ℝ) / S.m :=
    S.actualChargeScanRound_splitWeight_le hT hm hM n E a pre hgraph hdepth hsupport hC
      (by omega) hs hr hDpos hD hL hrows hclear hp' i
  have hη0 (i : AdmissibleSupport Λ R)
      (j : Σ _ : History S.K S.m S.M s, Option (ChargeChoices S.K S.M))
      (θ : CoherentSphere (∀ v, Fin (n v))) : 0 ≤ D.splitEta E i j θ.val :=
    D.splitEta_nonneg n E hadm i j θ.val
  have hηB (i : AdmissibleSupport Λ R)
      (j : Σ _ : History S.K S.m S.M s, Option (ChargeChoices S.K S.M))
      (θ : CoherentSphere (∀ v, Fin (n v))) : D.splitEta E i j θ.val ≤ 2 * ℓ :=
    D.splitEta_le_two_mul_of_logDim_le n E hadm hcompat hℓ hsupp i j θ
  let : ∀ hist : Rd.H, IsFiniteMeasure (Rd.μOld k p hist) := fun hist ↦
    D.isFiniteMeasure_transportLeafMeasure n (a / 2) k (pre k) p ⟨hist, none⟩
  let : ∀ (hist : Rd.H) (c : Rd.Ch hist), IsFiniteMeasure (Rd.μNew k p hist c) :=
    fun hist c ↦ D.isFiniteMeasure_transportLeafMeasure n (a / 2) k (pre k) p ⟨hist, some c⟩
  have hmass := S.actualChargeScanRound_mass hm hM s n E a pre ha k hsym hpre hp
  have hbound := Rd.energySum_le_of_leaf_bounds (B := 2 * ℓ) (N := A)
    (d := 10 * (S.D : ℝ) / S.m) k hp'
    (fun hist ↦ by rw [hw]; exact historyWeight_nonneg hist)
    (by simp_rw [hw]; exact sum_historyWeight S.K s hm hM)
    (fun hist c ↦ by rw [hc]; exact chargeWeight_nonneg c)
    (fun hist ↦ by simp_rw [hc]; exact sum_chargeWeight S.K hM)
    (fun hist ↦ (hmass hist).1) (fun hist c ↦ (hmass hist).2 c)
    (fun i hist ↦ D.measurable_splitEta_sphere n E i ⟨hist, none⟩)
    (fun i hist θ ↦ hη0 i ⟨hist, none⟩ θ)
    (fun i hist c θ ↦ hη0 i ⟨hist, some c⟩ θ)
    (mul_nonneg (by norm_num) hℓ) hA (by positivity)
    (fun i hist θ ↦ hηB i ⟨hist, none⟩ θ)
    (fun i hist c θ ↦ hηB i ⟨hist, some c⟩ θ) hcardOld hcardNew hsplit
  have hbad : Rd.badWeight = ∑ hist : History S.K S.m S.M s,
      if S.IsGoodOldHistory hist then 0 else historyWeight hist := by
    change (∑ hist : History S.K S.m S.M s,
      if S.IsGoodOldHistory hist then 0 else
        (historyMeanTree S.K S.m S.M hm hM s).weight hist) = _
    simp only [historyMeanTree_weight]
  rw [S.actualChargeScanRound_energySum hm hM s n E a pre ha k hp',
    S.actualChargeScanRound_chargeDefect hm hM s n E a pre ha k p, hbad] at hbound
  exact hbound

end CollarScan

end

end ActualChargeEnergyBound

end TNLean.PEPS.AreaLaw.Scan
