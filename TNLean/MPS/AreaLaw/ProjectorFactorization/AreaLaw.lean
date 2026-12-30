/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.EntropyWindow
public import TNLean.MPS.AreaLaw.ProjectorFactorization.ProjectorDecay
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hastings' area law at the factorization length

Write `ξ` for the decay length of the projector approximation and `C` for
its prefactor. We prove the base-two growth `2^(ξ log q)` at the same `ξ`.
A quadratic test probability yields twice the slope of the original
entropy gain. A centered dyadic window counts each site once at each
level. Finally, choosing the leaf width after rounding the depth saves
another factor of two in the window estimate.

Project strengthening of Hastings, arXiv:0705.2024v4, main theorem,
lines 124–232 and 478–503. See `docs/paper-gaps/hastings07_relent_constants.tex`
and `docs/paper-gaps/hastings07_doubling_constants.tex`. For a physical
chain the decay length here is `6` times `lemmaOneLength`.
-/

@[expose] public section

open ManyBody (interval ChainInteraction IsGapped groundSpace)
open Real
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.Hastings

/-- A centered window of depth `⌈ξ log q⌉+1`. Its leaf width depends
on the actual excess of the depth over `ξ log q`. -/
noncomputable def areaLawWindowLength (ξ C : ℝ) (q : ℕ) : ℕ :=
  let x := ξ * log q
  let n := ⌈x⌉₊
  ⌈ξ * (2 * log C + relentConst) / ((n : ℝ) + 1 - x)⌉₊ * 2 ^ (n + 1)

/-- The entropy bound in nats. For a one-dimensional local space
the entropy is zero. -/
noncomputable def areaLawBound (ξ C : ℝ) (q : ℕ) : ℝ :=
  if q ≤ 1 then 0 else
    areaLawWindowLength ξ C q * log q + Entropy.tailEntropyRemainder ξ q

private theorem rpow_chord {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) :
    (2 : ℝ) ^ t ≤ 2 * t := by
  have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
    (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ))
    (sub_nonneg.mpr ht') (sub_nonneg.mpr ht) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (2 - t) * 1 + (t - 1) * 2 = t by ring, rpow_one, rpow_two] at h
  linarith

/-- Rounding both depth and leaf width costs at most the indicated
additive four and a numerical factor of two. -/
theorem areaLawWindowLength_le {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C) (q : ℕ) :
    (areaLawWindowLength ξ C q : ℝ) ≤
      (2 * (ξ * (2 * log C + relentConst)) + 4) * (2 : ℝ) ^ (ξ * log q) := by
  let x := ξ * log q
  let d := ξ * (2 * log C + relentConst)
  let n := ⌈x⌉₊
  let t := (n : ℝ) + 1 - x
  have hx : 0 ≤ x := mul_nonneg hξ.le (log_natCast_nonneg _)
  have hd : 0 ≤ d := by
    have := log_nonneg hC
    unfold d relentConst
    positivity
  have ht : 1 ≤ t := by unfold t n; linarith only [Nat.le_ceil x]
  have ht' : t ≤ 2 := by unfold t n; linarith only [Nat.ceil_lt_add_one hx]
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hr : ((2 ^ (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ t * 2 ^ x := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 2), show t + x = ((n + 1 : ℕ) : ℝ) by
      unfold t; push_cast; ring, rpow_natCast]
    push_cast; rfl
  change ((⌈d / t⌉₊ * 2 ^ (n + 1) : ℕ) : ℝ) ≤ (2 * d + 4) * (2 : ℝ) ^ x
  rw [Nat.cast_mul, hr, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc := (Nat.ceil_lt_add_one (div_nonneg hd ht₀.le)).le
  refine (mul_le_mul hc (rpow_chord ht ht') (by positivity) (by positivity)).trans ?_
  rw [show (d / t + 1) * (2 * t) = 2 * d + 2 * t by field_simp]
  linarith

/-- **Scalar area law.** The exponential is `2^(ξ log q)` at the input
decay length, with an explicit prefactor. -/
theorem areaLawBound_le {ξ C : ℝ} {q : ℕ} (hξ : 0 < ξ) (hC : 1 ≤ C) (hq : 2 ≤ q) :
    areaLawBound ξ C q ≤
      (2 * (ξ * (2 * log C + relentConst)) + 4) * (2 : ℝ) ^ (ξ * log q) * log q +
        Entropy.tailEntropyRemainder ξ q := by
  rw [areaLawBound, ite_eq_right (by omega)]
  exact add_le_add (mul_le_mul_of_nonneg_right (areaLawWindowLength_le hξ hC q)
    (log_natCast_nonneg _)) le_rfl

/-- **Hastings' area law from Lemma 1.** For an arbitrary unit vector,
projector factorizations of error `C exp(-l/ξ)` at all cuts give the
bound `areaLawBound ξ C q` on every prefix. Project strengthening of
Hastings, arXiv:0705.2024v4, lines 130–232. -/
theorem regionEntropy_prefix_le_of_factorization {L q : ℕ}
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ c l : ℕ, c + l ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l (C * exp (-(l / ξ))) OB OL OR)
    (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      areaLawBound ξ C q := by
  rw [areaLawBound]
  split
  · rename_i hq
    have he : log q = 0 := by interval_cases q <;> simp
    simpa [he] using ManyBody.regionEntropy_le_card_mul_log hΩ (interval L 0 i)
  · let x := ξ * log q
    have ht : 0 < (⌈x⌉₊ : ℝ) + 1 - x := by linarith only [Nat.le_ceil x]
    exact regionEntropy_prefix_le_of_dyadic (by omega) hΩ hξ hC hfact
      ⌈ξ * (2 * log C + relentConst) / ((⌈x⌉₊ : ℝ) + 1 - x)⌉₊ ⌈x⌉₊
      ((div_le_iff₀' ht).mp (Nat.le_ceil _)) i

/-- Every cut has the same entropy bound from uniform projector decay. -/
theorem HasProjectorDecay.entropy {L q : ℕ} {τ C : ℝ}
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hp : HasProjectorDecay Ω τ C) (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤ areaLawBound τ C q :=
  regionEntropy_prefix_le_of_factorization hp.unit hp.pos hp.coeff hp.factor i

/-- **Gapped chain area law.** The physical decay length is `6ξ`,
the constant is `3ξ/ρ`, and neither depends on the number of sites.
This includes sparse interactions controlled directly at cuts and
endpoints. Hastings, arXiv:0705.2024v4, eq. `entbd`, lines 124–144. -/
theorem regionEntropy_prefix_le_of_isGapped {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      areaLawBound (6 * lemmaOneLength R J ΔE) (lemmaOneConst R J ΔE) q :=
  (HasProjectorDecay.of_isGapped h hh hb hΔ hΩ hgap hspan).entropy i

/-- The termwise form of the same explicit area law. -/
theorem regionEntropy_prefix_le_of_norm_le {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) (hJ : 0 ≤ J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      areaLawBound (6 * lemmaOneLength R J ΔE) (lemmaOneConst R J ΔE) q :=
  regionEntropy_prefix_le_of_isGapped h hh (h.hasRangeBudget_of_norm_le hhJ hJ)
    hΔ hΩ hgap hspan i

end TNLean.MPS.AreaLaw.Hastings
