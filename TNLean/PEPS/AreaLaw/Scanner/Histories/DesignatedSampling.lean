/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget
public import TNLean.PEPS.AreaLaw.Scanner.Histories.GoodSampling

/-!
# Actual sampling of the truncated designated supports

The original compact truncation set is the chosen color inside the depth-L
collar. The actual old middle lies in this set. A designated support crossing
that middle therefore equals the fixed-radius charge ball by the established
variable-radius truncation theorem. This identifies the selected move with the
unassigned part of the designated support, rather than assuming that every
truncated support has the base radius.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 225–233 and 331–337, at `openai/math@adc7f124`.
-/

@[expose] public section

open ManyBody (designatedSupport truncationRadius_eq_of_mem_crossingTerms)

open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist)

namespace TNLean.PEPS.AreaLaw.Scan

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

namespace CollarScan

variable (S : CollarScan V I)

namespace IsBandStatus

omit [Fintype I] [LinearOrder I] in
/-- A designated support not contained in one physical part of a status is the
base-radius ball, including the variable-radius truncation case: it contains a
site of the truncation set and a second site in another part, so it crosses the
first site's singleton. Source: `08-scanner.tex`, lines 225–233. -/
theorem designatedSupport_eq_ball_of_not_constant {S : CollarScan V I} {g : Fin S.K}
    {r : Fin S.m} {t L : ℕ} {σ : PhysicalPartition V} (hσ : S.IsBandStatus g r t σ)
    (hL : 8 * S.K * S.m ≤ L) {i : I}
    (hnc : ¬ ∃ part : Option Bool, ∀ x ∈
      designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i), σ x = part) :
    designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) = S.ball i := by
  classical
  have hex (part : Option Bool) :
      ∃ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i), σ x ≠ part := by
    by_contra hh
    push Not at hh
    exact hnc ⟨part, hh⟩
  obtain ⟨x, hxD, hx⟩ := hex (some true)
  obtain ⟨y, hyD, hy⟩ := hex (σ x)
  have hcross : () ∈ ManyBody.crossingTerms
      (fun _ : Unit ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) {x} := by
    refine ManyBody.mem_crossingTerms.mpr ⟨⟨x, hxD, by simp⟩, y, hyD, ?_⟩
    simpa using (fun he : y = x ↦ hy (congrArg σ he))
  exact (truncationRadius_eq_of_mem_crossingTerms
    (Finset.singleton_subset_iff.mpr (hσ.mem_truncationSet hL hx))
    hcross).2.2.trans (Finset.ext fun _ ↦ by simp [ball, ManyBody.mem_graphBall])

omit [Fintype I] [LinearOrder I] in
/-- Splitting designated supports, including the variable-radius truncation case,
are exactly the base-radius balls that the actual charge lottery selects. -/
theorem designatedSupport_eq_ball {S : CollarScan V I} {g : Fin S.K} {r : Fin S.m} {t L : ℕ}
    {σ : PhysicalPartition V} (hσ : S.IsBandStatus g r t σ) (hL : 8 * S.K * S.m ≤ L)
    {side : Bool} {i : I}
    (hsplit :
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        receiving σ side).Nonempty ∧
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        middle σ).Nonempty) :
    designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) = S.ball i := by
  refine hσ.designatedSupport_eq_ball_of_not_constant hL ?_
  rintro ⟨part, hpart⟩
  obtain ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ := hsplit
  obtain ⟨hyD, hy⟩ := Finset.mem_inter.mp hy
  obtain ⟨hxD, hx⟩ := Finset.mem_inter.mp hx
  have := (hpart y hyD).trans (hpart x hxD).symm
  rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2] at this
  cases this

end IsBandStatus

/-- Each splitting truncated designated support is sampled by the actual finite
history with probability `1/(2M) ≥ c/(nD)`, and the extended history removes its
exact old unassigned part. The probability is classical, before state transport. -/
theorem good_designated_split_sampling_planeDomainGraph
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (S : CollarScan ↥Λ I) {k L μ : ℕ}
    (hS : S.SamplingGeometry hT L μ)
    (h : History S.K S.m S.M k) (g : Fin S.K) (side : Bool) (i : I)
    (hk : k + 1 ≤ S.n * S.m)
    (hgood : S.IsGoodOldHistory h)
    (hsplit :
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        receiving (S.oldChargeState h g) side).Nonempty ∧
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        middle (S.oldChargeState h g)).Nonempty) :
    ∃! slot : Fin S.M,
      S.selected g (h.1 g) (k + 1) (side, slot) = some i ∧
      (∀ c : ChargeChoices S.K S.M, c g = (side, slot) →
        middle (S.oldChargeState h g) \ middle (S.state (extendHistory h c) g) =
          designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
            middle (S.oldChargeState h g)) ∧
      (∑ c : ChargeChoices S.K S.M, if c g = (side, slot) then chargeWeight c else 0) =
        1 / (2 * (S.M : ℝ)) ∧
      0 < 1 / (2 * (S.C₁ + 1)) ∧
      (1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D) ≤
        ∑ c : ChargeChoices S.K S.M, if c g = (side, slot) then chargeWeight c else 0 := by
  have heq := (S.isBandStatus_oldChargeState h g).designatedSupport_eq_ball hS.bands_le hsplit
  simpa only [heq] using good_split_sampling_planeDomainGraph hT S hS h g side i hk
    hgood (by simpa only [heq] using hsplit)

end CollarScan

end TNLean.PEPS.AreaLaw.Scan
