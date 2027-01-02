/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.NearPairs
public import TNLean.PEPS.Approximation.Tips.Contact

/-!
# Information at a bounded number of tips

In a unique gapped ground state, two regions have bounded mutual
information if their close approaches fit in a bounded number of
boxes at each scale. For positive separation the bound decays
exponentially, independent of the sample and the sizes of the regions.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}


variable {q R : ℕ} {J Δ : ℝ}

/-- Exponential decay in the separation, including a uniform bound
at contact (`s = 0`). Neither region needs to be connected. -/
theorem near_pair_information (k R : ℕ) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m : ℕ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
      {U E : Finset (SquareLatticeVertex m m)},
      IsRangeSquareGroundState q R J Δ m Ω → NearPairs k D U E → Disjoint U E →
      ∀ s : ℝ, (∀ x ∈ U, ∀ y ∈ E, s ≤ gap x y) →
      regionMutualInformation Ω U E ≤ C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, hi⟩ := profile_information k (8 * (D + 1)) R hq hJ hΔ
  refine ⟨c / 8, C, by positivity, hC, ?_⟩
  intro m Ω U E hΩ hpair hd s hs
  rcases U.eq_empty_or_nonempty with rfl | hu
  · rw [regionMutualInformation, regionEntropy_empty (fun _ ↦ Fin q) Ω hΩ.norm_eq_one,
      Finset.empty_union, zero_add, sub_self]
    positivity
  rcases E.eq_empty_or_nonempty with rfl | he
  · rw [regionMutualInformation, regionEntropy_empty (fun _ ↦ Fin q) Ω hΩ.norm_eq_one,
      Finset.union_empty, add_zero, sub_self]
    positivity
  rw [show c / 8 * s = c * (s / 8) by ring]
  exact hi hΩ (hpair.profile hD hu he) (height_separated U E) hd (s / 8)
    (fun x hx ↦ height_lower he (hs x hx))

/-- A fixed set of marked points suffices when the distance to a
mark is at most a constant times one plus the distance to the other region. -/
theorem NearPairs.of_marks (hD : 0 ≤ D) {F : Finset (ℝ × ℝ)} (hf : F.card ≤ k)
    (h : ∀ x ∈ U, ∀ y ∈ E, ∃ z ∈ F, dist (sitePosition m x) z ≤ D * (1 + gap x y)) :
    NearPairs k (2 * D) U E := by
  intro t ht
  refine ⟨F, hf, ?_⟩
  intro x hx y hy hd
  obtain ⟨z, hz, hh⟩ := h x hx y hy
  exact ⟨z, hz, hh.trans (by nlinarith)⟩

/-- A region of diameter at most a constant times the separation
counts as one box, even in an arbitrarily large ambient square. -/
theorem NearPairs.of_diameter (hD : 0 ≤ D) (hs : ∀ x ∈ U, ∀ y ∈ E, s ≤ gap x y)
    (h : ∀ x ∈ U, ∀ z ∈ U, gap x z ≤ D * s) : NearPairs 1 D U E := by
  classical
  intro t _
  by_cases hu : U.Nonempty
  · obtain ⟨z, hz⟩ := hu
    refine ⟨{sitePosition m z}, by simp, ?_⟩
    intro x hx y hy hd
    exact ⟨_, Finset.mem_singleton_self _, (h x hx z hz).trans
      (mul_le_mul_of_nonneg_left ((hs x hx y hy).trans hd) hD)⟩
  · exact ⟨∅, by simp, fun x hx ↦ (hu ⟨x, hx⟩).elim⟩

end TNLean.PEPS.Approximation.Tips
