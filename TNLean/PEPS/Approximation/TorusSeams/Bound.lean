/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Bands
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# The information input for changing a circumference

Only decoupling across two straight buffers is needed. The
definition makes sense for a rectangle of arbitrary height.
On a gapped ground state of a square the bound is exponential.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {q R : ℕ} {J Δ D μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

/-- Bound on information between a subset of a full-height band
and its exterior, when the subset has clearance at least `b`. -/
def BandBound (Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)) (b : ℕ) (μ : ℝ) : Prop :=
  ∀ {l r : ℕ} (h : l + r ≤ n) {U E : Finset (TorusVertex n H)},
    U ⊆ (band n H l r h).sites → E ⊆ (band n H l r h).sitesᶜ →
    (∀ i ∈ U, ∀ j ∉ (band n H l r h).sites, (b : ℝ) ≤ (boxGap i j : ℝ)) →
    regionMutualInformation Ω U E ≤ μ

theorem square_bands (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {n b : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)},
      IsTorusGround R J Δ Ω → (n : ℝ) ≤ D * b →
      BandBound Ω b (C * Real.exp (-(a * b))) := by
  obtain ⟨a, C, ha, hC, hi⟩ := torus_information 1 R hD hq hJ hΔ
  refine ⟨a, C, ha, hC, ?_⟩
  intro n b _ Ω hΩ hn l r h U E hu he hs
  exact (regionMutualInformation_mono_right (fun _ ↦ Fin q) Ω he
    (disjoint_compl_right.mono_left hu)).trans (hi hΩ hu (Covered.of_clearance hD hn hs) b hs)

/-- Shoulders on both sides of the central gap. -/
def shoulders (n H b : ℕ) [NeZero n] [NeZero H] : Finset (TorusVertex n H) :=
  gapSites n H (2 * b) \ gapSites n H b

theorem gap_union : gapSites n H b ∪ shoulders n H b = gapSites n H (2 * b) := by
  exact Finset.union_sdiff_of_subset gapSites_mono

theorem gap_disjoint : Disjoint (gapSites n H b) (shoulders n H b) :=
  Finset.disjoint_sdiff

theorem BandBound.gap (hi : BandBound Ω b μ) (h : 2 * b + 2 * b ≤ n) :
    regionMutualInformation Ω (gapSites n H b) (gapSites n H b ∪ shoulders n H b)ᶜ ≤ μ := by
  rw [gap_union, gapSites_eq h]
  refine hi h (by rw [← gapSites_eq]; exact gapSites_mono) (Finset.Subset.refl _) ?_
  intro i h₁ j h₂
  rw [mem_gapSites] at h₁
  exact band_clearance h₂ (by have := i.1.val_lt; omega)

end TNLean.PEPS.TorusSeams
