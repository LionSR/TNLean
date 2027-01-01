/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.WeightedReset
public import TNLean.PEPS.Approximation.Information.RangeAngularInformation
import TNLean.PEPS.Approximation.Information.AngularInformationGeometry

/-!
# The weighted reset for actual finite-range square samples
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {m q R : ℕ} {J Δ p b : ℝ}

/-- Physical sup distance in the coordinates of the square cell bound. -/
noncomputable def gap (x y : SquareLatticeVertex m m) :=
  dist (sitePosition m x) (sitePosition m y)

noncomputable def velocity (R : ℕ) (J : ℝ) := 2 * graphBallLocalizationVelocity R (2 * J)

theorem velocity_nonneg (R : ℕ) (hJ : 0 ≤ J) : 0 ≤ velocity R J :=
  mul_nonneg zero_le_two (graphBallLocalizationVelocity_nonneg R (by positivity))

variable {A C X Y B : Finset (SquareLatticeVertex m m)} {r : SquareLatticeVertex m m → ℝ}
  {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
  {L : ℕ}

/-- The error side `L` need only dominate the square root of the
number of new sites. The ambient side `m` is arbitrary. -/
theorem square_reset (h : IsRangeSquareGroundState q R J Δ m Ω)
    (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hp : 0 < p)
    (hc : Collar gap A C X Y r) (hb : 0 ≤ b) (hi : regionMutualInformation Ω A C ≤ b)
    (hL : threshold q Δ p ≤ L)
    (hB : B ⊆ X) (hX : (X \ B).card ≤ L ^ 2)
    (hw : ∑ x ∈ X ∪ Y, Real.exp (-r x) ≤
      Real.exp (-(slope (velocity R J) Δ (2 * p + 10) * (1 + b + Real.log L)))) :
    regionMutualInformation Ω X Y ≤ regionMutualInformation Ω B Y + (L : ℝ) ^ (-p) := by
  obtain ⟨H, hH, hHJ, E, hΩ, hg, hs⟩ := h
  let σ := rectangleSiteEquiv m m
  let e := σ.toEmbedding
  have move {X A : Finset (SquareLatticeVertex m m)}
      (hd : ∀ x ∈ X, ∀ y ∉ A, r x ≤ gap x y) :
      ∀ x : ↥(rectangularDomain m m), x ∈ X.map e →
        ∀ y : ↥(rectangularDomain m m), y ∉ A.map e →
        r (σ.symm x) ≤ (supDist x.val y.val : ℝ) := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, rfl⟩ := σ.surjective y
    have h := hd u hu v (fun h ↦ hy (Finset.mem_map_of_mem e h))
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
      gap, dist_sitePosition_eq_supDist, e, σ, rectangleSiteEquiv_val] using h
  have hm : Collar (fun x y : ↥(rectangularDomain m m) ↦ (supDist x.val y.val : ℝ))
      (A.map e) (C.map e) (X.map e) (Y.map e) (r ∘ (rectangleSiteEquiv m m).symm) :=
    ⟨(Finset.disjoint_map e).mpr hc.disjoint, Finset.map_subset_map.mpr hc.left,
      Finset.map_subset_map.mpr hc.right, move hc.left_clear,
      move hc.right_clear⟩
  have he := hm.information hq (Interaction.isHermitian_hamiltonian hH)
    (doubled_propagates H hH hJ hHJ) (velocity_nonneg R hJ) hΩ hg hs hΔ hb
    ((mutualInformation_rectangleAreaLawState Ω A C).trans_le hi) hp hL
    (Finset.map_subset_map.mpr hB) (by rw [← Finset.map_sdiff, Finset.card_map]; exact hX)
    (by rw [← Finset.map_union, Finset.sum_map]; simpa [e, σ, velocity] using hw)
  simpa only [e, σ, mutualInformation_rectangleAreaLawState] using he

end TNLean.PEPS.Approximation.Tips
