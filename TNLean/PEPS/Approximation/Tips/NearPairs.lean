/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Profile
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A criterion involving just pairs of sites

At scale `t`, all first endpoints of close pairs have to fit in
boundedly many boxes of radius `D t`. The boxes can change with `t`.
The sum of the distances to the two regions, divided by eight,
is a profile for this geometry.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}


/-- Only the sites with a partner in the opposite region at distance
at most `t` enter the covering condition at scale `t`. -/
def NearPairs (k : ℕ) (D : ℝ) (U E : Finset (SquareLatticeVertex m m)) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ F : Finset (ℝ × ℝ), F.card ≤ k ∧
    ∀ x ∈ U, ∀ y ∈ E, gap x y ≤ t → ∃ z ∈ F, dist (sitePosition m x) z ≤ D * t

noncomputable def nearest (T : Finset (SquareLatticeVertex m m))
    (x : SquareLatticeVertex m m) : ℝ :=
  Metric.infDist (sitePosition m x) (sitePosition m '' (T : Set _))

variable {x y : SquareLatticeVertex m m}

private theorem nearest_nonneg (U : Finset (SquareLatticeVertex m m))
    (x : SquareLatticeVertex m m) : 0 ≤ nearest U x := Metric.infDist_nonneg

private theorem nearest_le (x : SquareLatticeVertex m m) (hy : y ∈ U) :
    nearest U x ≤ gap x y :=
  Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)

private theorem nearest_lip (U : Finset (SquareLatticeVertex m m))
    (x y : SquareLatticeVertex m m) : nearest U x ≤ nearest U y + gap x y :=
  Metric.infDist_le_infDist_add_dist

private theorem attain (hu : U.Nonempty) (x : SquareLatticeVertex m m) :
    ∃ y ∈ U, nearest U x = gap x y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ :=
    (U.finite_toSet.image (sitePosition m)).isCompact.exists_infDist_eq_dist
    ((Finset.coe_nonempty.mpr hu).image _) (sitePosition m x)
  exact ⟨y, hy, hd⟩

/-- Height is proportional to the shortest path from one set to the
other through the specified site. -/
noncomputable def height (U E : Finset (SquareLatticeVertex m m))
    (x : SquareLatticeVertex m m) := (nearest U x + nearest E x) / 8

theorem height_separated (U E : Finset (SquareLatticeVertex m m)) :
    Separated (height U E) U E := by
  intro x hx _ y hy
  have hx₀ := nearest_le x hx
  have hy₀ := nearest_le y hy
  have hx' := nearest_le x hy
  have hy' := nearest_le y hx
  simp only [gap, dist_self] at hx₀ hy₀ hx' hy' ⊢
  rw [dist_comm] at hy'
  unfold height
  rcases max_choice ((nearest U x + nearest E x) / 8) ((nearest U y + nearest E y) / 8)
    with h | h <;> rw [h] <;> linarith

theorem height_lower (he : E.Nonempty) (hs : ∀ y ∈ E, s ≤ gap x y) :
    s / 8 ≤ height U E x := by
  obtain ⟨y, hy, hd⟩ := attain he x
  unfold height
  linarith [nearest_nonneg U x, hs y hy]

theorem NearPairs.profile (h : NearPairs k D U E) (hD : 0 ≤ D)
    (hu : U.Nonempty) (he : E.Nonempty) :
    Profile (height U E) k (8 * (D + 1)) := by
  refine ⟨by positivity, fun x ↦ div_nonneg (add_nonneg (nearest_nonneg U x)
    (nearest_nonneg E x)) (by norm_num), ?_, ?_⟩
  · intro x y
    unfold height
    have : 0 ≤ gap x y := dist_nonneg
    linarith [nearest_lip U x y, nearest_lip E x y]
  intro t ht
  obtain ⟨F, hf, hc⟩ := h (8 * t) (by linarith)
  refine ⟨F, hf, ?_⟩
  intro x hx
  obtain ⟨u, hu, hxu⟩ := attain hu x
  obtain ⟨v, hv, hxv⟩ := attain he x
  have huv : gap x u + gap x v ≤ 8 * t := by unfold height at hx; linarith
  have hgap : gap u v ≤ 8 * t := by
    refine (dist_triangle _ (sitePosition m x) _).trans ?_
    rwa [dist_comm (sitePosition m u)]
  obtain ⟨z, hz, hd⟩ := hc u hu v hv hgap
  refine ⟨z, hz, (dist_triangle _ (sitePosition m u) _).trans ?_⟩
  have h0 : 0 ≤ gap x v := dist_nonneg
  unfold gap at huv h0
  linarith

end TNLean.PEPS.Approximation.Tips
