/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Collars

/-!
# Separation before and after rounding

Two layers at once fit between any two opposite centers. In
particular, the outer cells are separated from the entire old
exterior core.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

/-- At resolution `s` take only centers of height at least `s`. -/
noncomputable def target (h : SquareLatticeVertex m m → ℝ) (s : ℝ)
    (U : Finset (SquareLatticeVertex m m)) :=
  core h s (retained h s U)

theorem retained_mono {t : ℝ} (hst : s ≤ t) :
    retained h t U ⊆ retained h s U :=
  fun _ hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, hst.trans (Finset.mem_filter.mp hx).2⟩

variable (g : Profile h k D) (he : Separated h U E) (hs : 2 ≤ s)
include g he hs

private theorem between {a : ℝ × ℝ} {y : SquareLatticeVertex m m}
    (ha : ∃ x ∈ retained h s U, dist a (sitePosition m x) ≤ radius (2 * s) (h x))
    (hy : y ∈ core h (2 * s) E) :
    1 / 2 * s ≤ dist a (sitePosition m y) := by
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨hxu, hh⟩ := Finset.mem_filter.mp hx
  obtain ⟨z, hz, hyz⟩ := mem_core.mp hy
  have h := (separated_radii hs hh (g.nonneg z)).trans (he x hxu (hs.trans hh) z hz)
  unfold gap at h hyz
  have ha' := dist_triangle (sitePosition m x) a (sitePosition m z)
  rw [dist_comm _ a] at ha'
  linarith [dist_triangle a (sitePosition m y) (sitePosition m z)]

theorem cell_clearance {a : ℝ × ℝ} {y : SquareLatticeVertex m m}
    (ha : a ∈ selectedRegion 0 (1 / 2 * s) 0 (halo h s (retained h s U)))
    (hy : y ∈ core h (2 * s) E) :
    1 / 2 * s ≤ dist a (sitePosition m y) :=
  between g he hs (selected_near (by linarith) ha) hy

theorem full_disjoint :
    Disjoint (core h (2 * s) (retained h s U)) (core h (2 * s) E) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  have h := between g he hs (a := sitePosition m x) (mem_core.mp hx) hy
  rw [dist_self] at h
  linarith

theorem old_disjoint :
    Disjoint (target h (2 * s) U) (core h (2 * s) E) := by
  apply (full_disjoint g he hs).mono_left
  intro x hx
  obtain ⟨z, hz, hd⟩ := mem_core.mp hx
  exact mem_core.mpr ⟨z, retained_mono (by linarith : s ≤ 2 * s) hz, hd⟩

theorem collars :
    Collar gap (rounded h s (retained h s U)) (core h (2 * s) E)
      (target h s U) (core h s E) (fun x ↦ depth s (h x)) := by
  have hl : 1 ≤ s := by linarith
  have hin {T : Finset (SquareLatticeVertex m m)} {x} (hx : x ∈ core h s T) :
      x ∈ rounded h s T :=
    g.inside hl hx (by simpa [gap] using (depth_pos hl (g.nonneg x)).le)
  refine ⟨(full_disjoint g he hs).mono_left (rounded_subset hl), fun _ hx ↦ hin hx,
    fun _ hx ↦ rounded_subset hl (hin hx), ?_, ?_⟩
  · exact fun _ hx _ hy ↦ le_of_not_gt fun hf ↦ hy (g.inside hl hx hf.le)
  · exact fun _ hx _ hy ↦ le_of_not_gt fun hf ↦ hy (rounded_subset hl (g.inside hl hx hf.le))

end TNLean.PEPS.Approximation.Tips
