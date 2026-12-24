/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Guides.DyadicTrueVertices
public import TNLean.PEPS.Approximation.Guides.DyadicPointTreatment
public import TNLean.PEPS.Approximation.Guides.DyadicRepaintingSchedule
public import TNLean.PEPS.Approximation.Guides.DyadicEdgeBands
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import TNLean.PEPS.Approximation.Guides.DyadicActiveLabelParties
import TNLean.PEPS.Approximation.Guides.DyadicSmallPatchCovers

/-!
# Local guides of the large-scale repaintings

For `n > K₀ t` the polynomial-PEPS manuscript repaints a square `S` of side `n` by the edge
construction: a central birth, then along each edge an auxiliary sheet initialized at `C_e`, its
births, a lens exchange, and the main births and deaths, each preceded by a point treatment that
homogenizes the involved sheets near the marks and followed by its removal
(`06-geometry.tex:142–241, 328–390`). The lifetime argument (`06-geometry.tex:585–596`) needs
that every party of these gates is an owner of a block next to `S`: “At a level-`n` repainting,
every active main owner is an `n`- or `2n`-block owner. On the affected footprints those blocks
lie at distance `O(n)` from the repainted square. … An auxiliary uses only the labels of the
local edge and point diagrams; its uniform initial owner `C` is the actual neighboring-block
owner.”

This file proves the locality part of that statement for the guides of the schedule. With the square
moved to `[0, n] ^ 2`, call a guide *local* over a base guide `b` (the starting main guide, or the
uniform auxiliary guide `C_e`) if it agrees with `b` outside the `n / 2`-neighborhood of the closed
square and takes only the *local labels* on its `n`-neighborhood: the final label `B` and the values
of the starting guide there. Then:

* the starting main guide, the guide after the central birth and the completed guides are local;
* a local guide stays local when it is changed on a band of an edge to one of its normal words, or
  homogenized to a local label on a set inside the `n / 2`-neighborhood (the point treatments, for
  `t ≤ n / 2`).

## Main results

* `TNLean.PEPS.Approximation.RepaintingBaseline.IsLocalGuide`: local guides, and the instances
  `isLocalGuide_completedGuide`, `isLocalGuide_mainGuide`, `isLocalGuide_auxGuide`,
  `isLocalGuide_treatedStartMain`, `isLocalGuide_treatedAux`, `IsLocalGuide.homogenize`,
  `IsLocalGuide.piecewise`, `isLocalGuide_exchangedMain`, `isLocalGuide_exchangedAux`.
* `TNLean.PEPS.Approximation.RepaintingBaseline.IsLocalGuide.changed_subset`: two local guides
  over one base differ only near the square.

## References

* Polynomial-PEPS manuscript (Sept 24 2026), §7, `06-geometry.tex`: the edge construction (lines
  142–241), the point treatment and the bulk operations (lines 328–437), the point-treatment
  patches (lines 482–505), and the party lifetimes (lines 572–631).
-/

@[expose] public section

namespace TNLean.PEPS.Approximation

open Set Metric SquareEdge

/-! ### Points of the square and its neighborhoods -/

/-- The point at parallel coordinate `s ∈ [0, n]` on an edge lies in the closed square. -/
theorem SquareEdge.point_mem_closedSquare {n s : ℝ} (e : SquareEdge) (h0 : 0 ≤ s) (h1 : s ≤ n) :
    e.point n s 0 ∈ closedSquare n := by
  rw [mem_closedSquare]
  cases e <;> simp only [SquareEdge.point, sub_zero] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The band `-8 < x < 2` of an edge lies in the `n / 2`-neighborhood of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), equation `eq:geometry-band`,
`06-geometry.tex:146–150`. -/
theorem edgeBand_subset_thickening {n : ℝ} (hn : 0 < n) (e : SquareEdge) :
    edgeBand n e (-8) 2 ⊆ thickening (n / 2) (closedSquare n) := by
  intro p hp
  by_cases hd : 0 ≤ e.nor n p
  · exact self_subset_thickening (half_pos hn) _ (mem_closedSquare_of_mem_edgeBand hp hd)
  · obtain ⟨h1, h2, h3, -⟩ := hp
    have w1 := bandWidth_le_left n (e.par p)
    have w2 := bandWidth_le_right n (e.par p)
    refine mem_thickening_iff.2 ⟨_, e.point_mem_closedSquare h1.le h2.le, ?_⟩
    rw [SquareEdge.dist_eq n e, par_point, nor_point, sub_self, abs_zero, sub_zero,
      abs_of_neg (not_le.1 hd)]
    refine max_lt (half_pos hn) ?_
    linarith [min_le_left (e.par p) (n - e.par p), min_le_right (e.par p) (n - e.par p),
      show bandWidth n (e.par p) = min (e.par p) (n - e.par p) / 1000 from rfl]

/-- The treated squares of radius `t ≤ n / 2` about the endpoints of an edge lie in the
`n / 2`-neighborhood of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:330–333`. -/
theorem edgeTreated_subset_thickening {n t : ℝ} (hn : 0 < n) (ht : t ≤ n / 2) (e : SquareEdge) :
    edgeTreated n e t ⊆ thickening (n / 2) (closedSquare n) := by
  rintro p (hp | hp) <;> exact mem_thickening_iff.2
    ⟨_, e.point_mem_closedSquare (by linarith) (by linarith), (mem_ball.1 hp).trans_le ht⟩

/-- The lens `-7 < x < -7/2` of an edge lies in the `n / 2`-neighborhood of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), equation `eq:geometry-lens`,
`06-geometry.tex:199–202`. -/
theorem edgeLens_subset_thickening {n : ℝ} (hn : 0 < n) (e : SquareEdge) :
    edgeLens n e ⊆ thickening (n / 2) (closedSquare n) :=
  (edgeBand_mono (by norm_num) (by norm_num)).trans (edgeBand_subset_thickening hn e)

/-- The treated squares of radius `t ≤ n / 2` about the four corners lie in the
`n / 2`-neighborhood of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:330–333`. -/
theorem cornerTreated_subset_thickening {n t : ℝ} (hn : 0 < n) (ht : t ≤ n / 2) :
    cornerTreated n t ⊆ thickening (n / 2) (closedSquare n) := by
  have hc : ∀ a b : ℝ, (a = 0 ∨ a = n) → (b = 0 ∨ b = n) → (a, b) ∈ closedSquare n := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> rw [mem_closedSquare] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rintro p ((hp | hp) | (hp | hp)) <;>
    exact mem_thickening_iff.2 ⟨_, hc _ _ (by simp) (by simp), (mem_ball.1 hp).trans_le ht⟩

namespace RepaintingBaseline

variable {ι : Type*} (R : RepaintingBaseline ι)

/-! ### Local labels and local guides -/

/-- The local labels of a repainting: the final label `B` and the values of the starting guide
within sup distance `n` of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), “An auxiliary uses only the labels of the
local edge and point diagrams”, `06-geometry.tex:585–596`. -/
def localLabels : Set ι :=
  insert R.finalLabel (R.guide '' thickening R.n (closedSquare R.n))

/-- A guide is local over the base guide `b` if it takes only local labels within sup distance
`n` of the closed square and agrees with `b` outside the `n / 2`-neighborhood of the closed
square. The bases are the starting main guide and the uniform auxiliary guide `C_e`.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:227–241, 585–596`. -/
def IsLocalGuide (b g : ℝ × ℝ → ι) : Prop :=
  (∀ p ∈ thickening R.n (closedSquare R.n), g p ∈ R.localLabels) ∧
    ∀ p ∉ thickening (R.n / 2) (closedSquare R.n), g p = b p

theorem finalLabel_mem_localLabels : R.finalLabel ∈ R.localLabels :=
  mem_insert _ _

theorem guide_mem_localLabels {p : ℝ × ℝ} (hp : p ∈ thickening R.n (closedSquare R.n)) :
    R.guide p ∈ R.localLabels :=
  mem_insert_of_mem _ (mem_image_of_mem _ hp)

/-- The old label `A` is a local label. -/
theorem oldLabel_mem_localLabels : R.oldLabel ∈ R.localLabels := by
  have hn := R.n_pos
  have hp : (R.n / 2, R.n / 2) ∈ openSquare R.n :=
    mem_openSquare.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← R.guide_openSquare _ hp]
  exact R.guide_mem_localLabels
    (self_subset_thickening hn _ (openSquare_subset_closedSquare _ hp))

/-- The label `C_e` across an edge is a local label.

Source: Polynomial-PEPS manuscript (Sept 24 2026), “its uniform initial owner `C` is the actual
neighboring-block owner”, `06-geometry.tex:590–592`. -/
theorem nbrLabel_mem_localLabels (e : SquareEdge) : R.nbrLabel e ∈ R.localLabels := by
  have hn := R.n_pos
  have hp : e.point R.n (R.n / 2) (-(R.n / 2)) ∈ edgeNeighbor R.n e := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [par_point, nor_point] <;> linarith
  rw [← R.guide_edgeNeighbor e _ hp]
  refine R.guide_mem_localLabels (mem_thickening_iff.2
    ⟨_, e.point_mem_closedSquare (s := R.n / 2) (by linarith) (by linarith), ?_⟩)
  rw [SquareEdge.dist_eq R.n e, par_point, par_point, nor_point, nor_point, sub_self, abs_zero,
    sub_zero, abs_neg, abs_of_pos (half_pos hn)]
  exact max_lt hn (half_lt_self hn)

/-- Every value of a normal word of an edge construction is a local label. -/
theorem edgeWords_mem_localLabels {e : SquareEdge} {W : ℝ → ι}
    (hW : W ∈ edgeWords R.oldLabel R.finalLabel (R.nbrLabel e)) (x : ℝ) :
    W x ∈ R.localLabels := by
  rcases edgeWords_mem _ _ _ hW x with h | h | h <;> rw [h]
  · exact R.oldLabel_mem_localLabels
  · exact R.finalLabel_mem_localLabels
  · exact R.nbrLabel_mem_localLabels e

/-- The starting main guide is local over itself. -/
theorem isLocalGuide_guide : R.IsLocalGuide R.guide R.guide :=
  ⟨fun _ hp => R.guide_mem_localLabels hp, fun _ _ => rfl⟩

/-- The fresh auxiliary guide, uniform at `C_e`, is local over itself.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:187–189`. -/
theorem isLocalGuide_const (e : SquareEdge) :
    R.IsLocalGuide (fun _ => R.nbrLabel e) (fun _ => R.nbrLabel e) :=
  ⟨fun _ _ => R.nbrLabel_mem_localLabels e, fun _ _ => rfl⟩

variable {R}

/-- Changing a local guide on a set inside the `n / 2`-neighborhood to local labels gives a local
guide over the same base. -/
theorem IsLocalGuide.update {b g g' : ℝ × ℝ → ι} (hg : R.IsLocalGuide b g) {U : Set (ℝ × ℝ)}
    (hU : U ⊆ thickening (R.n / 2) (closedSquare R.n)) (hmem : ∀ p ∈ U, g' p ∈ R.localLabels)
    (hoff : ∀ p ∉ U, g' p = g p) : R.IsLocalGuide b g' := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hpU : p ∈ U
    · exact hmem p hpU
    · rw [hoff p hpU]
      exact hg.1 p hp
  · rw [hoff p fun h => hp (hU h)]
    exact hg.2 p hp

/-- **Homogenization.** Homogenizing a local guide to a local label on a set inside the
`n / 2`-neighborhood of the square, as the point treatment does with the surrounding label `P∘`
on the treated squares, gives a local guide over the same base.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:330–340`. -/
theorem IsLocalGuide.homogenize {b g : ℝ × ℝ → ι} (hg : R.IsLocalGuide b g)
    {U : Set (ℝ × ℝ)} (hU : U ⊆ thickening (R.n / 2) (closedSquare R.n)) {P : ι}
    (hP : P ∈ R.localLabels) : R.IsLocalGuide b (TNLean.PEPS.Approximation.homogenize U P g) :=
  hg.update hU (fun _ hp => by rw [homogenize_of_mem hp]; exact hP)
    fun _ hp => homogenize_of_notMem hp

open Classical in
/-- **Exchange.** Replacing a local guide over `b` by a local guide over another base `b'` on a set
`Y` inside the `n / 2`-neighborhood of the square, as the lens exchange does between the main and
the auxiliary sheet on the lens, gives a local guide over `b`. The two sheets need not share a
base: each keeps its own outside the neighborhood.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:198–212, 341–343`. -/
theorem IsLocalGuide.piecewise {b b' g g' : ℝ × ℝ → ι} (hg : R.IsLocalGuide b g)
    (hg' : R.IsLocalGuide b' g') {Y : Set (ℝ × ℝ)}
    (hY : Y ⊆ thickening (R.n / 2) (closedSquare R.n)) :
    R.IsLocalGuide b fun p => if p ∈ Y then g' p else g p :=
  hg.update hY
    (fun p hp => by
      rw [ite_eq_left hp]
      exact hg'.1 p (thickening_mono (half_le_self R.n_pos.le) _ (hY hp)))
    fun _ hp => ite_eq_right hp

/-- A band update of a local guide by a word with local labels is local over the same base. -/
theorem IsLocalGuide.bandUpdate {b g : ℝ × ℝ → ι} (hg : R.IsLocalGuide b g) (e : SquareEdge)
    {W : ℝ → ι} (hW : ∀ x, W x ∈ R.localLabels) :
    R.IsLocalGuide b (TNLean.PEPS.Approximation.bandUpdate R.n e W g) :=
  hg.update (edgeBand_subset_thickening R.n_pos e)
    (fun p hp => by rw [bandUpdate_of_mem hp]; exact hW _) fun _ hp => bandUpdate_of_notMem hp

/-- **Changed sets are local.** Two local guides over one base differ only inside the
`n / 2`-neighborhood of the closed square.

Source: Polynomial-PEPS manuscript (Sept 24 2026), “On the affected footprints those blocks lie at
distance `O(n)` from the repainted square”, `06-geometry.tex:227–241, 585–589`. -/
theorem IsLocalGuide.changed_subset {b g₁ g₂ : ℝ × ℝ → ι} (h₁ : R.IsLocalGuide b g₁)
    (h₂ : R.IsLocalGuide b g₂) :
    {p | g₁ p ≠ g₂ p} ⊆ thickening (R.n / 2) (closedSquare R.n) := by
  intro p hp
  by_contra h
  exact hp ((h₁.2 p h).trans (h₂.2 p h).symm)

variable (R)

/-! ### The guides of the schedule -/

/-- The guide after the central birth is local over the starting guide.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:155–160`. -/
theorem isLocalGuide_centralGuide : R.IsLocalGuide R.guide R.centralGuide :=
  R.isLocalGuide_guide.update
    ((centralRegion_subset_openSquare R.n).trans
      ((openSquare_subset_closedSquare R.n).trans
        (self_subset_thickening (half_pos R.n_pos) _)))
    (fun p hp => by rw [R.centralGuide_of_mem hp]; exact R.finalLabel_mem_localLabels)
    fun _ hp => R.centralGuide_of_notMem hp

/-- Every completed guide is local over the starting guide.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:219–241`. -/
theorem isLocalGuide_completedGuide (E : List SquareEdge) :
    R.IsLocalGuide R.guide (R.completedGuide E) := by
  induction E with
  | nil => exact R.isLocalGuide_centralGuide
  | cons e E ih =>
    refine ih.bandUpdate e fun x => R.edgeWords_mem_localLabels (e := e) ?_ x
    exact Or.inr ⟨mainDeathB R.finalLabel (R.nbrLabel e), by simp [edgeOperations], Or.inr
      (Or.inl rfl)⟩

/-- **Main guides.** Every main guide of an edge construction, with any of its normal words, is
local over the starting guide.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:161–221, 585–596`. -/
theorem isLocalGuide_mainGuide (E : List SquareEdge) (e : SquareEdge) {W : ℝ → ι}
    (hW : W ∈ edgeWords R.oldLabel R.finalLabel (R.nbrLabel e)) :
    R.IsLocalGuide R.guide (R.mainGuide E e W) :=
  (R.isLocalGuide_completedGuide E).bandUpdate e (R.edgeWords_mem_localLabels hW)

/-- **Auxiliary guides.** Every auxiliary guide of an edge construction, with any of its normal
words, is local over the uniform guide `C_e`.

Source: Polynomial-PEPS manuscript (Sept 24 2026), “An auxiliary uses only the labels of the
local edge and point diagrams; its uniform initial owner `C` is the actual neighboring-block
owner”, `06-geometry.tex:187–197, 590–592`. -/
theorem isLocalGuide_auxGuide (e : SquareEdge) {W : ℝ → ι}
    (hW : W ∈ edgeWords R.oldLabel R.finalLabel (R.nbrLabel e)) :
    R.IsLocalGuide (fun _ => R.nbrLabel e) (R.auxGuide e W) :=
  (R.isLocalGuide_const e).bandUpdate e (R.edgeWords_mem_localLabels hW)

/-- The treated main guide of an exchange, homogenized to `C_e` near the endpoints of `e`, is
local over the starting guide for `t ≤ n / 2`.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:334–343`. -/
theorem isLocalGuide_treatedStartMain {t : ℝ} (ht : t ≤ R.n / 2) (E : List SquareEdge)
    (e : SquareEdge) : R.IsLocalGuide R.guide (R.treatedStartMain t E e) :=
  (R.isLocalGuide_mainGuide E e (mem_insert _ _)).homogenize
    (edgeTreated_subset_thickening R.n_pos ht e) (R.nbrLabel_mem_localLabels e)

/-- The treated auxiliary guide of an exchange, homogenized to `C_e` near the endpoints of `e`,
is local over the uniform guide `C_e` for `t ≤ n / 2`.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:334–343`. -/
theorem isLocalGuide_treatedAux {t : ℝ} (ht : t ≤ R.n / 2) (e : SquareEdge) :
    R.IsLocalGuide (fun _ => R.nbrLabel e) (R.treatedAux t e) := by
  refine (R.isLocalGuide_auxGuide e ?_).homogenize (edgeTreated_subset_thickening R.n_pos ht e)
    (R.nbrLabel_mem_localLabels e)
  exact Or.inr ⟨auxBirthC R.oldLabel R.finalLabel (R.nbrLabel e), by simp [edgeOperations],
    Or.inr (Or.inl rfl)⟩

open Classical in
/-- **The exchanged main guide.** After the lens exchange along `e` the main sheet carries the
treated auxiliary guide on the lens and the treated main guide elsewhere; for `t ≤ n / 2` it is
local over the starting guide.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:198–212, 341–343`. -/
theorem isLocalGuide_exchangedMain {t : ℝ} (ht : t ≤ R.n / 2) (E : List SquareEdge)
    (e : SquareEdge) :
    R.IsLocalGuide R.guide fun p =>
      if p ∈ edgeLens R.n e then R.treatedAux t e p else R.treatedStartMain t E e p :=
  (R.isLocalGuide_treatedStartMain ht E e).piecewise (R.isLocalGuide_treatedAux ht e)
    (edgeLens_subset_thickening R.n_pos e)

open Classical in
/-- **The exchanged auxiliary guide.** After the lens exchange along `e` the auxiliary sheet
carries the treated main guide on the lens and the treated auxiliary guide elsewhere; for
`t ≤ n / 2` it is local over the uniform guide `C_e`.

Source: Polynomial-PEPS manuscript (Sept 24 2026), `06-geometry.tex:198–212, 341–343`. -/
theorem isLocalGuide_exchangedAux {t : ℝ} (ht : t ≤ R.n / 2) (E : List SquareEdge)
    (e : SquareEdge) :
    R.IsLocalGuide (fun _ => R.nbrLabel e) fun p =>
      if p ∈ edgeLens R.n e then R.treatedStartMain t E e p else R.treatedAux t e p :=
  (R.isLocalGuide_treatedAux ht e).piecewise (R.isLocalGuide_treatedStartMain ht E e)
    (edgeLens_subset_thickening R.n_pos e)

end RepaintingBaseline

end TNLean.PEPS.Approximation
