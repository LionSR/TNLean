/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Guides.DyadicFootprintScaling
public import TNLean.PEPS.Approximation.FrameChanges.GuideFrameRewrite
public import TNLean.PEPS.Approximation.Guides.DyadicGuideReadings
public import TNLean.PEPS.Approximation.Guides.DyadicUnmodifiedVertices
import TNLean.PEPS.Approximation.FrameChanges.LocalRewrite
import TNLean.PEPS.Approximation.Guides.DyadicRimPatterns
import TNLean.PEPS.Approximation.Guides.DyadicSampledGuides

/-!
# The point treatment of a mark as a local rewrite

A point treatment homogenizes an unmodified guide of the repainting of a block to one label on the
open square of radius `t` about a further grid corner `Q₀` (`06-geometry.tex`, lines 328–339),
and rewrites the frame by one small-patch rewrite over the treated square (lines 481–505); the
removal of the treatment is the reverse rewrite. Every
true vertex of the reading of a treated guide is within `t` of `Q₀` or at distance at least
`n - t` from it (`dist_le_or_le_dist_of_isTrueVertex_homogenize`), so the hole centers split as
in the local rewrite (`exists_local_planeConditions`), with `B = {Q₀}`, `ρ₁ = t`,
`ρ = t + 2 r` and `ρ₂ = n - t` (`exists_pointTreatment_planeConditions`).

## Main results

* `Approximation.dist_le_or_le_dist_of_isTrueVertex_homogenize`.
* `Approximation.exists_pointTreatment_planeConditions`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), §7, `06-geometry.tex`: the point treatments
  (lines 328–339), the rim patterns (lines 341–351), the point-treatment covers (lines 481–505);
  Lemma 6.3 `lem:small-rewrite`, `05-frames.tex`, lines 188–218.
-/

@[expose] public section

open Set Metric Filter Topology

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame

/-- **The true vertices of a treated guide near a mark.** Let `2 t < n`. Every true vertex of an
unmodified guide of the repainting of a block, homogenized on the open squares of radius `t`
about the grid corners of a finite set `M`, is within `t` of a given grid corner `Q₀` or at
distance at least `n - t` from it.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 330–347. -/
theorem dist_le_or_le_dist_of_isTrueVertex_homogenize {κ : Type*} {n t : ℝ} (hn : 0 < n)
    (ht : 0 ≤ t) (htn : 2 * t < n) {lab : ℤ × ℤ → κ} {S : ℤ × ℤ} {B : κ} {g : ℝ × ℝ → κ}
    (hg : (blockBaseline hn lab S B).IsUnmodifiedGuide g) (M : Finset (ℤ × ℤ)) (P : κ)
    (Q₀ : ℤ × ℤ) {c : ℝ × ℝ} (h : IsTrueVertex (homogenize (⋃ Q ∈ M, ball (blockCorner n Q) t)
      P (shiftGuide (blockCorner n S) g)) c) :
    dist c (blockCorner n Q₀) ≤ t ∨ n - t ≤ dist c (blockCorner n Q₀) := by
  rcases isTrueVertex_homogenize_cases hn htn hg M P h with ⟨Q, rfl⟩ | ⟨Q, -, hc⟩
  · by_cases hQ : Q = Q₀
    · subst hQ
      left
      rw [dist_self]
      exact ht
    · right
      linarith [le_dist_blockCorner_of_ne hn hQ]
  · have hct := dist_of_mem_rimPattern ht hc
    by_cases hQ : Q = Q₀
    · subst hQ
      exact Or.inl hct.le
    · right
      have := le_dist_blockCorner_of_ne hn hQ
      linarith [dist_triangle (blockCorner n Q) c (blockCorner n Q₀), dist_comm c (blockCorner n Q)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {pos : ι → ℝ × ℝ} {κ Party : Type}

/-- **The setting of a point treatment.** The function `g` is an unmodified guide of the
repainting of the block `S` of side `n`, and `g₁`, `g₂` are the readings along `v` of `g`
homogenized to `L₀` on the open squares of radius `t` about the grid corners of `M₁` and of `M₂`,
two sets that differ at most at `Q₀` (a treatment adds `Q₀`, its removal removes it). The finite
sets `V`, `V'` consist of true vertices of `g₁`, `g₂` and have the same points at distance at least
`n - t` from `Q₀`. The holes have radius `r` and are pairwise disjoint, the patches have radius `u`,
with `2 t + 6 r + 3 u < n`, and `g₁` and `g₂` satisfy the two-owner condition for footprints of
radius `2 u` in a set `W` containing the ball of radius `t + 2 r + 3 u` about `Q₀`, outside the
open inner holes at sets of centers `H ⊆ V` and `H' ⊆ V'`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 328–339 and 481–505. -/
structure PointTreatmentSetting {n : ℝ} (hn : 0 < n) (t r u : ℝ) (lab : ℤ × ℤ → κ) (S : ℤ × ℤ)
    (B : κ) (g : ℝ × ℝ → κ) (M₁ M₂ : Finset (ℤ × ℤ)) (Q₀ : ℤ × ℤ) (L₀ : κ) (v : ℝ × ℝ)
    (g₁ g₂ : ℝ × ℝ → κ) (V V' : Finset (ℝ × ℝ)) (hole patch : ℝ × ℝ → SquarePatch pos q)
    (W H H' : Set (ℝ × ℝ)) : Prop where
  square_pos : 0 < t
  hole_pos : 0 < r
  radius_pos : 0 < u
  separation : 2 * t + 6 * r + 3 * u < n
  guide : (blockBaseline hn lab S B).IsUnmodifiedGuide g
  marks : ∀ Q, Q ≠ Q₀ → (Q ∈ M₁ ↔ Q ∈ M₂)
  reading₁ : IsDisplacedReading g₁ (homogenize (⋃ Q ∈ M₁, ball (blockCorner n Q) t) L₀
    (shiftGuide (blockCorner n S) g)) v
  reading₂ : IsDisplacedReading g₂ (homogenize (⋃ Q ∈ M₂, ball (blockCorner n Q) t) L₀
    (shiftGuide (blockCorner n S) g)) v
  isTrueVertex₁ : ∀ c ∈ V, IsTrueVertex g₁ c
  isTrueVertex₂ : ∀ c ∈ V', IsTrueVertex g₂ c
  mem_iff : ∀ c, n - t ≤ dist c (blockCorner n Q₀) → (c ∈ V ↔ c ∈ V')
  hole_eq : ∀ z, (hole z).center = z ∧ (hole z).scale = r
  patch_eq : ∀ z, (patch z).center = z ∧ (patch z).scale = u
  pairwise₁ : (V : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (hole z).outer (hole z').outer
  pairwise₂ : (V' : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (hole z).outer (hole z').outer
  ball_subset : closedBall (blockCorner n Q₀) (t + 2 * r + 3 * u) ⊆ W
  centers₁ : ∀ c ∈ H, c ∈ V
  centers₂ : ∀ c ∈ H', c ∈ V'
  twoOwners₁ : HasTwoOwnerFootprints g₁ W H r (2 * u)
  twoOwners₂ : HasTwoOwnerFootprints g₂ W H' r (2 * u)

/-- **The point treatment satisfies the plane conditions of Lemma 6.3.** In the setting
`PointTreatmentSetting`, suppose that the list `P` contains the owners in the ball of radius
`t + 2 r + 3 u` about `Q₀` and the tag holders at the centers within `t` of `Q₀`. Then
there is a rewrite from the frame of `g₁` with holes at `V` to the frame of `g₂` with holes at
`V'`, with patches on a net over the ball of radius `t + 2 r` about `Q₀`, satisfying the plane
conditions of Lemma 6.3; it has at most `(2 (t + 2 r + u) / u + 1)²` patches.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 328–339 and 481–505; Lemma 6.3
`lem:small-rewrite`, `05-frames.tex`, lines 188–207. -/
theorem exists_pointTreatment_planeConditions {n t r u : ℝ} {hn : 0 < n} {lab : ℤ × ℤ → κ}
    {S : ℤ × ℤ} {B : κ} {g : ℝ × ℝ → κ} {M₁ M₂ : Finset (ℤ × ℤ)} {Q₀ : ℤ × ℤ} {L₀ : κ}
    {v : ℝ × ℝ} {g₁ g₂ : ℝ × ℝ → κ} {V V' : Finset (ℝ × ℝ)}
    {hole patch : ℝ × ℝ → SquarePatch pos q} {W H H' : Set (ℝ × ℝ)}
    (hT : PointTreatmentSetting hn t r u lab S B g M₁ M₂ Q₀ L₀ v g₁ g₂ V V' hole patch W H H')
    (own : κ → Party) (ph : κ) (rank : κ → ℕ) (P : Finset Party)
    (hP : ∀ p, dist p (blockCorner n Q₀) ≤ t + 2 * r + 3 * u →
      own (g₁ p) ∈ P ∧ own (g₂ p) ∈ P)
    (hPt : ∀ a ∈ V, dist a (blockCorner n Q₀) ≤ t → own (tagHolder rank g₁ ph a) ∈ P)
    (hPt' : ∀ a ∈ V', dist a (blockCorner n Q₀) ≤ t → own (tagHolder rank g₂ ph a) ∈ P) :
    ∃ G : GuideFrameRewrite pos q κ Party, G.PlaneConditions ∧ G.old = g₁ ∧ G.new = g₂ ∧
      G.own = own ∧ G.ph = ph ∧ G.rank = rank ∧ G.holeOld = hole ∧ G.holeNew = hole ∧
      G.patch = patch ∧ G.parties = P ∧ G.untouched ∪ G.oldAffected = V ∧
      G.untouched ∪ G.newAffected = V' ∧
      (∀ a ∈ G.oldAffected, dist a (blockCorner n Q₀) ≤ t) ∧
      (∀ a ∈ G.newAffected, dist a (blockCorner n Q₀) ≤ t) ∧
      (G.centers.card : ℝ) ≤ (2 * (t + 2 * r + u) / u + 1) ^ 2 := by
  obtain ⟨ht, hr, hu, hsep, hg, hM, hg₁, hg₂, hV, hV', hVV', hhole, hpatch, hpV, hpV', hW, hH, hH',
    htwo, htwo'⟩ := hT
  have htn : 2 * t < n := by linarith
  have hsplit : ∀ {g' : ℝ × ℝ → κ} (M' : Finset (ℤ × ℤ)),
      IsDisplacedReading g' (homogenize (⋃ Q ∈ M', ball (blockCorner n Q) t) L₀
        (shiftGuide (blockCorner n S) g)) v → ∀ c, IsTrueVertex g' c →
      dist c (blockCorner n Q₀) ≤ t ∨ n - t ≤ dist c (blockCorner n Q₀) :=
    fun M' hr c hc => dist_le_or_le_dist_of_isTrueVertex_homogenize hn ht.le htn hg M' L₀ Q₀
      (hr.isTrueVertex hc)
  have hchange : ∀ p, t < dist p (blockCorner n Q₀) → g₁ p = g₂ p := by
    intro p hp
    by_contra hne
    have hcl := hg₁.ne_subset_closure hg₂ hne
    have hsub : {x | homogenize (⋃ Q ∈ M₁, ball (blockCorner n Q) t) L₀
        (shiftGuide (blockCorner n S) g) x ≠ homogenize (⋃ Q ∈ M₂,
          ball (blockCorner n Q) t) L₀ (shiftGuide (blockCorner n S) g) x} ⊆
        closedBall (blockCorner n Q₀) t := by
      intro x hx
      by_contra hxc
      have hxb : x ∉ ball (blockCorner n Q₀) t := fun h => hxc (ball_subset_closedBall h)
      refine hx ?_
      have hiff : x ∈ (⋃ Q ∈ M₁, ball (blockCorner n Q) t) ↔
          x ∈ (⋃ Q ∈ M₂, ball (blockCorner n Q) t) := by
        simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨Q, hQ, h⟩
          have hQ₀ : Q ≠ Q₀ := fun e => hxb (e ▸ h)
          exact ⟨Q, (hM Q hQ₀).1 hQ, h⟩
        · rintro ⟨Q, hQ, h⟩
          have hQ₀ : Q ≠ Q₀ := fun e => hxb (e ▸ h)
          exact ⟨Q, (hM Q hQ₀).2 hQ, h⟩
      by_cases hx₁ : x ∈ (⋃ Q ∈ M₁, ball (blockCorner n Q) t)
      · rw [homogenize_of_mem hx₁, homogenize_of_mem (hiff.1 hx₁)]
      · rw [homogenize_of_notMem hx₁, homogenize_of_notMem (fun h => hx₁ (hiff.2 h))]
    have := closure_minimal hsub isClosed_closedBall hcl
    exact (not_le.2 hp) (mem_closedBall.1 this)
  have hW' : ∀ p, ∀ b ∈ ({blockCorner n Q₀} : Set (ℝ × ℝ)), dist p b < t + 2 * r + 3 * u → p ∈ W :=
    fun p b hb hp => hW (mem_closedBall.2 (hb ▸ hp.le))
  obtain ⟨G, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ :=
    exists_local_planeConditions (B := {blockCorner n Q₀}) (o := blockCorner n Q₀)
      (m := t + 2 * r) (ρ := t + 2 * r) (ρ₁ := t) (ρ₂ := n - t) (g := g₁) (g' := g₂)
      (V := V) (V' := V') (holeOld := hole) (holeNew := hole) hr hu (by positivity)
      (fun p b hb hp => hb ▸ hp) le_rfl (by linarith)
      (fun p hp => ⟨_, rfl, by by_contra h; exact hp (hchange p (by linarith))⟩) own ph rank
      (fun z => ⟨(hhole z).1, (hhole z).1⟩) (fun z => ⟨(hhole z).2.le, (hhole z).2.le⟩) hpatch
      (fun c hc => (hsplit M₁ hg₁ c (hV c hc)).imp (fun h => ⟨_, rfl, h⟩)
        fun h => ⟨fun b hb => hb ▸ h, (hVV' c h).1 hc, rfl⟩)
      (fun c hc => (hsplit _ hg₂ c (hV' c hc)).imp (fun h => ⟨_, rfl, h⟩) fun h => (hVV' c h).2 hc)
      hpV hpV' (htwo.nearSet hW' hH fun z => (hhole z).2)
      (htwo'.nearSet hW' hH' fun z => (hhole z).2) P
      (fun p b hb hp => hP p (hb ▸ hp.le)) (fun a ha b hb h => hPt a ha (hb ▸ h))
      (fun a ha b hb h => hPt' a ha (hb ▸ h))
  refine ⟨G, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, fun a ha => ?_, fun a ha => ?_, h₁₄⟩
  · obtain ⟨-, b, rfl, h⟩ := h₁₂ a ha
    exact h
  · obtain ⟨-, b, rfl, h⟩ := h₁₃ a ha
    exact h

end TNLean.PEPS.Approximation
