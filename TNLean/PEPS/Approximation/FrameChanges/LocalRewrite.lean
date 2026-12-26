/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Guides.DyadicFootprintScaling
public import TNLean.PEPS.Approximation.FrameChanges.GuideFrameRewrite
import TNLean.PEPS.Approximation.Guides.DyadicSmallPatchCovers

/-!
# Local small-patch rewrites between frames of guides

The direct repaintings, the resizes and the point treatments of the protocol of Proposition 7.1
each change a frame of a guide near a bounded set `B`: a closed block or a grid corner. This file
checks the plane conditions of Lemma 6.3 (`GuideFrameRewrite.PlaneConditions`) once for such
rewrites (`exists_local_planeConditions`). The two guides agree at distance more than `ρ` from `B`;
the hole centers are either within `ρ₁` of `B` (affected) or at distance at least `ρ₂` from it
(untouched), the untouched holes being the same in the two frames; the holes have radii at most `R`
and the patches, on a fine net over the points within `ρ` of `B`, have radius `u`; and
`ρ₁ + 2 R ≤ ρ` and `ρ + 3 u + 2 R < ρ₂`, so the affected outer holes are covered and the outer patch
squares avoid the untouched outer holes.

## Main results

* `Approximation.exists_local_planeConditions`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), §7, `06-geometry.tex`: the point-treatment
  covers (lines 481–505), the direct repainting (lines 507–527), the hole resizing (lines 529–541);
  Lemma 6.3 `lem:small-rewrite`, `05-frames.tex`, lines 188–218.
-/

@[expose] public section

open Set Metric Filter Topology

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {pos : ι → ℝ × ℝ} {κ Party : Type}

/-- Holes of radius at most `R` at corners of a grid of side `N > 4 R` have pairwise disjoint
outer squares. -/
theorem pairwise_disjoint_outer_of_blockCorner {N R : ℝ} (hN : 0 < N) (hR : 4 * R < N)
    {V : Finset (ℝ × ℝ)} (hV : ∀ c ∈ V, ∃ Q, c = blockCorner N Q)
    {hole : ℝ × ℝ → SquarePatch pos q} (hcenter : ∀ z, (hole z).center = z)
    (hscale : ∀ z, (hole z).scale ≤ R) :
    (V : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (hole z).outer (hole z').outer := by
  intro z hz z' hz' hne
  obtain ⟨Q, rfl⟩ := hV z hz
  obtain ⟨Q', rfl⟩ := hV z' hz'
  refine disjoint_outer_of_disjoint_closedBall ?_
  rw [hcenter, hcenter]
  exact closedBall_disjoint_closedBall (by
    linarith [le_dist_blockCorner_of_ne hN fun h : Q = Q' => hne (h ▸ rfl),
      hscale (blockCorner N Q), hscale (blockCorner N Q')])

/-- **The two-owner condition of a frame near a set.** Among any three points of a footprint of
radius `2 u`, within `s` of a point of `B` and outside the open inner holes at `V`, two carry the
same label of `g`. -/
def HasTwoOwnersNearSet (g : ℝ × ℝ → κ) (B : Set (ℝ × ℝ)) (s u : ℝ) (V : Finset (ℝ × ℝ))
    (hole : ℝ × ℝ → SquarePatch pos q) : Prop :=
  ∀ z p₁ p₂ p₃ : ℝ × ℝ, (∀ p ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)), dist p z ≤ 2 * u ∧
    (∃ b ∈ B, dist p b < s) ∧ ∀ c ∈ V, (hole c).scale ≤ dist p c) →
    g p₁ = g p₂ ∨ g p₁ = g p₃ ∨ g p₂ = g p₃

theorem HasTwoOwnerFootprints.nearSet {g : ℝ × ℝ → κ} {W H B : Set (ℝ × ℝ)} {r s u : ℝ}
    {V : Finset (ℝ × ℝ)} {hole : ℝ × ℝ → SquarePatch pos q}
    (h : HasTwoOwnerFootprints g W H r (2 * u)) (hW : ∀ p, ∀ b ∈ B, dist p b < s → p ∈ W)
    (hH : ∀ c ∈ H, c ∈ V) (hscale : ∀ z, (hole z).scale = r) :
    HasTwoOwnersNearSet g B s u V hole := by
  intro z p₁ p₂ p₃ hp
  have mem : ∀ p ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)),
      p ∈ (closedBall z (2 * u) ∩ W) \ ⋃ c ∈ H, ball c r := by
    intro p hpm
    obtain ⟨h1, ⟨b, hb, hpb⟩, h2⟩ := hp p hpm
    refine ⟨⟨mem_closedBall.2 h1, hW p b hb hpb⟩, ?_⟩
    simp only [mem_iUnion, mem_ball, not_exists, not_lt]
    exact fun c hc => hscale c ▸ h2 c (hH c hc)
  exact h z p₁ p₂ p₃ (mem p₁ (by simp)) (mem p₂ (by simp)) (mem p₃ (by simp))

/-- **A local rewrite satisfies the plane conditions of Lemma 6.3.** Let `B` be a set whose points
within `ρ` lie within `m` of a point `o`. Let the guides `g` and `g'` agree at every point at
distance more than `ρ` from `B`, and let `V`, `V'` be finite sets of hole centers, with pairwise
disjoint outer hole squares, each center within `ρ₁` of `B` or at distance at least `ρ₂` from it,
the far centers and their holes being the same in the two frames. Let the holes have radii at most
`R` and the patches radius `u`, with `ρ₁ + 2 R ≤ ρ` and `ρ + 3 u + 2 R < ρ₂`. Suppose that both
frames satisfy the two-owner condition for footprints of radius `2 u` within `ρ + 3 u` of `B`, and
that the list `P` contains the owners there and the tag holders at the near centers. Then there is
a rewrite from the frame of `g` with holes at `V` to the frame of `g'` with holes at `V'`, with the
far holes untouched, the near holes affected, patches on a net over the points within `ρ` of `B`,
and specified parties `P`, satisfying the plane conditions of Lemma 6.3. It has at most
`(2 (m + u) / u + 1)²` patches.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 481–541; Lemma 6.3 `lem:small-rewrite`,
`05-frames.tex`, lines 188–207. -/
theorem exists_local_planeConditions {B : Set (ℝ × ℝ)} {o : ℝ × ℝ} {m ρ ρ₁ ρ₂ R u : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hm : 0 ≤ m) (hB : ∀ p, ∀ b ∈ B, dist p b ≤ ρ → dist p o ≤ m)
    (hρ : ρ₁ + 2 * R ≤ ρ) (hsep : ρ + 3 * u + 2 * R < ρ₂) {g g' : ℝ × ℝ → κ}
    (hchange : ∀ p, g p ≠ g' p → ∃ b ∈ B, dist p b ≤ ρ) (own : κ → Party) (ph : κ) (rank : κ → ℕ)
    {V V' : Finset (ℝ × ℝ)} {holeOld holeNew patch : ℝ × ℝ → SquarePatch pos q}
    (hcenter : ∀ z, (holeOld z).center = z ∧ (holeNew z).center = z)
    (hscale : ∀ z, (holeOld z).scale ≤ R ∧ (holeNew z).scale ≤ R)
    (hpatch : ∀ z, (patch z).center = z ∧ (patch z).scale = u)
    (hV : ∀ c ∈ V, (∃ b ∈ B, dist c b ≤ ρ₁) ∨
      ((∀ b ∈ B, ρ₂ ≤ dist c b) ∧ c ∈ V' ∧ holeOld c = holeNew c))
    (hV' : ∀ c ∈ V', (∃ b ∈ B, dist c b ≤ ρ₁) ∨ c ∈ V)
    (hpV : (V : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (holeOld z).outer (holeOld z').outer)
    (hpV' : (V' : Set (ℝ × ℝ)).Pairwise fun z z' => Disjoint (holeNew z).outer (holeNew z').outer)
    (htwo : HasTwoOwnersNearSet g B (ρ + 3 * u) u V holeOld)
    (htwo' : HasTwoOwnersNearSet g' B (ρ + 3 * u) u V' holeNew) (P : Finset Party)
    (hP : ∀ p, ∀ b ∈ B, dist p b < ρ + 3 * u → own (g p) ∈ P ∧ own (g' p) ∈ P)
    (hPt : ∀ a ∈ V, ∀ b ∈ B, dist a b ≤ ρ₁ → own (tagHolder rank g ph a) ∈ P)
    (hPt' : ∀ a ∈ V', ∀ b ∈ B, dist a b ≤ ρ₁ → own (tagHolder rank g' ph a) ∈ P) :
    ∃ G : GuideFrameRewrite pos q κ Party, G.PlaneConditions ∧ G.old = g ∧ G.new = g' ∧
      G.own = own ∧ G.ph = ph ∧ G.rank = rank ∧ G.holeOld = holeOld ∧ G.holeNew = holeNew ∧
      G.patch = patch ∧ G.parties = P ∧ G.untouched ∪ G.oldAffected = V ∧
      G.untouched ∪ G.newAffected = V' ∧ (∀ a ∈ G.oldAffected, a ∈ V ∧ ∃ b ∈ B, dist a b ≤ ρ₁) ∧
      (∀ a ∈ G.newAffected, a ∈ V' ∧ ∃ b ∈ B, dist a b ≤ ρ₁) ∧
      (G.centers.card : ℝ) ≤ (2 * (m + u) / u + 1) ^ 2 := by
  classical
  obtain ⟨s, hcard, hcov, hnear⟩ := exists_netCover hu hm
    (K := {p | ∃ b ∈ B, dist p b ≤ ρ}) fun p ⟨b, hb, hp⟩ => mem_closedBall.2 (hB p b hb hp)
  set U := V.filter fun c => ¬∃ b ∈ B, dist c b ≤ ρ₁
  set A := V.filter fun c => ∃ b ∈ B, dist c b ≤ ρ₁
  set A' := V'.filter fun c => ∃ b ∈ B, dist c b ≤ ρ₁
  have hU : ∀ c ∈ U, (∀ b ∈ B, ρ₂ ≤ dist c b) ∧ c ∈ V' ∧ holeOld c = holeNew c := fun c hc =>
    (hV c (Finset.mem_filter.1 hc).1).resolve_left (Finset.mem_filter.1 hc).2
  have hUA : U ∪ A = V := by rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq _ V
  have hUA' : U ∪ A' = V' := by
    ext c
    by_cases hc : ∃ b ∈ B, dist c b ≤ ρ₁
    · simp only [Finset.mem_union, Finset.mem_filter, U, A', hc, not_true, and_true, and_false,
        false_or]
    · simp only [Finset.mem_union, Finset.mem_filter, U, A', hc, not_false_eq_true, and_true,
        and_false, or_false]
      exact ⟨fun h => ((hV c h).resolve_left hc).2.1, fun h => (hV' c h).resolve_left hc⟩
  let G : GuideFrameRewrite pos q κ Party :=
    { old := g, new := g', own := own, ph := ph, rank := rank, untouched := U,
      oldAffected := A, newAffected := A', holeOld := holeOld, holeNew := holeNew,
      centers := s.image (blockCorner u), patch := patch, parties := P,
      disjoint_untouched_old := (Finset.disjoint_filter_filter_not V V _).symm
      disjoint_untouched_new := (Finset.disjoint_filter_filter_not V' V _).symm
      pairwise_old := by rw [hUA]; exact hpV
      pairwise_new := by rw [hUA']; exact hpV' }
  have hA : ∀ a ∈ A, a ∈ V ∧ ∃ b ∈ B, dist a b ≤ ρ₁ := fun a ha => Finset.mem_filter.1 ha
  have hA' : ∀ a ∈ A', a ∈ V' ∧ ∃ b ∈ B, dist a b ≤ ρ₁ := fun a ha => Finset.mem_filter.1 ha
  let outside (z : ℝ × ℝ) (V₀ : Finset (ℝ × ℝ)) (hole : ℝ × ℝ → SquarePatch pos q) : Set (ℝ × ℝ) :=
    {p | dist p (patch z).center ≤ 2 * (patch z).scale ∧
      ∀ c ∈ V₀, (hole c).scale ≤ dist p (hole c).center}
  have hcover := exists_mem_image_dist_le_scale hpatch hcov
  -- outer patch squares are within `ρ + 3 u` of `B`, affected outer holes within `ρ`
  have hpatchB : ∀ z ∈ G.centers, ∀ p, dist p (patch z).center ≤ 2 * (patch z).scale →
      ∃ b ∈ B, dist p b < ρ + 3 * u := by
    intro z hz p hp
    obtain ⟨y, ⟨b, hb, hyb⟩, hpy⟩ := exists_dist_lt_of_mem_image hpatch hnear z hz p hp
    exact ⟨b, hb, by linarith [dist_triangle p y b]⟩
  have hholeB : ∀ {h : SquarePatch pos q} {a : ℝ × ℝ}, h.center = a → h.scale ≤ R →
      (∃ b ∈ B, dist a b ≤ ρ₁) → ∀ p, dist p h.center ≤ 2 * h.scale → ∃ b ∈ B, dist p b ≤ ρ := by
    rintro h a rfl hs ⟨b, hb, hab⟩ p hp
    exact ⟨b, hb, by linarith [dist_triangle p h.center b]⟩
  have hfar : ∀ c ∈ U, ∀ p, (∃ b ∈ B, dist p b < ρ + 3 * u) →
      2 * (holeOld c).scale < dist p (holeOld c).center := by
    rintro c hc p ⟨b, hb, hp⟩
    rw [(hcenter c).1]
    linarith [(hU c hc).1 b hb, dist_triangle c p b, dist_comm c p, (hscale c).1]
  have hlt : ∀ {p}, (∃ b ∈ B, dist p b ≤ ρ) → ∃ b ∈ B, dist p b < ρ + 3 * u :=
    fun ⟨b, hb, hp⟩ => ⟨b, hb, by linarith⟩
  have hown : ∀ {g₀ : ℝ × ℝ → κ} {hole : ℝ × ℝ → SquarePatch pos q} {V₀ : Finset (ℝ × ℝ)},
      (∀ z, (hole z).center = z) → HasTwoOwnersNearSet g₀ B (ρ + 3 * u) u V₀ hole →
      ∀ z ∈ G.centers, ∀ p₁ ∈ outside z V₀ hole, ∀ p₂ ∈ outside z V₀ hole,
        ∀ p₃ ∈ outside z V₀ hole, g₀ p₁ = g₀ p₂ ∨ g₀ p₁ = g₀ p₃ ∨ g₀ p₂ = g₀ p₃ := by
    intro g₀ hole V₀ hc htw z hz p₁ h₁ p₂ h₂ p₃ h₃
    refine htw z p₁ p₂ p₃ fun p hp => ?_
    obtain ⟨h, h'⟩ : p ∈ outside z V₀ hole :=
      Set.insert_subset h₁ (Set.insert_subset h₂ (Set.singleton_subset_iff.2 h₃)) hp
    refine ⟨?_, hpatchB z hz p h, fun c hc' => by simpa only [hc] using h' c hc'⟩
    rwa [(hpatch z).1, (hpatch z).2] at h
  refine ⟨G, ⟨?_, fun z hz c hc p hp => hfar c hc p (hpatchB z hz p hp),
    fun a ha c hc p hp => hfar c hc p
      (hlt (hholeB (hcenter a).1 (hscale a).1 (hA a ha).2 p hp)),
    fun a ha c hc p hp => hfar c hc p
      (hlt (hholeB (hcenter a).2 (hscale a).2 (hA' a ha).2 p hp)),
    fun p hp => hcover p (hchange p fun e => hp (congrArg own e)),
    fun a ha p hp => hcover p (hholeB (hcenter a).1 (hscale a).1 (hA a ha).2 p hp),
    fun a ha p hp => hcover p (hholeB (hcenter a).2 (hscale a).2 (hA' a ha).2 p hp),
    hown (fun z => (hcenter z).1) (hUA.symm ▸ htwo),
    hown (fun z => (hcenter z).2) (hUA'.symm ▸ htwo'), ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hUA, hUA', hA, hA',
    (Nat.cast_le.2 Finset.card_image_le).trans hcard⟩
  · -- the untouched holes agree
    intro c hc
    refine ⟨(hU c hc).2.2, incidentLabels_congr ?_⟩
    filter_upwards [ball_mem_nhds c (show 0 < ρ₂ - ρ by linarith)] with p hp
    by_contra hne
    obtain ⟨b, hb, hpb⟩ := hchange p hne
    linarith [(hU c hc).1 b hb, dist_triangle c p b, dist_comm c p, mem_ball.1 hp]
  · intro p hp
    obtain ⟨b, hb, hpb⟩ : ∃ b ∈ B, dist p b < ρ + 3 * u := by
      rcases hp with ⟨z, hz, hp⟩ | ⟨a, ha, hp⟩ | ⟨a, ha, hp⟩
      · exact hpatchB z hz p hp
      · exact hlt (hholeB (hcenter a).1 (hscale a).1 (hA a ha).2 p hp)
      · exact hlt (hholeB (hcenter a).2 (hscale a).2 (hA' a ha).2 p hp)
    exact hP p b hb hpb
  · intro a ha
    obtain ⟨haV, b, hb, hab⟩ := hA a ha
    exact hPt a haV b hb hab
  · intro a ha
    obtain ⟨haV, b, hb, hab⟩ := hA' a ha
    exact hPt' a haV b hb hab

end TNLean.PEPS.Approximation
