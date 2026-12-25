/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Guides.DyadicFootprintScaling
public import TNLean.PEPS.Approximation.FrameChanges.GuideFrameRewrite
public import TNLean.PEPS.Approximation.Guides.DyadicGuideReadings
public import TNLean.PEPS.Approximation.Guides.DyadicSmallPatchCovers
import TNLean.PEPS.Approximation.FrameChanges.LocalRewrite
import TNLean.PEPS.Approximation.Guides.DyadicSampledGuides

/-!
# The direct repainting of a square as a small-patch rewrite

For `n ≤ K₀ t` the protocol of Proposition 7.1 repaints a square of side `n` directly, by one
small-patch rewrite whose patches form a fine net over the square and the affected outer holes at
its four corners (`06-geometry.tex`, lines 507–527). This file checks the plane conditions of
Lemma 6.3 (`GuideFrameRewrite.PlaneConditions`) for this rewrite, between the frames of the
readings of two guides uniform on the `n`-blocks that differ only on the block `S`, with holes of
radius `r` at given finite sets of true vertices, given patches of radius `u` on the net, and the
two-owner condition of the readings near the block as a hypothesis
(`exists_directRepainting_planeConditions`). The two-owner condition is
proved in `DyadicDirectRepaintingStep` for `2 u = ν n`.

The untouched holes are the holes at the true vertices other than the corners of `S`; the
affected holes are those at its corners. The specified parties are the parties of the labels of
the nine blocks around `S`, in the two guides.

## Main definitions

* `Approximation.squareCorners`, `Approximation.closedBlock`.

## Main results

* `Approximation.exists_directRepainting_planeConditions`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), §7, `06-geometry.tex`: the readings of the
  guides at the sites (lines 69–80), the holes at true vertices (lines 102–125), the direct
  repainting by one small-patch rewrite (lines 507–527); Lemma 6.3 `lem:small-rewrite`,
  `05-frames.tex`, lines 188–218.
-/

@[expose] public section

open Set Metric Filter Topology

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame

/-! ### Corners and neighbouring blocks of a block -/

/-- The four corners of the block `S` of side `n`. -/
def squareCorners (n : ℝ) (S : ℤ × ℤ) : Finset (ℝ × ℝ) :=
  open Classical in
  (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)).image fun d => blockCorner n (S.1 + d.1, S.2 + d.2)

theorem card_squareCorners_le (n : ℝ) (S : ℤ × ℤ) : (squareCorners n S).card ≤ 4 := by
  classical
  exact Finset.card_image_le.trans (by decide)

theorem card_blockWindow_one : (blockWindow 1).card = 9 := by
  decide

theorem blockCorner_injective {n : ℝ} (hn : 0 < n) : Function.Injective (blockCorner n) := by
  intro Q Q' h
  simp only [blockCorner, Prod.mk.injEq, mul_right_inj' hn.ne', Int.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem mem_squareCorners_iff {n : ℝ} (hn : 0 < n) {S Q : ℤ × ℤ} :
    blockCorner n Q ∈ squareCorners n S ↔ IsBlockCornerOf S Q := by
  classical
  simp only [squareCorners, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨d1, d2⟩, ⟨h1, h2⟩, he⟩
    obtain rfl := blockCorner_injective hn he
    unfold IsBlockCornerOf
    dsimp only at h1 h2
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(Q.1 - S.1, Q.2 - S.2), ⟨by omega, by omega⟩, ?_⟩
    simp

theorem sub_mem_closedSquare_of_mem_squareCorners {n : ℝ} (hn : 0 < n) {S : ℤ × ℤ}
    {c : ℝ × ℝ} (hc : c ∈ squareCorners n S) : c - blockCorner n S ∈ closedSquare n := by
  classical
  obtain ⟨⟨d1, d2⟩, hd, rfl⟩ := Finset.mem_image.1 hc
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hd
  refine mem_closedSquare.2 ?_
  simp only [blockCorner, Prod.fst_sub, Prod.snd_sub]
  push_cast
  obtain ⟨h1 | h1, h2 | h2⟩ := hd <;> subst h1 h2 <;>
    simp only [Int.cast_zero, Int.cast_one, mul_add, mul_one, add_zero] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Readings of guides that differ on one block -/

section Readings

variable {κ : Type} {n : ℝ} (hn : 0 < n) {S : ℤ × ℤ}

/-- The points of the closed block `S`. -/
def closedBlock (n : ℝ) (S : ℤ × ℤ) : Set (ℝ × ℝ) := {p | p - blockCorner n S ∈ closedSquare n}

theorem isClosed_closedBlock (n : ℝ) (S : ℤ × ℤ) : IsClosed (closedBlock n S) :=
  (isClosed_Icc.prod isClosed_Icc).preimage (continuous_id.sub continuous_const)

include hn

/-- Two block guides that differ only on the block `S` agree off the closed block. -/
theorem blockGuide_eq_of_notMem_closedBlock {lab lab' : ℤ × ℤ → κ}
    (hlab : ∀ Q, Q ≠ S → lab' Q = lab Q) {p : ℝ × ℝ} (hp : p ∉ closedBlock n S) :
    blockGuide n lab p = blockGuide n lab' p := by
  have hne := blockIndex_ne_of_notMem_closedSquare hn S (p := p - blockCorner n S) hp
  rw [sub_add_cancel] at hne
  exact (hlab _ hne).symm

/-- Readings of two block guides that differ only on the block `S` differ only on the closed
block. -/
theorem mem_closedBlock_of_reading_ne {lab lab' : ℤ × ℤ → κ}
    (hlab : ∀ Q, Q ≠ S → lab' Q = lab Q) {v : ℝ × ℝ} {g g' : ℝ × ℝ → κ}
    (hg : IsDisplacedReading g (blockGuide n lab) v)
    (hg' : IsDisplacedReading g' (blockGuide n lab') v) {p : ℝ × ℝ} (hp : g p ≠ g' p) :
    p ∈ closedBlock n S := by
  have h := hg.ne_subset_closure hg' hp
  refine closure_minimal (fun x hx => ?_) (isClosed_closedBlock n S) h
  by_contra hx'
  exact hx (blockGuide_eq_of_notMem_closedBlock hn hlab hx')

/-- Readings of two block guides that differ only on the block `S` agree near every point at
distance more than zero from the closed block. -/
theorem reading_eventuallyEq {lab lab' : ℤ × ℤ → κ} (hlab : ∀ Q, Q ≠ S → lab' Q = lab Q)
    {v : ℝ × ℝ} {g g' : ℝ × ℝ → κ} (hg : IsDisplacedReading g (blockGuide n lab) v)
    (hg' : IsDisplacedReading g' (blockGuide n lab') v) {c : ℝ × ℝ}
    (hc : c ∉ closedBlock n S) : g =ᶠ[𝓝 c] g' := by
  filter_upwards [(isClosed_closedBlock n S).isOpen_compl.mem_nhds hc] with p hp
  by_contra hne
  exact hp (mem_closedBlock_of_reading_ne hn hlab hg hg' hne)

/-- The label of a reading at a point within `n` of the closed block `S` is a label of one of the
nine blocks around `S`. -/
theorem reading_mem_blockWindow {lab : ℤ × ℤ → κ} {v : ℝ × ℝ} {g : ℝ × ℝ → κ}
    (hg : IsDisplacedReading g (blockGuide n lab) v) {p y : ℝ × ℝ} (hy : y ∈ closedBlock n S)
    (hp : dist p y < n) : ∃ R ∈ blockWindow 1, g p = lab (R + S) := by
  have hε := (tendsto_add_smul_nhdsGT p v).eventually
    ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds
      (show dist p y < n from hp))
  obtain ⟨ε, e₁, e₂⟩ := ((hg p).and hε).exists
  obtain ⟨a, b⟩ := abs_blockIndex_sub_le hn hy (show dist (p + ε • v) y < n from e₂)
  refine ⟨blockIndex n (p + ε • v) - S, ?_, by rw [sub_add_cancel]; exact e₁⟩
  simp only [blockWindow, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
  rw [abs_le] at a b
  push_cast
  omega

/-- An incident label of a reading at a point of the closed block `S` is a label of one of the
nine blocks around `S`. -/
theorem incidentLabel_mem_blockWindow {lab : ℤ × ℤ → κ} {v : ℝ × ℝ} {g : ℝ × ℝ → κ}
    (hg : IsDisplacedReading g (blockGuide n lab) v) {c : ℝ × ℝ} (hc : c ∈ closedBlock n S)
    {l : κ} (hl : l ∈ incidentLabels g c) : ∃ R ∈ blockWindow 1, l = lab (R + S) := by
  obtain ⟨p, hp, hpc⟩ := Metric.mem_closure_iff.1 hl n hn
  obtain ⟨R, hR, e⟩ := reading_mem_blockWindow hn hg hc (by rwa [dist_comm])
  exact ⟨R, hR, (mem_singleton_iff.1 hp).symm.trans e⟩

end Readings

/-- A point of the closed block `S` is within `n` of its corner. -/
theorem dist_blockCorner_le_of_mem_closedBlock {n : ℝ} {S : ℤ × ℤ} {y : ℝ × ℝ}
    (hy : y ∈ closedBlock n S) : dist y (blockCorner n S) ≤ n := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_closedSquare.1 hy
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A point of the closed block `S` is within `n / 2` of its center. -/
theorem dist_center_le_of_mem_closedBlock {n : ℝ} {S : ℤ × ℤ} {y : ℝ × ℝ}
    (hy : y ∈ closedBlock n S) : dist y (blockCorner n S + (n / 2, n / 2)) ≤ n / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_closedSquare.1 hy
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The plane conditions of the direct repainting -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {pos : ι → ℝ × ℝ} {κ Party : Type}

/-- **The setting of the direct repainting of a block.** The functions `g` and `g'` are the
readings along `v` of two guides uniform on the `n`-blocks with labels `lab` and `lab'` that differ
only on the block `S`, and `V`, `V'` are finite sets of true vertices of `g`, `g'` that contain
every true vertex within `3 n` of the corner of `S` and agree away from the corners of `S`. The
holes have radius `r` and the patches radius `u`, with `3 u + 4 r < n`, and both readings satisfy
the two-owner condition for footprints of radius `2 u` in the ball of radius `2 n` about the corner
of `S`, outside the open inner holes of radius `r` at their true vertices within `3 n`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 507–527. -/
structure DirectRepaintingSetting (n r u : ℝ) (lab lab' : ℤ × ℤ → κ) (S : ℤ × ℤ) (v : ℝ × ℝ)
    (g g' : ℝ × ℝ → κ) (V V' : Finset (ℝ × ℝ)) (hole patch : ℝ × ℝ → SquarePatch pos q) :
    Prop where
  side_pos : 0 < n
  hole_pos : 0 < r
  radius_pos : 0 < u
  separation : 3 * u + 4 * r < n
  label_eq : ∀ Q, Q ≠ S → lab' Q = lab Q
  reading : IsDisplacedReading g (blockGuide n lab) v
  reading' : IsDisplacedReading g' (blockGuide n lab') v
  isTrueVertex : ∀ c ∈ V, IsTrueVertex g c
  isTrueVertex' : ∀ c ∈ V', IsTrueVertex g' c
  mem_of_near : ∀ c ∈ closedBall (blockCorner n S) (3 * n), IsTrueVertex g c → c ∈ V
  mem_of_near' : ∀ c ∈ closedBall (blockCorner n S) (3 * n), IsTrueVertex g' c → c ∈ V'
  mem_iff : ∀ c ∉ squareCorners n S, (c ∈ V ↔ c ∈ V')
  hole_eq : ∀ z, (hole z).center = z ∧ (hole z).scale = r
  patch_eq : ∀ z, (patch z).center = z ∧ (patch z).scale = u
  twoOwners : HasTwoOwnerFootprints g (closedBall (blockCorner n S) (2 * n))
    {c | c ∈ closedBall (blockCorner n S) (3 * n) ∧ IsTrueVertex g c} r (2 * u)
  twoOwners' : HasTwoOwnerFootprints g' (closedBall (blockCorner n S) (2 * n))
    {c | c ∈ closedBall (blockCorner n S) (3 * n) ∧ IsTrueVertex g' c} r (2 * u)

/-- **The direct repainting satisfies the plane conditions of Lemma 6.3.** In the setting
`DirectRepaintingSetting` there is a rewrite between the frames of `g` with holes at `V`
and of `g'` with holes at `V'`, with patches on a net over the block and the affected outer holes,
satisfying the plane conditions of Lemma 6.3. It has at most four affected holes in each frame,
at most `(2 (n / 2 + 2 r + u) / u + 1)²` patches, and a nonempty list of at most `18` specified
parties, each the party of the old or the new label of one of the nine blocks around `S`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 507–527; Lemma 6.3 `lem:small-rewrite`,
`05-frames.tex`, lines 188–207. -/
theorem exists_directRepainting_planeConditions {n r u : ℝ} {lab lab' : ℤ × ℤ → κ} {S : ℤ × ℤ}
    {v : ℝ × ℝ} {g g' : ℝ × ℝ → κ} {V V' : Finset (ℝ × ℝ)}
    {hole patch : ℝ × ℝ → SquarePatch pos q}
    (hS : DirectRepaintingSetting n r u lab lab' S v g g' V V' hole patch) (own : κ → Party)
    (ph : κ) (rank : κ → ℕ) :
    ∃ G : GuideFrameRewrite pos q κ Party, G.PlaneConditions ∧ G.old = g ∧ G.new = g' ∧
      G.own = own ∧ G.ph = ph ∧ G.rank = rank ∧ G.holeOld = hole ∧ G.holeNew = hole ∧
      G.patch = patch ∧ G.untouched ∪ G.oldAffected = V ∧ G.untouched ∪ G.newAffected = V' ∧
      G.oldAffected.card ≤ 4 ∧ G.newAffected.card ≤ 4 ∧
      (G.centers.card : ℝ) ≤ (2 * (n / 2 + 2 * r + u) / u + 1) ^ 2 ∧ G.parties.card ≤ 18 ∧
      G.parties.Nonempty ∧
      ∀ x ∈ G.parties, ∃ R ∈ blockWindow 1, x = own (lab (R + S)) ∨ x = own (lab' (R + S)) := by
  classical
  obtain ⟨hn, hr, hu, hsep, hlab, hg, hg', hV, hV', hVc, hVc', hVV', hhole, hpatch, htwo, htwo'⟩ :=
    hS
  set B := closedBlock n S
  have hcB : ∀ c ∈ squareCorners n S, c ∈ B := fun c hc =>
    sub_mem_closedSquare_of_mem_squareCorners hn hc
  have hbc : ∀ c ∈ V, ∃ Q, c = blockCorner n Q := fun c hc =>
    (hg.isTrueVertex (hV c hc)).eq_blockCorner hn
  have hbc' : ∀ c ∈ V', ∃ Q, c = blockCorner n Q := fun c hc =>
    (hg'.isTrueVertex (hV' c hc)).eq_blockCorner hn
  have hfar : ∀ c, (∃ Q, c = blockCorner n Q) → c ∉ squareCorners n S → ∀ y ∈ B, n ≤ dist c y := by
    rintro c ⟨Q, rfl⟩ hnc y hy
    rw [dist_comm]
    exact le_dist_blockCorner hn (fun hQ => hnc ((mem_squareCorners_iff hn).2 hQ)) hy
  have hcorner : ∀ c, (∃ Q, c = blockCorner n Q) → (∃ b ∈ B, dist c b ≤ 0) →
      c ∈ squareCorners n S := fun c hc ⟨b, hb, h⟩ => by
    by_contra hnc
    linarith [hfar c hc hnc b hb]
  have hball : ∀ p, ∀ b ∈ B, dist p b < 2 * r + 3 * u → p ∈ closedBall (blockCorner n S) (2 * n) :=
    fun p b hb hp => mem_closedBall.2 (by
      linarith [dist_triangle p b (blockCorner n S), dist_blockCorner_le_of_mem_closedBlock hb])
  set P := ((blockWindow 1).image (fun R => lab (R + S)) ∪
    (blockWindow 1).image (fun R => lab' (R + S))).image own
  have hP : ∀ {R}, R ∈ blockWindow 1 → own (lab (R + S)) ∈ P := fun hR =>
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hR))
  have hP' : ∀ {R}, R ∈ blockWindow 1 → own (lab' (R + S)) ∈ P := fun hR =>
    Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR))
  obtain ⟨G, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ :=
    exists_local_planeConditions (B := B) (o := blockCorner n S + (n / 2, n / 2))
      (m := n / 2 + 2 * r) (ρ := 2 * r) (ρ₁ := 0) (ρ₂ := n) (R := r) (g := g) (g' := g')
      (V := V) (V' := V') (holeOld := hole) (holeNew := hole) hr hu (by positivity)
      (fun p b hb hp => by
        linarith [dist_triangle p b (blockCorner n S + (n / 2, n / 2)),
          dist_center_le_of_mem_closedBlock hb])
      (by linarith) (by linarith)
      (fun p hp => ⟨p, mem_closedBlock_of_reading_ne hn hlab hg hg' hp, by
        rw [dist_self]; positivity⟩) own ph rank
      (fun z => ⟨(hhole z).1, (hhole z).1⟩) (fun z => ⟨(hhole z).2.le, (hhole z).2.le⟩) hpatch
      (fun c hc => by
        by_cases h : c ∈ squareCorners n S
        · exact Or.inl ⟨c, hcB c h, (dist_self c).le⟩
        · exact Or.inr ⟨hfar c (hbc c hc) h, (hVV' c h).1 hc, rfl⟩)
      (fun c hc => by
        by_cases h : c ∈ squareCorners n S
        · exact Or.inl ⟨c, hcB c h, (dist_self c).le⟩
        · exact Or.inr ((hVV' c h).2 hc))
      (pairwise_disjoint_outer_of_blockCorner hn (by linarith) hbc (fun z => (hhole z).1)
        fun z => (hhole z).2.le)
      (pairwise_disjoint_outer_of_blockCorner hn (by linarith) hbc' (fun z => (hhole z).1)
        fun z => (hhole z).2.le)
      (htwo.nearSet hball (fun c hc => hVc c hc.1 hc.2) fun z => (hhole z).2)
      (htwo'.nearSet hball (fun c hc => hVc' c hc.1 hc.2) fun z => (hhole z).2) P
      (fun p b hb hpb => by
        obtain ⟨Q, hQ, e⟩ := reading_mem_blockWindow hn hg hb (hpb.trans (by linarith))
        obtain ⟨Q', hQ', e'⟩ := reading_mem_blockWindow hn hg' hb (hpb.trans (by linarith))
        exact ⟨e ▸ hP hQ, e' ▸ hP' hQ'⟩)
      (fun a ha b hb hab => by
        obtain ⟨Q, hQ, e⟩ := incidentLabel_mem_blockWindow hn hg
          (hcB a (hcorner a (hbc a ha) ⟨b, hb, hab⟩)) (isTagHolder_tagHolder (hV a ha)).1
        exact e ▸ hP hQ)
      (fun a ha b hb hab => by
        obtain ⟨Q, hQ, e⟩ := incidentLabel_mem_blockWindow hn hg'
          (hcB a (hcorner a (hbc' a ha) ⟨b, hb, hab⟩)) (isTagHolder_tagHolder (hV' a ha)).1
        exact e ▸ hP' hQ)
  refine ⟨G, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₁₀, h₁₁,
    (Finset.card_le_card fun a ha => hcorner a (hbc a (h₁₂ a ha).1) (h₁₂ a ha).2).trans
      (card_squareCorners_le n S),
    (Finset.card_le_card fun a ha => hcorner a (hbc' a (h₁₃ a ha).1) (h₁₃ a ha).2).trans
      (card_squareCorners_le n S), h₁₄, ?_, ?_, ?_⟩ <;> rw [h₉]
  · refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := blockWindow 1) (f := fun R => lab (R + S))
    have h2 := Finset.card_image_le (s := blockWindow 1) (f := fun R => lab' (R + S))
    rw [card_blockWindow_one] at h1 h2
    omega
  · exact ⟨_, hP (R := 0) (by decide)⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hl with hl | hl <;> obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hl
    · exact ⟨Q, hQ, Or.inl rfl⟩
    · exact ⟨Q, hQ, Or.inr rfl⟩

end TNLean.PEPS.Approximation
