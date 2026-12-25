/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairChildStars
public import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairStarModel
import TNLean.PEPS.AreaLaw.BirthRegions.Stars.RepairInductionMetric
import TNLean.PEPS.AreaLaw.BirthRegions.RepairStages.RepairDepth

/-!
# One repair step preserves isolated stars at the children

Suppose a parent at `v` with scale `S` has a local radial model, with wedge
assignment `σ`, in an open square of radius `r ≥ 3 d / 2` about `v`, where
`d = d(S)`. Consider any labelled family which, near a child `c = v + d e`,
consists of the old regions with the closed removal square deleted, keeping
their labels, and of the replacement runs of `σ` with the opposite labels.
Then `c` has an isolated star of every radius `ρ < d / 2`.

This is the local assertion of the repair induction: after normalization the
new boundaries lie on the parent's radial rays and on the sides of the
removal square, and the same finite configuration recurs at every
generation.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, Section 11, replacement instructions, lines 393–417, and
`geometry:repair-induction`, lines 497–514.
Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Written from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

variable {ι : Type*}

theorem repairFanRunExteriorColor_runOf (ξ : ι → Fin 2) (σ : RepairFanSlot → ι)
    (s : RepairFanSlot) :
    repairFanRunExteriorColor ξ σ (repairFanRunOf ξ σ s) = ξ (σ s) :=
  rfl

theorem mem_supp_iff_repairFanRunOf {ξ : ι → Fin 2} {σ : RepairFanSlot → ι}
    (H : RepairFanRun ξ σ) (s : RepairFanSlot) : s ∈ H.supp ↔ repairFanRunOf ξ σ s = H :=
  SimpleGraph.ConnectedComponent.mem_supp_iff H s

/-- A wedge and its successor lie in one replacement run exactly when their
exterior labels agree.
Source: area-law Section 11, lines 404–417. -/
theorem repairFanRunOf_next_eq_iff (ξ : ι → Fin 2) (σ : RepairFanSlot → ι)
    (s : RepairFanSlot) :
    repairFanRunOf ξ σ s = repairFanRunOf ξ σ (cellFanNext s) ↔
      ξ (σ s) = ξ (σ (cellFanNext s)) := by
  constructor
  · intro h
    exact cellFanRun_color_eq (-1, -1) 1 (0, 0) repairFanSplit (repairExteriorColor ξ σ) _ _ h
  · intro h
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact ⟨(cellFanNext_ne_self s).symm,
      Or.inl (cellFanEnd_eq_cellFanStart_next (-1, -1) 1 (0, 0) s), h⟩

/-- Membership in the closed birth of a replacement run.
Source: area-law Section 11, lines 404–417. -/
theorem mem_repairReplacementBirthRegion_iff {ξ : ι → Fin 2} {σ : RepairFanSlot → ι}
    {v w : ℝ × ℝ} {S : ℝ} (H : RepairFanRun ξ σ) :
    w ∈ repairReplacementBirthRegion v S ξ σ H ↔
      ∃ s, repairFanRunOf ξ σ s = H ∧ w - v ∈ repairFanCone s ∧
        ‖w - v‖ ≤ repairHalfSide S := by
  have hd := repairHalfSide_pos S
  simp only [repairReplacementBirthRegion, repairAffineMap, cellFanRunRegion, Set.mem_image,
    Set.mem_iUnion, exists_prop, mem_normalizedTriangle_iff]
  constructor
  · rintro ⟨u, ⟨s, hs, hu, hun⟩, rfl⟩
    refine ⟨s, (mem_supp_iff_repairFanRunOf H s).mp hs, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact smul_mem_repairFanCone hd.le hu
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_right hd.le hun
  · rintro ⟨s, hs, hw, hwn⟩
    refine ⟨(repairHalfSide S)⁻¹ • (w - v), ⟨s, (mem_supp_iff_repairFanRunOf H s).mpr hs,
      smul_mem_repairFanCone (inv_pos.mpr hd).le hw, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
      exact inv_mul_le_one_of_le₀ hwn hd.le
    · rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]

/-- A binary label differs from its reversal.
Auxiliary to area-law Section 11, lines 404–407. -/
theorem fin_two_ne_one_sub_self (x : Fin 2) : x ≠ 1 - x := by
  fin_cases x <;> decide

/-- A child wedge carries an old label exactly when it lies outside the removal square and its
parent wedge carries that label.
Auxiliary to area-law Section 11, lines 404–417. -/
private theorem repairChildAssignment_eq_old_iff {κ : Type*} {ξ : ι → Fin 2}
    {σ : RepairFanSlot → ι} {old : ι → κ} {fresh : RepairFanRun ξ σ → κ}
    (hold : Function.Injective old) (hdisj : ∀ i H, old i ≠ fresh H) (e : Fin 3 × Fin 3)
    (t : RepairFanSlot) (i : ι) :
    repairChildAssignment ξ σ old fresh e t = old i ↔
      repairChildSlotInside e t = false ∧ σ (repairChildSlotParent e t) = i := by
  simp only [repairChildAssignment]
  split_ifs with h
  · simp only [h, Bool.true_eq_false, false_and, iff_false]
    exact fun h' ↦ hdisj i _ h'.symm
  · simp only [Bool.not_eq_true] at h
    simp only [h, true_and]
    exact hold.eq_iff

/-- A child wedge carries a fresh label exactly when it lies inside the removal square and its
parent wedge lies in that replacement run.
Auxiliary to area-law Section 11, lines 404–417. -/
private theorem repairChildAssignment_eq_fresh_iff {κ : Type*} {ξ : ι → Fin 2}
    {σ : RepairFanSlot → ι} {old : ι → κ} {fresh : RepairFanRun ξ σ → κ}
    (hfresh : Function.Injective fresh) (hdisj : ∀ i H, old i ≠ fresh H) (e : Fin 3 × Fin 3)
    (t : RepairFanSlot) (H : RepairFanRun ξ σ) :
    repairChildAssignment ξ σ old fresh e t = fresh H ↔
      repairChildSlotInside e t = true ∧ repairFanRunOf ξ σ (repairChildSlotParent e t) = H := by
  simp only [repairChildAssignment]
  split_ifs with h
  · simp only [h, true_and]
    exact hfresh.eq_iff
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, false_and, iff_false]
    exact hdisj _ H

/-- Consecutive child wedges have equal colors exactly when they have equal labels.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
private theorem repairChildAssignment_color_eq_iff {κ : Type*} {ξ : ι → Fin 2}
    {σ : RepairFanSlot → ι}
    (hcol : ∀ s, ξ (σ s) = ξ (σ (cellFanNext s)) ↔ σ s = σ (cellFanNext s))
    {ξ' : κ → Fin 2} {old : ι → κ} {fresh : RepairFanRun ξ σ → κ}
    (hold : Function.Injective old) (hfresh : Function.Injective fresh)
    (hdisj : ∀ i H, old i ≠ fresh H) (e : Fin 3 × Fin 3) (hξold : ∀ i, ξ' (old i) = ξ i)
    (hξfresh : ∀ H, ξ' (fresh H) = repairReplacementColor ξ σ H) (t : RepairFanSlot) :
    ξ' (repairChildAssignment ξ σ old fresh e t) =
        ξ' (repairChildAssignment ξ σ old fresh e (cellFanNext t)) ↔
      repairChildAssignment ξ σ old fresh e t =
        repairChildAssignment ξ σ old fresh e (cellFanNext t) := by
  have hcode := repairSlotCode_next t
  set m : Fin 8 := ⟨repairSlotCode t, repairSlotCode_lt t⟩
  have hin_next : repairChildSlotInside e (cellFanNext t) =
      repairChildInside e ((m.val + 1) % 8) := by
    simp only [repairChildSlotInside, hcode, m]
  have hslot : ∀ a b : ℕ, a % 8 = b % 8 → repairSlotOfCode a = repairSlotOfCode b := by
    intro a b h
    rw [← repairSlotOfCode_mod a, h, repairSlotOfCode_mod]
  have hps_next : repairChildSlotParent e (cellFanNext t) =
      repairSlotOfCode (repairChildParentCode e ((m.val + 1) % 8)) := by
    simp only [repairChildSlotParent, hcode, m]
  set p := repairChildSlotParent e t
  set p' := repairChildSlotParent e (cellFanNext t)
  -- Two wedges of the parent that are equal or adjacent.
  have hadj : ∀ r : RepairFanSlot → RepairFanSlot → Prop, (∀ s, r s s) →
      (∀ s, r s (cellFanNext s)) → (∀ s, r (cellFanNext s) s) →
      repairChildSlotInside e t = repairChildSlotInside e (cellFanNext t) → r p p' := by
    intro r h₀ h₁ h₂ hkind
    rcases repairChildParentCode_succ_of_inside_eq e m (hin_next.symm.trans hkind.symm)
      with h | h | h
    · rw [show p' = p from hps_next.trans (hslot _ _ h)]
      exact h₀ p
    · rw [show p' = cellFanNext p by
        rw [hps_next]; exact (hslot _ _ h).trans (cellFanNext_repairSlotOfCode _).symm]
      exact h₁ p
    · rw [show p = cellFanNext p' by
        rw [hps_next, cellFanNext_repairSlotOfCode]; exact hslot _ _ h]
      exact h₂ p'
  have hchange : repairChildSlotInside e t ≠ repairChildSlotInside e (cellFanNext t) → p' = p :=
    fun h ↦ hps_next.trans (hslot _ _
      (repairChildParentCode_succ_of_inside_ne e m fun h' ↦ h (hin_next.trans h').symm))
  have hne := fin_two_ne_one_sub_self (ξ (σ p))
  simp only [repairChildAssignment]
  cases h : repairChildSlotInside e t <;> cases h' : repairChildSlotInside e (cellFanNext t) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, hξold, hξfresh,
      repairReplacementColor, repairFanRunExteriorColor_runOf, sub_right_inj, hold.eq_iff,
      hfresh.eq_iff]
  · exact hadj (fun s u ↦ ξ (σ s) = ξ (σ u) ↔ σ s = σ u) (fun _ ↦ by simp) hcol
      (fun s ↦ eq_comm.trans ((hcol s).trans eq_comm)) (h.trans h'.symm)
  · rw [show repairChildSlotParent e (cellFanNext t) = p from hchange (by simp [h, h'])]
    exact iff_of_false hne (hdisj _ _)
  · rw [show repairChildSlotParent e (cellFanNext t) = p from hchange (by simp [h, h'])]
    exact iff_of_false hne.symm (hdisj _ _).symm
  · have hrun := fun s ↦ (repairFanRunOf_next_eq_iff ξ σ s).symm
    exact hadj (fun s u ↦ ξ (σ s) = ξ (σ u) ↔ repairFanRunOf ξ σ s = repairFanRunOf ξ σ u)
      (fun _ ↦ by simp) hrun (fun s ↦ eq_comm.trans ((hrun s).trans eq_comm)) (h.trans h'.symm)

/-- **One side of the removal square at a child.** Let `T` be a set which, near the child
`c = v + d e` and on one side of the removal square, is the sector of `a` for the wedge assignment
`f` at the parent, up to the active rays of `f`. If the assignment `τ` at the child gives `x`
exactly to the wedges on that side whose parent wedge has the value `a`, then near `c` the closure
of `T` is the sector of `x` for `τ`, and `T` contains that sector minus the active rays of `τ`.
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
private theorem repairChild_side_model {α κ : Type*} {v : ℝ × ℝ} {d : ℝ} (hd : 0 < d)
    (e : Fin 3 × Fin 3) (b : Bool) {f : RepairFanSlot → α} {a : α} {τ : RepairFanSlot → κ} {x : κ}
    (hτ : ∀ t, τ t = x ↔ repairChildSlotInside e t = b ∧ f (repairChildSlotParent e t) = a)
    {T : Set (ℝ × ℝ)}
    (hT : ∀ w ∈ Metric.ball (v + d • repairChildOffset e) (d / 2), w ∈ T →
      w ∈ repairSectorSet f v a ∧ if b then ‖w - v‖ ≤ d else d < ‖w - v‖)
    (hT' : ∀ w ∈ Metric.ball (v + d • repairChildOffset e) (d / 2),
      (if b then ‖w - v‖ < d else d < ‖w - v‖) →
      w ∈ repairSectorSet f v a \ repairActiveRaySet f v → w ∈ T) :
    closure T ∩ Metric.ball (v + d • repairChildOffset e) (d / 2) =
        repairSectorSet τ (v + d • repairChildOffset e) x ∩
          Metric.ball (v + d • repairChildOffset e) (d / 2) ∧
      (repairSectorSet τ (v + d • repairChildOffset e) x \
          repairActiveRaySet τ (v + d • repairChildOffset e)) ∩
        Metric.ball (v + d • repairChildOffset e) (d / 2) ⊆ T := by
  set c := v + d • repairChildOffset e
  set N := Metric.ball c (d / 2)
  have hfacts := fun w (hw : w ∈ N) t ↦ repairChild_facts (v := v) hd e hw t
  have hcone : ∀ w ∈ N, (if b then ‖w - v‖ ≤ d else d < ‖w - v‖) → ∀ s, w - v ∈ repairFanCone s →
      ∃ t, repairChildSlotInside e t = b ∧ repairChildSlotParent e t = s ∧
        w - c ∈ repairFanCone t := by
    intro w hw hwd s hs
    cases b
    · exact exists_outer_child_cone hd hw (by simpa using hwd) hs
    · exact exists_inner_child_cone hd hw (by simpa using hwd) hs
  refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz, hzN⟩ ↦ ⟨?_, hzN⟩, ?_⟩, ?_⟩
  · refine (isClosed_repairSectorSet τ c x).closure_subset_iff.mpr ?_
      (Metric.isOpen_ball.closure_inter ⟨hz, hzN⟩)
    rintro w ⟨hwT, hwN⟩
    obtain ⟨⟨s, hs, hws⟩, hwd⟩ := hT w hwN hwT
    obtain ⟨t, hin, hp, ht⟩ := hcone w hwN hwd s hws
    exact ⟨t, (hτ t).mpr ⟨hin, hp ▸ hs⟩, ht⟩
  · rintro ⟨⟨t, ht, hzt⟩, hzN⟩
    obtain ⟨hin, hf⟩ := (hτ t).mp ht
    refine ⟨closure_mono ?_ (mem_closure_openCone_inter Metric.isOpen_ball hzN hzt), hzN⟩
    rintro w ⟨hwt, hwN⟩
    have hw := hfacts w hwN t
    have hwo := hw.2.1 hwt
    refine hT' w hwN ?_ ⟨⟨_, hf, repairFanOpenCone_subset _ hwo⟩, ?_⟩
    · cases b
      · simpa using hw.2.2.2.2.2 hin hwt
      · simpa using hw.2.2.2.1 hin hwt
    · rintro ⟨u, -, hu⟩
      exact not_sameRay_of_mem_repairFanOpenCone hwo hu
  · rintro z ⟨⟨⟨t, ht, hzt⟩, hzA⟩, hzN⟩
    obtain ⟨hin, hf⟩ := (hτ t).mp ht
    -- Every child wedge containing `z` has the value `x`.
    have hall : ∀ u, z - c ∈ repairFanCone u →
        repairChildSlotInside e u = b ∧ f (repairChildSlotParent e u) = a := fun u hu ↦
      (hτ u).mp <| by_contra fun h ↦
        hzA (mem_repairActiveRaySet_of_mem_two hu hzt fun h' ↦ h (h'.trans ht))
    have hzd : if b then ‖z - v‖ < d else d < ‖z - v‖ := by
      cases b
      · by_contra hle
        obtain ⟨s, hs⟩ := exists_mem_repairFanCone (z - v)
        obtain ⟨u, hu, -, hzu⟩ := exists_inner_child_cone hd hzN (by simpa using hle) hs
        simpa [hu] using (hall u hzu).1
      · by_contra hle
        obtain ⟨u, hu, hzu⟩ := exists_outer_child_cone_of_le hd hzN (by simpa using hle)
        simpa [hu] using (hall u hzu).1
    refine hT' z hzN hzd ⟨⟨_, hf, (hfacts z hzN t).1 hzt⟩, ?_⟩
    rintro ⟨s, hs, hray⟩
    have hval : ∀ s, z - v ∈ repairFanCone s → f s = a := by
      intro s hs
      obtain ⟨u, -, hp, hzu⟩ := hcone z hzN (by cases b <;> simp_all [le_of_lt]) s hs
      exact hp ▸ (hall u hzu).2
    have hboth := (mem_repairFanCone_inter_next_iff s _).mpr hray
    exact hs ((hval _ hboth.1).trans (hval _ hboth.2).symm)

/-- Near a child of the removal square of half-side `d` about `v`, the distance to `v` is less
than `3 d / 2`. Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
theorem dist_lt_of_mem_ball_repairChild {v x : ℝ × ℝ} {d : ℝ} (hd : 0 < d) (e : Fin 3 × Fin 3)
    (hx : x ∈ Metric.ball (v + d • repairChildOffset e) (d / 2)) : dist x v < 3 / 2 * d := by
  have h : dist (v + d • repairChildOffset e) v ≤ d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le (norm_repairChildOffset_le e)
  linarith [dist_triangle x (v + d • repairChildOffset e) v, Metric.mem_ball.mp hx]

/-- **Isolated stars at the children of one repair.**
Source: area-law Section 11, `geometry:repair-induction`, lines 497–514. -/
theorem isIsolatedStar_repairChild {κ : Type*} {R : ι → Set (ℝ × ℝ)} {ξ : ι → Fin 2}
    {σ : RepairFanSlot → ι} {v : ℝ × ℝ} {S r : ℝ}
    (hr : 3 / 2 * repairHalfSide S ≤ r)
    (hcl : ∀ i, closure (R i) ∩ Metric.ball v r = repairSectorSet σ v i ∩ Metric.ball v r)
    (hint : ∀ i, (repairSectorSet σ v i \ repairActiveRaySet σ v) ∩ Metric.ball v r ⊆
      interior (R i))
    (hcol : ∀ s, ξ (σ s) = ξ (σ (cellFanNext s)) ↔ σ s = σ (cellFanNext s))
    (R' : κ → Set (ℝ × ℝ)) (ξ' : κ → Fin 2) (old : ι → κ) (fresh : RepairFanRun ξ σ → κ)
    (hold : Function.Injective old) (hfresh : Function.Injective fresh)
    (hdisj : ∀ i H, old i ≠ fresh H) (e : Fin 3 × Fin 3)
    (hR'old : ∀ i, R' (old i) ∩
        Metric.ball (v + repairHalfSide S • repairChildOffset e) (repairHalfSide S / 2) =
      (R i \ Metric.closedBall v (repairHalfSide S)) ∩
        Metric.ball (v + repairHalfSide S • repairChildOffset e) (repairHalfSide S / 2))
    (hR'fresh : ∀ H, R' (fresh H) ∩
        Metric.ball (v + repairHalfSide S • repairChildOffset e) (repairHalfSide S / 2) =
      repairReplacementOpenRegion v S ξ σ H ∩
        Metric.ball (v + repairHalfSide S • repairChildOffset e) (repairHalfSide S / 2))
    (hR'other : ∀ x, (∀ i, x ≠ old i) → (∀ H, x ≠ fresh H) → closure (R' x) ∩
        Metric.ball (v + repairHalfSide S • repairChildOffset e) (repairHalfSide S / 2) = ∅)
    (hξold : ∀ i, ξ' (old i) = ξ i)
    (hξfresh : ∀ H, ξ' (fresh H) = repairReplacementColor ξ σ H)
    {ρ : ℝ} (hρ : 0 < ρ) (hρd : ρ < repairHalfSide S / 2) :
    IsIsolatedStar R' ξ' (v + repairHalfSide S • repairChildOffset e) ρ := by
  set d := repairHalfSide S with hd_def
  have hd : 0 < d := repairHalfSide_pos S
  set c := v + d • repairChildOffset e with hc
  set N := Metric.ball c (d / 2) with hN_def
  set τ := repairChildAssignment ξ σ old fresh e with hτ_def
  have hNv : ∀ x ∈ N, x ∈ Metric.ball v r := fun _ hx ↦
    (dist_lt_of_mem_ball_repairChild hd e hx).trans_le hr
  have hτold := repairChildAssignment_eq_old_iff (ξ := ξ) (σ := σ) hold hdisj e
  have hτfresh := repairChildAssignment_eq_fresh_iff (ξ := ξ) (σ := σ) hfresh hdisj e
  -- The old regions outside the removal square and the replacement runs inside it.
  have hO := fun i ↦ repairChild_side_model hd e false (hτold · i)
    (T := R i \ Metric.closedBall v d)
    (fun w hw hwR ↦ ⟨((hcl i).subset ⟨subset_closure hwR.1, hNv w hw⟩).1, by
      simpa [dist_eq_norm] using hwR.2⟩)
    (fun w hw hwd hws ↦ ⟨interior_subset (hint i ⟨hws, hNv w hw⟩), by
      simpa [dist_eq_norm] using hwd⟩)
  have hF := fun H ↦ repairChild_side_model hd e true (hτfresh · H)
    (T := repairReplacementOpenRegion v S ξ σ H)
    (fun w _ hwR ↦ by
      obtain ⟨s, hs, hws, hwn⟩ := (mem_repairReplacementBirthRegion_iff H).mp (interior_subset hwR)
      exact ⟨⟨s, hs, hws⟩, by simpa using hwn⟩)
    (fun w _ hwd hws ↦ by
      refine interior_maximal ?_ ((isOpen_repairSectorSet_diff (repairFanRunOf ξ σ) v H).inter
        Metric.isOpen_ball) ⟨hws, show w ∈ Metric.ball v d by simpa [dist_eq_norm] using hwd⟩
      rintro u ⟨⟨⟨s, hs, hus⟩, -⟩, hud⟩
      exact (mem_repairReplacementBirthRegion_iff H).mpr
        ⟨s, hs, hus, by simpa [dist_eq_norm] using (Metric.mem_ball.mp hud).le⟩)
  have hmodel : ∀ x, closure (R' x) ∩ N = repairSectorSet τ c x ∩ N ∧
      (repairSectorSet τ c x \ repairActiveRaySet τ c) ∩ N ⊆ R' x := by
    intro x
    by_cases hxo : ∃ i, x = old i
    · obtain ⟨i, rfl⟩ := hxo
      rw [closure_inter_eq_of_inter_eq Metric.isOpen_ball (hR'old i)]
      exact ⟨(hO i).1, fun z hz ↦ ((hR'old i).symm.subset ⟨(hO i).2 hz, hz.2⟩).1⟩
    by_cases hxf : ∃ H, x = fresh H
    · obtain ⟨H, rfl⟩ := hxf
      rw [closure_inter_eq_of_inter_eq Metric.isOpen_ball (hR'fresh H)]
      exact ⟨(hF H).1, fun z hz ↦ ((hR'fresh H).symm.subset ⟨(hF H).2 hz, hz.2⟩).1⟩
    push Not at hxo hxf
    have hempty : repairSectorSet τ c x = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro z ⟨t, ht, -⟩
      simp only [hτ_def, repairChildAssignment] at ht
      split_ifs at ht
      exacts [hxf _ ht.symm, hxo _ ht.symm]
    rw [hR'other x hxo hxf, hempty]
    simp
  exact isIsolatedStar_of_model hρ hρd τ (fun x ↦ (hmodel x).1) (fun x ↦ (hmodel x).2)
    (repairChildAssignment_color_eq_iff hcol hold hfresh hdisj e hξold hξfresh)

end TNLean.PEPS.AreaLaw.Geometry
