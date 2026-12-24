/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Protocol.DyadicProtocolBoundaryStates
import TNLean.PEPS.Approximation.Protocol.DyadicProtocolAssembly
import TNLean.PEPS.Approximation.Protocol.DyadicProtocolStateTransitions
import TNLean.PEPS.Approximation.Guides.DyadicEventScheduleOrder

/-!
# The dyadic protocol from its large-scale repaintings

The memory of the protocol of Proposition 7.1 of the polynomial-PEPS manuscript is the main frame
followed by one copy of `Ω` for each change of the schedule that initializes an auxiliary sheet:
idle before the repainting that uses it and frozen after it (`06-geometry.tex`, lines 183–186 and
653–667). The resizes and the direct repaintings change only the main frame, by one small-patch
rewrite each (`TNLean.PEPS.Approximation.Protocol.DyadicLevelEvents`). This file assembles the
protocol from these changes and from the changes of the large-scale repaintings, which are
hypotheses here:

* `auxIndices`, `auxState`, `protocolState` : the auxiliary indices, the auxiliary frames before
  each event, and the memory before each event;
* `exists_isDistributionProtocol_of_largeRepaintings_of_le` : for every mesh ratio
  `ν ≤ resizeRatio ε₀ = min(ε₀, 1) / 8`, if every large-scale repainting passes the memory from
  its state before to its state after by `189` bounded changes whose participants the repainting
  uses, and the frozen frames satisfy the frame constraint and carry at most `C L³` holes, then
  there is a protocol with the bounds of §8;
* `exists_isDistributionProtocol_of_largeRepaintings` : the same with an existential threshold.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`,
  `06-geometry.tex`, lines 12–53, and its proof, lines 82–241, 507–541 and 572–681.
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame

variable {k : ℕ}

/-! ### The auxiliary sheets -/

/-- The auxiliary indices: the changes of the schedule that initialize an auxiliary sheet.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 183–186 and 649–652. -/
abbrev auxIndices (k : ℕ) (large : DyadicSquare k → Bool) : List (ProtocolEvent k × RepaintOp) :=
  (protocolSchedule k large).filter fun x => x.2.IsAuxInit

/-- An auxiliary index belongs to a large-scale repainting. -/
theorem exists_large_of_mem_auxIndices {large : DyadicSquare k → Bool}
    {x : ProtocolEvent k × RepaintOp} (hx : x ∈ auxIndices k large) :
    ∃ S, x.1 = .inl S ∧ large S = true := by
  obtain ⟨hx, hax⟩ := List.mem_filter.1 hx
  obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
  rcases e with S | J
  · refine ⟨S, rfl, ?_⟩
    by_contra hS
    simp only [eventOps, hS, ite_false, List.mem_singleton] at ho
    subst ho
    simp [RepaintOp.IsAuxInit] at hax
  · simp only [eventOps, List.mem_singleton] at ho
    subst ho
    simp [RepaintOp.IsAuxInit] at hax

open Classical in
/-- **The auxiliary frames before an event.** Before the event number `i`, the auxiliary sheet of
the index `x` is frozen if its repainting is among the first `i` events, and idle otherwise.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 183–186 and 653–667. -/
def auxState {X : Type*} (frozen idle : ProtocolEvent k × RepaintOp → X) (i : ℕ)
    (x : ProtocolEvent k × RepaintOp) : X :=
  if x.1 ∈ (eventSchedule k).take i then frozen x else idle x

/-- An event other than a large-scale repainting freezes no auxiliary sheet. -/
theorem auxState_succ {X : Type*} {large : DyadicSquare k → Bool}
    (frozen idle : ProtocolEvent k × RepaintOp → X) {i : ℕ}
    (hi : i < (eventSchedule k).length)
    (hne : ∀ S, (eventSchedule k)[i] = .inl S → large S = false) :
    (auxIndices k large).map (auxState frozen idle (i + 1)) =
      (auxIndices k large).map (auxState frozen idle i) := by
  classical
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨S, hS, hlS⟩ := exists_large_of_mem_auxIndices hx
  have hne' : x.1 ≠ (eventSchedule k)[i] := by
    intro h
    rw [hS] at h
    have := hne S h.symm
    rw [hlS] at this
    exact Bool.noConfusion this
  simp only [auxState, take_succ_eventSchedule hi, List.mem_append, List.mem_singleton, hne',
    or_false]

/-- An auxiliary index belongs to an event of the schedule. -/
theorem mem_eventSchedule_of_mem_auxIndices {large : DyadicSquare k → Bool}
    {x : ProtocolEvent k × RepaintOp} (hx : x ∈ auxIndices k large) :
    x.1 ∈ eventSchedule k := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 (List.mem_filter.1 hx).1
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  exact he

/-- The squares repainted by the edge construction: those of side larger than `K₀ t`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 135–140. -/
def largeSquare (K₀ t : ℝ) (S : DyadicSquare k) : Bool :=
  open Classical in decide (K₀ * t < (2 : ℝ) ^ (S.1 : ℕ))

/-! ### The memory before each event -/

section State

variable {L q : ℕ} {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} {B₀ C c : ℝ}
  (P : AdaptivePatchSupply (cellCenterPos L) Ω B₀ C c 60 L) (rank : GuideLabel → ℕ)
  (R₀ : RepaintedSquare k) {ε₀ t : ℝ} (hε : 0 < ε₀) (ht : 0 < t)
  (hB : ε₀ * t ≤ B₀ * Real.log L) (large : DyadicSquare k → Bool)
  (frozen : ProtocolEvent k × RepaintOp → Frame (cellCenterPos L) q (ProtocolParty k))
  (auxOwner : ProtocolEvent k × RepaintOp → ProtocolParty k)

/-- **The memory before an event.** Before the event number `i`, the main frame followed by the
auxiliary frames: the frozen frame of every auxiliary sheet whose repainting is done, and the idle
raw copy, held by its future owner, of every other.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 21–23, 39–41 and 653–667. -/
def protocolState (i : ℕ) : List (Frame (cellCenterPos L) q (ProtocolParty k)) :=
  mainState P rank R₀ hε ht hB i ::
    (auxIndices k large).map (auxState frozen (fun x => Frame.raw fun _ => auxOwner x) i)

end State

/-! ### The protocol -/

/-- The information scale `t = D log L` is positive at the constants of the protocol, `L ≥ 2`. -/
theorem IsProtocolConstants.t_pos {K₀ ε₀ ν a D B₀ : ℝ} (hc : IsProtocolConstants K₀ ε₀ ν a D B₀)
    {L : ℕ} (hL : 2 ≤ L) : 0 < D * Real.log L :=
  mul_pos hc.D_pos (Real.log_pos (by exact_mod_cast hL))

/-- The hole radius `ε₀ t` is at most `B₀ log L` at the constants of the protocol, `L ≥ 2`
(`06-geometry.tex`, lines 564–567). -/
theorem IsProtocolConstants.hole_le {K₀ ε₀ ν a D B₀ : ℝ} (hc : IsProtocolConstants K₀ ε₀ ν a D B₀)
    {L : ℕ} (hL : 2 ≤ L) : ε₀ * (D * Real.log L) ≤ B₀ * Real.log L := by
  have hℓ : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have h1 : ε₀ * D ≤ K₀ * D :=
    mul_le_mul_of_nonneg_right (by linarith [hc.ε₀_lt, hc.twenty_le_K₀]) hc.D_pos.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans hc.B₀_ge) hℓ.le

/-- **The dyadic protocol from its large-scale repaintings, at the explicit mesh ratio.** Fix
`0 < ε₀ ≤ 1/16`. For every mesh ratio `0 < ν ≤ resizeRatio ε₀ = min(ε₀, 1) / 8`, constants of
the protocol with an admissible direct-repainting ratio, `L ≥ 2` with `L ≤ 2 ^ k < 2 L`,
`‖Ω‖ = 1`, patches supplied by Proposition 4.1 at accuracy `L⁻⁶⁰`, frozen auxiliary frames and
future owners of the auxiliary copies, the following holds. Suppose that each repainting of a
square of side larger than `K₀ t`, `t = D log L`, passes the memory from its state before to its
state after by `189` bounded changes whose participants the repainting uses, with the bounds of
the small-patch rewrites, that the holes of the frozen frames satisfy the frame constraint at
accuracy `L⁻⁶⁰` and number at most `C_E L³`, that the count constant satisfies `C_N ≥ 5042`,
that the expansion constant `C_K` dominates the prefactor of the small-patch rewrites, and that
`C_E ≥ 2 b + 1`. Then there is a dyadic protocol with the bounds of §8 at the constants `C_N`,
`C_K`, `C_E`, with at most `2 b` pair effects and at most `2 b` pair sources in each monomial.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, `06-geometry.tex`, lines 12–53, and
its proof, lines 82–241, 507–541 and 572–681. -/
theorem exists_isDistributionProtocol_of_largeRepaintings_of_le {ε₀ : ℝ} (hε : 0 < ε₀)
    (hε₀ : ε₀ ≤ 1 / 16) :
    ∀ ν : ℝ, 0 < ν → ν ≤ resizeRatio ε₀ → ∀ {k : ℕ} {K₀ a D B₀ : ℝ},
      ∀ hc : IsProtocolConstants K₀ ε₀ ν a D B₀, IsDirectRepaintingRatio K₀ ε₀ ν →
      ∀ {L q : ℕ} [NeZero q] {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))}
          {C c : ℝ}
        (P : AdaptivePatchSupply (cellCenterPos L) Ω B₀ C c 60 L) (hL : 2 ≤ L)
        (hkL : L ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * L) (hΩ : ‖Ω‖ = 1) (rank : GuideLabel → ℕ)
        (R₀ : RepaintedSquare k)
        (frozen : ProtocolEvent k × RepaintOp → Frame (cellCenterPos L) q (ProtocolParty k))
        (auxOwner : ProtocolEvent k × RepaintOp → ProtocolParty k) {C' c' kK : ℕ} {C_N C_K C_E : ℝ},
      C ≤ C' → 1 ≤ C' → c ≤ c' →
      (∀ i (hi : i < (eventSchedule k).length) (S : DyadicSquare k),
        (eventSchedule k)[i] = .inl S → largeSquare K₀ (D * Real.log L) S = true →
        ∃ seg : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)),
          seg 0 = protocolState P rank R₀ hε (hc.t_pos hL) (hc.hole_le hL)
            (largeSquare K₀ (D * Real.log L)) frozen
            auxOwner i ∧
          seg 189 = protocolState P rank R₀ hε (hc.t_pos hL) (hc.hole_le hL)
            (largeSquare K₀ (D * Real.log L)) frozen
            auxOwner (i + 1) ∧
          ∀ j < 189, HasSourceBoundedChange Ω (seg j) (seg (j + 1))
            (EuclideanSpace.single (fun _ ↦ ()) 1)
            {p | EventUses (.inl S) p} (2 * protocolPatchBound ε₀ ν)
            (rewriteGateBound C' c' (protocolPatchBound ε₀ ν) L) (2 * protocolPatchBound ε₀ ν)
            ((2 * protocolPatchBound ε₀ ν + 1) * ((L : ℝ) ^ 20)⁻¹) ∧ seg (j + 1) ≠ []) →
      (∀ x ∈ auxIndices k (largeSquare K₀ (D * Real.log L)), ∀ h ∈ (frozen x).holes,
        ‖Matrix.toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹) →
      (((auxIndices k (largeSquare K₀ (D * Real.log L))).map fun x =>
        ((frozen x).holes.length : ℝ)).sum ≤ C_E * (L : ℝ) ^ 3) →
      5042 ≤ C_N → (rewriteGateBound C' c' (protocolPatchBound ε₀ ν) L : ℝ) ≤ C_K * (L : ℝ) ^ kK →
      (2 * protocolPatchBound ε₀ ν + 1 : ℝ) ≤ C_E →
      ∃ D' : DyadicProtocol L q (ProtocolParty k),
        D'.IsDistributionProtocol Ω C_N C_K C_E (64 * 189) kK (2 * protocolPatchBound ε₀ ν) := by
  have Hres := resize_hasSourceBoundedChange_of_le hε hε₀
  refine fun ν hν hνν' {k K₀ a D B₀} hc hm {L q} _ {Ω C c} P hL hkL hk2 hΩ rank R₀
    frozen auxOwner {C' c' kK C_N C_K C_E} hC hC' hcc hlarge hfε hfh hCN hK hεC => ?_
  classical
  have ht := hc.t_pos hL
  have hB := hc.hole_le hL
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst this
    simp at hk2
    omega
  set t := D * Real.log L with ht_def
  set large := largeSquare (k := k) K₀ t with hlarge_def
  set b := protocolPatchBound ε₀ ν with hb_def
  set st := protocolState P rank R₀ hε ht hB large frozen auxOwner with hst_def
  set idle : ProtocolEvent k × RepaintOp → Frame (cellCenterPos L) q (ProtocolParty k) :=
    fun x => Frame.raw fun _ => auxOwner x
  have hstne : ∀ i, st i ≠ [] := fun i => by
    simp only [hst_def, protocolState]
    exact List.cons_ne_nil _ _
  -- the changes of each event
  have hseg : ∀ i (hi : i < (eventSchedule k).length),
      ∃ seg : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)), seg 0 = st i ∧
        seg (eventOps large ((eventSchedule k)[i])).length = st (i + 1) ∧
        (∀ j < (eventOps large ((eventSchedule k)[i])).length,
          HasSourceBoundedChange Ω (seg j) (seg (j + 1)) (EuclideanSpace.single (fun _ ↦ ()) 1)
            {p | EventUses ((eventSchedule k)[i]) p} (2 * b) (rewriteGateBound C' c' b L)
            (2 * b) ((2 * b + 1) * ((L : ℝ) ^ 20)⁻¹)) ∧
        ∀ j ≤ (eventOps large ((eventSchedule k)[i])).length, seg j ≠ [] := by
    intro i hi
    -- one change between the states before and after the event
    have hone : HasSourceBoundedChange Ω (st i) (st (i + 1)) (EuclideanSpace.single (fun _ ↦ ()) 1)
        {p | EventUses ((eventSchedule k)[i]) p} (2 * b) (rewriteGateBound C' c' b L)
        (2 * b) ((2 * b + 1) * ((L : ℝ) ^ 20)⁻¹) →
        (eventOps large ((eventSchedule k)[i])).length = 1 →
        ∃ seg : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)), seg 0 = st i ∧
          seg (eventOps large ((eventSchedule k)[i])).length = st (i + 1) ∧
          (∀ j < (eventOps large ((eventSchedule k)[i])).length,
            HasSourceBoundedChange Ω (seg j) (seg (j + 1)) (EuclideanSpace.single (fun _ ↦ ()) 1)
              {p | EventUses ((eventSchedule k)[i]) p} (2 * b) (rewriteGateBound C' c' b L)
              (2 * b) ((2 * b + 1) * ((L : ℝ) ^ 20)⁻¹)) ∧
          ∀ j ≤ (eventOps large ((eventSchedule k)[i])).length, seg j ≠ [] := fun h h1 =>
      ⟨fun j => if j = 0 then st i else st (i + 1), by simp, by rw [h1]; simp, fun j hj => by
        rw [h1] at hj
        obtain rfl : j = 0 := by omega
        simpa using h, fun j _ => by dsimp only; split_ifs <;> exact hstne _⟩
    rcases he : (eventSchedule k)[i] with S | J
    · by_cases hlS : large S = true
      · obtain ⟨seg, h0, h1, h2⟩ := hlarge i hi S he hlS
        refine ⟨seg, h0, ?_, ?_, ?_⟩
        · simp only [eventOps, hlS, ite_true, length_largeRepaintingOps]; exact h1
        · simp only [eventOps, hlS, ite_true, length_largeRepaintingOps]
          exact fun j hj => (h2 j hj).1
        · simp only [eventOps, hlS, ite_true, length_largeRepaintingOps]
          intro j hj
          rcases j with _ | j
          · rw [h0]; exact hstne i
          · exact (h2 j (by omega)).2
      · have hS : (S.1 : ℕ) < k := by
          have := isScheduled_getElem hi; rw [he] at this; exact this
        have hKS : (2 : ℝ) ^ (S.1 : ℕ) ≤ K₀ * t := by
          by_contra h
          exact hlS (by simp only [hlarge_def, largeSquare, decide_eq_true_eq]; exact not_le.1 h)
        rw [← he]
        refine hone ?_ (by simp [he, eventOps, hlS])
        have haux := auxState_succ frozen idle hi (large := large) fun S' h => by
          rw [he] at h; obtain rfl := Sum.inl_injective h; simpa using hlS
        simp only [hst_def, protocolState]
        rw [haux, mainState_of_lt _ _ _ _ _ _ hi, he,
          ← eventMain_inl_succ P rank R₀ hε ht hB hk hi he]
        simp only [eventMain]
        exact directRepainting_hasSourceBoundedChange hc hm hL hkL hΩ P rank R₀ ⟨S, hS⟩
          hKS _ hC hC' hcc _
    · have hJ0 : 0 < (J.1 : ℕ) := by
        have := isScheduled_getElem hi; rw [he] at this; exact this
      rw [← he]
      refine hone ?_ (by simp [he, eventOps])
      have haux := auxState_succ frozen idle hi (large := large) fun S' h => by
        rw [he] at h; exact absurd h Sum.inr_ne_inl
      simp only [hst_def, protocolState]
      rw [haux, mainState_of_lt _ _ _ _ _ _ hi, he,
        ← eventMain_inr_succ P rank R₀ hε ht hB hk hi he]
      simp only [eventMain]
      exact Hres ν hν hνν' hc hL hkL hΩ P rank R₀ J hJ0 _ hC hC' hcc _
  -- the trajectory
  choose seg hseg0 hsegm hsegs hsegne using hseg
  obtain ⟨tr, htr0, htrm, htrs, htrne⟩ := exists_frames_of_segments (Ω := Ω) (W := fun _ ↦ Unit)
    (ξ := EuclideanSpace.single (fun _ ↦ ()) 1)
    (fun e : ProtocolEvent k => {p | EventUses e p}) (eventOps large)
    (fun Fs => Fs ≠ []) (eventSchedule k) st
    (fun i => if h : i < (eventSchedule k).length then seg i h else fun _ => st i)
    (fun i => by split_ifs with h; exacts [hseg0 i h, rfl])
    (fun i hi => by simp only [hi, dite_true]; exact hsegm i hi)
    (fun i hi j hj => by simp only [hi, dite_true]; exact hsegs i hi j hj) hstne
    (fun i hi j hj => by simp only [hi, dite_true]; exact hsegne i hi j hj)
  -- the endpoints
  have hall : ∀ x ∈ auxIndices k large, x.1 ∈ (eventSchedule k).take (eventSchedule k).length :=
    fun x hx => by rw [List.take_length]; exact mem_eventSchedule_of_mem_auxIndices hx
  have hfin : tr (protocolSchedule k large).length = finalMain P rank R₀ hε ht hB ::
      (auxIndices k large).map frozen := by
    change tr ((eventSchedule k).flatMap fun e => (eventOps large e).map (e, ·)).length = _
    rw [htrm, hst_def, protocolState, mainState_of_le _ _ _ _ _ _ le_rfl]
    congr 1
    exact List.map_congr_left fun x hx => by simp only [auxState, hall x hx, ite_true]
  have hst0 : tr 0 = Frame.raw (fun _ => .inl (rootSquare k)) :: (auxIndices k large).map idle := by
    rw [htr0, hst_def, protocolState, mainState_zero P rank R₀ hε ht hB hk hkL]
    congr 1
  have hL0 : 0 < L := by omega
  have hε4 : 4 * ε₀ < 1 := by have := hc.ε₀_lt; linarith
  refine exists_isDistributionProtocol_of_hasSourceBoundedChange hL hkL hk2 large hΩ tr
    (fun t _ => htrne t)
    (fun F => F.owner (⟨0, hL0⟩, ⟨0, hL0⟩)) (fun F hF => ?_) (fun F hF x => ?_)
    (fun t ht => htrs t ht) _ _ hfin
    (finalMain_owner P rank R₀ hε ht hB hkL hε4) (finalMain_holes P rank R₀ hε ht hB hε4)
    (fun F hF h hh => ?_) (by simpa [List.map_map, Function.comp_def] using hfh) hCN hK
    (by rw [div_eq_mul_inv]; gcongr)
  · rw [hst0] at hF
    rcases List.mem_cons.1 hF with rfl | hF
    · rfl
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hF; rfl
  · rw [hst0] at hF
    rcases List.mem_cons.1 hF with rfl | hF
    · rfl
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hF; rfl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hF
    exact hfε x hx h hh

/-- **The dyadic protocol from its large-scale repaintings.** Fix `0 < ε₀ ≤ 1/16`. There is a
threshold `ν' > 0` such that for every mesh ratio `0 < ν ≤ ν'` the conclusion of
`exists_isDistributionProtocol_of_largeRepaintings_of_le` holds; the threshold
`ν' = resizeRatio ε₀` serves.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, `06-geometry.tex`, lines 12–53, and
its proof, lines 82–241, 507–541 and 572–681. -/
theorem exists_isDistributionProtocol_of_largeRepaintings {ε₀ : ℝ} (hε : 0 < ε₀)
    (hε₀ : ε₀ ≤ 1 / 16) :
    ∃ ν' > 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν' → ∀ {k : ℕ} {K₀ a D B₀ : ℝ},
      ∀ hc : IsProtocolConstants K₀ ε₀ ν a D B₀, IsDirectRepaintingRatio K₀ ε₀ ν →
      ∀ {L q : ℕ} [NeZero q] {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))}
          {C c : ℝ}
        (P : AdaptivePatchSupply (cellCenterPos L) Ω B₀ C c 60 L) (hL : 2 ≤ L)
        (hkL : L ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * L) (hΩ : ‖Ω‖ = 1) (rank : GuideLabel → ℕ)
        (R₀ : RepaintedSquare k)
        (frozen : ProtocolEvent k × RepaintOp → Frame (cellCenterPos L) q (ProtocolParty k))
        (auxOwner : ProtocolEvent k × RepaintOp → ProtocolParty k) {C' c' kK : ℕ} {C_N C_K C_E : ℝ},
      C ≤ C' → 1 ≤ C' → c ≤ c' →
      (∀ i (hi : i < (eventSchedule k).length) (S : DyadicSquare k),
        (eventSchedule k)[i] = .inl S → largeSquare K₀ (D * Real.log L) S = true →
        ∃ seg : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)),
          seg 0 = protocolState P rank R₀ hε (hc.t_pos hL) (hc.hole_le hL)
            (largeSquare K₀ (D * Real.log L)) frozen
            auxOwner i ∧
          seg 189 = protocolState P rank R₀ hε (hc.t_pos hL) (hc.hole_le hL)
            (largeSquare K₀ (D * Real.log L)) frozen
            auxOwner (i + 1) ∧
          ∀ j < 189, HasSourceBoundedChange Ω (seg j) (seg (j + 1))
            (EuclideanSpace.single (fun _ ↦ ()) 1)
            {p | EventUses (.inl S) p} (2 * protocolPatchBound ε₀ ν)
            (rewriteGateBound C' c' (protocolPatchBound ε₀ ν) L) (2 * protocolPatchBound ε₀ ν)
            ((2 * protocolPatchBound ε₀ ν + 1) * ((L : ℝ) ^ 20)⁻¹) ∧ seg (j + 1) ≠ []) →
      (∀ x ∈ auxIndices k (largeSquare K₀ (D * Real.log L)), ∀ h ∈ (frozen x).holes,
        ‖Matrix.toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹) →
      (((auxIndices k (largeSquare K₀ (D * Real.log L))).map fun x =>
        ((frozen x).holes.length : ℝ)).sum ≤ C_E * (L : ℝ) ^ 3) →
      5042 ≤ C_N → (rewriteGateBound C' c' (protocolPatchBound ε₀ ν) L : ℝ) ≤ C_K * (L : ℝ) ^ kK →
      (2 * protocolPatchBound ε₀ ν + 1 : ℝ) ≤ C_E →
      ∃ D' : DyadicProtocol L q (ProtocolParty k),
        D'.IsDistributionProtocol Ω C_N C_K C_E (64 * 189) kK (2 * protocolPatchBound ε₀ ν) :=
  ⟨resizeRatio ε₀, resizeRatio_pos hε,
    exists_isDistributionProtocol_of_largeRepaintings_of_le hε hε₀⟩

end TNLean.PEPS.Approximation
