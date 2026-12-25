/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Protocol.DyadicProtocolFinalReadout
public import TNLean.PEPS.Approximation.Frames.SheetStackEndpoints
import TNLean.PEPS.Approximation.Protocol.DyadicProtocolInitialStep
import TNLean.PEPS.Approximation.Frames.SheetStackRawInitial

/-!
# A dyadic protocol from a bounded trajectory of sheets

The protocol of Proposition 7.1 of the polynomial-PEPS manuscript has three parts
(`06-geometry.tex`, lines 572–681): the private initialization of the copies of `Ω` at their
holders, the changes of the schedule, each a bounded change of the sheets, and the final
regrouping of the main sheet into the physical registers. This file assembles these three parts
into a `DyadicProtocol` and proves the bounds `DyadicProtocol.IsDistributionProtocol` used by
§8, from the following data on the parties of the hierarchy:

* a list of encoded frames `st t` at every stage, the initial frames raw and each held by one
  party;
* one original circuit for each change of the schedule, a bounded change in the sense of
  `QuantumCircuit.Party.OriginalCircuit.IsBoundedChange` from the reference vector of `st t` to
  `st (t + 1)`, whose participants are parties the event of the change uses;
* at the end of the schedule, a main frame read by the unit-square parties, with trivial holes,
  followed by other sheets whose holes satisfy the frame constraint and are at most `C L³` in
  number.

The construction of these frames along the schedule is not done here.

## Main results

* `card_eventUses_le`: an event of the hierarchy uses at most `19` parties.
* `exists_isDistributionProtocol_of_frames`: the assembled protocol satisfies the bounds of §8,
  including the pair-source bound when the changes of the schedule are source bounded.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`,
  `06-geometry.tex`, lines 12–53 (statement), and its proof: the counts (lines 572–583 and
  649–652), the lifetime and locality of the parties (lines 585–647), the initial copies
  (lines 658–667) and the final reference (lines 669–681); Theorem 5.2, item 3,
  `04-compression.tex`, lines 143–147.

## The trajectory of the dyadic protocol from its events

The schedule of Proposition 7.1 of the polynomial-PEPS manuscript is a list of events, the
repaintings of the squares and the resizes of the holes at the grid corners, each cut into a
fixed list of changes (`06-geometry.tex`, lines 82–100, 127–131 and 572–583). This file joins the
changes of the events into one trajectory of the sheets, and turns such a trajectory into a
protocol with the bounds of §8.

* `exists_frames_of_segments` : if the sheets pass, during each event, from its starting stack to
  the starting stack of the next event by bounded changes with at most `rs` pair sources in each
  monomial, whose participants the event uses, then one sequence of stacks along the whole schedule
  has its consecutive stages joined by such source-bounded changes.
* `exists_isDistributionProtocol_of_hasSourceBoundedChange` : the form of
  `exists_isDistributionProtocol_of_frames` in which each change of the schedule is only known to
  exist.

### References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`,
  `06-geometry.tex`, lines 12–53, and its proof: the levels and the repaintings (lines 82–100),
  the resizes (lines 127–131), the counts (lines 572–583 and 649–652), the initial copies
  (lines 658–667) and the final reference (lines 669–681).
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)

section

noncomputable section

open Finset

namespace TNLean.PEPS

namespace Approximation

open EncodedFrame ManyBody QuantumCircuit QuantumCircuit.Party Matrix
open QuantumCircuit.Party.OriginalCircuit

/-! ### The parties an event uses -/

variable {k : ℕ}

open Classical in
/-- **An event uses a bounded number of parties.** The repainting of a square uses at most
eighteen block parties, those of the blocks next to it at its level and at the level above, and
its placeholder; a junction resize uses at most nine block parties.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, item 2, `06-geometry.tex`,
lines 29–30, and lines 585–596. -/
theorem card_eventUses_le (e : ProtocolEvent k) :
    #{p : ProtocolParty k | EventUses e p} ≤ 19 := by
  let g : ProtocolParty k → (ℕ × ℕ × ℕ) ⊕ Unit :=
    Sum.elim (fun Q => .inl Q.toTriple) fun _ => .inr ()
  have hg : Set.InjOn g {p | EventUses e p} := by
    rintro (Q | S) hp (Q' | S') hp' h
    · exact congrArg Sum.inl (DyadicSquare.toTriple_injective k (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · change e = .inl S.val at hp
      change e = .inl S'.val at hp'
      exact congrArg Sum.inr (Subtype.ext (Sum.inl_injective (hp.symm.trans hp')))
  rcases e with S | J
  · let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
      if x.1 = 0 then ((S.1 : ℕ), (S.2.1 : ℕ) + x.2.1 - 1, (S.2.2 : ℕ) + x.2.2 - 1)
      else ((S.1 : ℕ) + 1, ((S.2.1 : ℕ) + x.2.1 - 1) / 2, ((S.2.2 : ℕ) + x.2.2 - 1) / 2)
    let T : Finset ((ℕ × ℕ × ℕ) ⊕ Unit) :=
      ((range 2 ×ˢ range 3 ×ˢ range 3).image f).disjSum {()}
    refine (card_le_card_of_injOn g (t := T) (fun p hp => ?_) fun p hp p' hp' h =>
      hg (by simpa using hp) (by simpa using hp') h).trans ?_
    · rcases p with Q | S'
      · obtain ⟨a, b, ha1, ha2, hb1, hb2, hown⟩ := (mem_filter.1 (mem_coe.1 hp)).2
        refine mem_coe.2 (inl_mem_disjSum.2 (mem_image.2 ?_))
        rcases hown with h | h
        · refine ⟨(0, a + 1 - S.2.1, b + 1 - S.2.2), ?_, ?_⟩
          · simp only [mem_product, mem_range]; omega
          · simp only [f, ite_true, h]; congr 2 <;> omega
        · refine ⟨(1, a + 1 - S.2.1, b + 1 - S.2.2), ?_, ?_⟩
          · simp only [mem_product, mem_range]; omega
          · simp only [f, one_ne_zero, ite_false, h]; congr 3 <;> omega
      · exact mem_coe.2 (inr_mem_disjSum.2 (mem_singleton_self _))
    · rw [card_disjSum, card_singleton]
      have := card_image_le (s := range 2 ×ˢ range 3 ×ˢ range 3) (f := f)
      simp only [card_product, card_range] at this
      omega
  · let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun x => ((J.1 : ℕ), (J.2.1 : ℕ) + x.1 - 2, (J.2.2 : ℕ) + x.2 - 2)
    refine (card_le_card_of_injOn g (t := ((range 3 ×ˢ range 3).image f).disjSum ∅)
      (fun p hp => ?_) fun p hp p' hp' h =>
        hg (by simpa using hp) (by simpa using hp') h).trans ?_
    · rcases p with Q | S'
      · obtain ⟨h0, h1, h2, h3, h4⟩ := (mem_filter.1 (mem_coe.1 hp)).2
        refine mem_coe.2 (inl_mem_disjSum.2 (mem_image.2
          ⟨(Q.toTriple.2.1 + 2 - J.2.1, Q.toTriple.2.2 + 2 - J.2.2), ?_, ?_⟩))
        · simp only [mem_product, mem_range]; omega
        · simp only [f]
          ext <;> simp only <;> omega
      · exact absurd (mem_filter.1 (mem_coe.1 hp)).2 Sum.inr_ne_inl
    · rw [card_disjSum, card_empty, add_zero]
      exact card_image_le.trans (by simp)

/-! ### The assembled protocol -/

/-- The padded side is at least every power of two below twice the side. -/
theorem pow_le_paddedSide {L k : ℕ} (h : 2 ^ k < 2 * L) : 2 ^ k ≤ paddedSide L := by
  have h1 : 2 ^ k < 2 ^ (Nat.clog 2 L + 1) := by
    have := le_paddedSide L
    rw [paddedSide] at this
    rw [pow_succ]
    omega
  exact Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right
    (by norm_num)).1 h1))

/-- A square of the padded hierarchy of `[0, 2 ^ k] ^ 2` is a square of the hierarchy of depth
`k`: its scale is at most `k` and its block indices are below `2 ^ (k - j)`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 64–65. -/
theorem HierarchySquare.lt_of_eq_pow {N k : ℕ} (hN : N = 2 ^ k) (S : HierarchySquare N) :
    S.val.1 < k + 1 ∧ S.val.2.1 < 2 ^ (k - S.val.1) ∧ S.val.2.2 < 2 ^ (k - S.val.1) := by
  obtain ⟨⟨j, x, y⟩, hx, hy⟩ := S
  subst hN
  dsimp only at hx hy ⊢
  have hj : j ≤ k := by
    have : 2 ^ j ≤ 2 ^ k := (Nat.le_mul_of_pos_right _ (by omega)).trans hx
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hsplit : (2 : ℕ) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hsplit] at hx hy
  have hx' := Nat.le_of_mul_le_mul_left hx (by positivity)
  have hy' := Nat.le_of_mul_le_mul_left hy (by positivity)
  omega

/-- **Events occupy segments of the schedule.** The changes of one event form a contiguous
segment of the protocol schedule: the events are listed without repetition, and each contributes
its changes in one block.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 82–87. -/
theorem protocolSchedule_fst_eq_of_le {k : ℕ} (large : DyadicSquare k → Bool) {i m j : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (hj : j < (protocolSchedule k large).length)
    {e : ProtocolEvent k} (hi : ((protocolSchedule k large)[i]'(by omega)).1 = e)
    (hj' : ((protocolSchedule k large)[j]).1 = e) :
    ((protocolSchedule k large)[m]'(by omega)).1 = e := by
  set l := eventSchedule k
  have hl : l.Nodup := nodup_eventSchedule k
  let key : ProtocolEvent k × RepaintOp → ℕ := fun x => l.idxOf x.1
  have hpos : l.Pairwise fun a b => l.idxOf a < l.idxOf b := by
    refine List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_
    rw [hl.idxOf_getElem a ha, hl.idxOf_getElem b hb]
    exact hab
  have hsorted : (protocolSchedule k large).Pairwise fun x y => key x ≤ key y := by
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, hpos.imp fun {a b} hab x hx y hy => ?_⟩
    · refine List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact hab.le
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < (protocolSchedule k large).length),
      key ((protocolSchedule k large)[a]'(by omega)) ≤ key ((protocolSchedule k large)[b]) :=
    fun {a b} hab hb => by
      rcases hab.lt_or_eq with hab | rfl
      · exact List.pairwise_iff_getElem.1 hsorted a b _ hb hab
      · exact le_rfl
  have hmem : ∀ x ∈ protocolSchedule k large, x.1 ∈ l := fun x hx => by
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact ha
  have h1 := hle him (by omega)
  have h2 := hle hmj hj
  simp only [key, hi, hj'] at h1 h2
  exact (List.idxOf_inj (hmem _ (List.getElem_mem _))).1 (le_antisymm h2 h1)

/-- **The party of each square of the hierarchy.** When the padded side is `2 ^ k`, each aligned
square of the padded square, including the root square, is assigned its block party.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 19–20 and 64–67. -/
def protocolSquareParty {L k : ℕ} (hN : paddedSide L = 2 ^ k)
    (S : HierarchySquare (paddedSide L)) : ProtocolParty k :=
  .inl ⟨⟨S.val.1, (S.lt_of_eq_pow hN).1⟩, ⟨S.val.2.1, (S.lt_of_eq_pow hN).2.1⟩,
    ⟨S.val.2.2, (S.lt_of_eq_pow hN).2.2⟩⟩

/-- The party of a square of the hierarchy is attached to that square.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 19–20 and 64–67. -/
theorem toTriple_protocolSquareParty {L k : ℕ} (hN : paddedSide L = 2 ^ k)
    (S : HierarchySquare (paddedSide L)) :
    (protocolSquareParty hN S).square.toTriple = S.val := rfl

/-- Distinct squares of the hierarchy have distinct block parties.

Polynomial-PEPS manuscript, `06-geometry.tex`, line 67: “A different party is assigned to each
dyadic square.” -/
theorem protocolSquareParty_injective {L k : ℕ} (hN : paddedSide L = 2 ^ k) :
    Function.Injective (protocolSquareParty hN) := fun S S' h => Subtype.ext (by
  rw [← toTriple_protocolSquareParty hN S, ← toTriple_protocolSquareParty hN S', h])

/-- **Additional parties.** When `L ≤ 2 ^ k < 2 L`, every party other than a block party of
`protocolSquareParty` is the placeholder of a non-root square `S`, placed at `S` and used only by
the repainting of `S`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 19–22, 35–37, and 91–95. -/
theorem exists_eq_inr_of_notMem_range_protocolSquareParty {L k : ℕ} (hN : paddedSide L = 2 ^ k)
    (p : ProtocolParty k) (hp : p ∉ Set.range (protocolSquareParty hN)) :
    ∃ R : RepaintedSquare k, p = .inr R := by
  rcases p with T | R
  · refine (hp ⟨⟨T.toTriple, ?_⟩, ?_⟩).elim
    · rw [hN]; exact (protocolPlacement_inGrid k) (.inl T)
    · exact congrArg Sum.inl (DyadicSquare.toTriple_injective k
        (toTriple_protocolSquareParty hN _))
  · exact ⟨R, rfl⟩

/-- A sum of natural numbers bounded by `C x` with `0 < x` forces `0 ≤ C`; applied to the hole
counts of the frozen sheets (`06-geometry.tex:653–656`). -/
theorem nonneg_of_sum_map_natCast_le_mul {α : Type*} {l : List α} {f : α → ℕ} {C x : ℝ}
    (h : (l.map fun a => (f a : ℝ)).sum ≤ C * x) (hx : 0 < x) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((List.sum_nonneg fun y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
    positivity).trans h) hx

/-- The event of the change `t` of a protocol whose changes `1, …, n` follow the schedule; the
root square is assigned to the other changes. -/
private def eventAt (large : DyadicSquare k → Bool) (t : ℕ) : ProtocolEvent k :=
  if h : 0 < t ∧ t - 1 < (protocolSchedule k large).length then
    ((protocolSchedule k large)[t - 1]'h.2).1 else .inl (rootSquare k)

/-- The square repainted by the change `t` of such a protocol, if there is one. -/
private def repaintedSquareAt (large : DyadicSquare k → Bool) (t : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if 0 < t ∧ t - 1 < (protocolSchedule k large).length then
    Sum.elim (fun S => some S.toTriple) (fun _ => none) (eventAt large t) else none

private theorem eventAt_eq {large : DyadicSquare k → Bool} {t : ℕ}
    (h : 0 < t ∧ t - 1 < (protocolSchedule k large).length) :
    eventAt large t = ((protocolSchedule k large)[t - 1]'h.2).1 := by
  rw [eventAt, dite_eq_left h]

private theorem repaintedSquareAt_eq_some_iff {large : DyadicSquare k → Bool} {t : ℕ}
    {S : ℕ × ℕ × ℕ} : repaintedSquareAt large t = some S ↔
      (0 < t ∧ t - 1 < (protocolSchedule k large).length) ∧
        ∃ T : DyadicSquare k, eventAt large t = .inl T ∧ T.toTriple = S := by
  unfold repaintedSquareAt
  split_ifs with h
  · rcases eventAt large t with T | J <;> simp [h]
  · simp [h]

private theorem exists_hierarchySquare_of_repaintedSquareAt {L : ℕ} (hN : paddedSide L = 2 ^ k)
    {large : DyadicSquare k → Bool} {t : ℕ} {S : ℕ × ℕ × ℕ}
    (hS : repaintedSquareAt large t = some S) :
    ∃ S' : HierarchySquare (paddedSide L), S'.val = S ∧ 2 ^ S.1 < paddedSide L := by
  obtain ⟨h, T, hT, rfl⟩ := repaintedSquareAt_eq_some_iff.1 hS
  have hsch : (.inl T : ProtocolEvent k) ∈ eventSchedule k := by
    rw [← hT, eventAt_eq h]
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 (List.getElem_mem (l := protocolSchedule k large) h.2)
    obtain ⟨_, -, hx⟩ := List.mem_map.1 hx
    rw [← hx]
    exact ha
  have hTk : (T.1 : ℕ) < k := mem_eventSchedule.1 hsch
  refine ⟨⟨T.toTriple, by rw [hN]; exact (protocolPlacement_inGrid k) (.inl T)⟩, rfl, ?_⟩
  change 2 ^ (T.1 : ℕ) < paddedSide L
  rw [hN]
  exact Nat.pow_lt_pow_right (by norm_num) hTk

/-- The changes that repaint a square form a segment. -/
private theorem repaintedSquareAt_eq_some_of_le {large : DyadicSquare k → Bool} {t₁ t t₂ : ℕ}
    {S : ℕ × ℕ × ℕ} (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) (hS₁ : repaintedSquareAt large t₁ = some S)
    (hS₂ : repaintedSquareAt large t₂ = some S) : repaintedSquareAt large t = some S := by
  obtain ⟨g₁, T, hT, rfl⟩ := repaintedSquareAt_eq_some_iff.1 hS₁
  obtain ⟨g₂, T', hT', hTT⟩ := repaintedSquareAt_eq_some_iff.1 hS₂
  obtain rfl := DyadicSquare.toTriple_injective k hTT
  have ht : 0 < t ∧ t - 1 < (protocolSchedule k large).length := ⟨by omega, by omega⟩
  rw [eventAt_eq g₁] at hT
  rw [eventAt_eq g₂] at hT'
  exact repaintedSquareAt_eq_some_iff.2 ⟨ht, _, (eventAt_eq ht).trans
    (protocolSchedule_fst_eq_of_le large (by omega) (by omega) g₂.2 hT hT'), rfl⟩

/-- If the middle circuits of a chain have at most one nonprivate gate, with participants in `S`,
and are bounded, and its first and last circuits have no nonprivate gate, then every stage has
these properties. -/
private theorem chainStep_bounds {P : Type} [DecidableEq P] {A Z : P → Type} {B : ℕ → P → Type}
    [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] [∀ t p, Fintype (B t p)]
    [∀ t p, DecidableEq (B t p)] [∀ p, Fintype (Z p)] [∀ p, DecidableEq (Z p)] {n r K : ℕ}
    {c₀ : OriginalCircuit A (B 0)} {c : ∀ t, OriginalCircuit (B t) (B (t + 1))}
    {e : OriginalCircuit (B n) Z} (S : ℕ → Set P) (h₀ : c₀.nonprivateCount = 0)
    (hc : ∀ t < n, (c t).nonprivateCount ≤ 1 ∧
      (∀ g, (↑((c t).participants g) : Set P) ⊆ S (t + 1)) ∧
      (c t).IsExpansionBounded r K ∧ (c t).IsMonomialBounded K ∧ (c t).IsSourceBounded r)
    (he : e.nonprivateCount = 0) (t : ℕ) :
    (chainStep c₀ c e t).nonprivateCount ≤ 1 ∧
      (¬(0 < t ∧ t ≤ n) → (chainStep c₀ c e t).nonprivateCount = 0) ∧
      (∀ g, (↑((chainStep c₀ c e t).participants g) : Set P) ⊆ S t) ∧
      (chainStep c₀ c e t).IsExpansionBounded r K ∧ (chainStep c₀ c e t).IsMonomialBounded K ∧
      (chainStep c₀ c e t).IsSourceBounded r := by
  let Q : ℕ → ∀ (X Y : P → Type) [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
      [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)], OriginalCircuit X Y → Prop :=
    fun t _ _ _ _ _ _ w => w.nonprivateCount ≤ 1 ∧
      (¬(0 < t ∧ t ≤ n) → w.nonprivateCount = 0) ∧
      (∀ g, (↑(w.participants g) : Set P) ⊆ S t) ∧
      w.IsExpansionBounded r K ∧ w.IsMonomialBounded K ∧ w.IsSourceBounded r
  have hzero : ∀ t (X Y : P → Type) [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
      [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] (w : OriginalCircuit X Y),
      w.nonprivateCount = 0 → Q t X Y w := fun t X Y _ _ _ _ w hw =>
    ⟨hw.trans_le zero_le_one, fun _ => hw,
      fun g ↦ ((isEmpty_nonprivateLocations_of_nonprivateCount_eq_zero hw).false g).elim,
      isExpansionBounded_of_nonprivateCount_eq_zero hw _ _,
      isMonomialBounded_of_nonprivateCount_eq_zero hw _,
      isSourceBounded_of_nonprivateCount_eq_zero hw _⟩
  exact chainStep_induction Q
    (fun t _ _ _ _ _ _ _ _ _ _ _ _ w hX hY h => ⟨by simpa using h.1, fun ht => by
        simpa using h.2.1 ht,
      forall_participants_castSystems (Q := fun D ↦ (↑D : Set P) ⊆ S t) w hX hY h.2.2.1,
      (isExpansionBounded_castSystems w hX hY).mpr h.2.2.2.1,
      (isMonomialBounded_castSystems w hX hY).mpr h.2.2.2.2.1,
      (isSourceBounded_castSystems w hX hY).mpr h.2.2.2.2.2⟩)
    (hzero 0 _ _ c₀ h₀)
    (fun t ht => ⟨(hc t ht).1, fun h => absurd ⟨Nat.succ_pos t, ht⟩ h, (hc t ht).2⟩)
    (hzero _ _ _ e he) (fun t _ => hzero _ _ _ _ rfl) t

/-- When every stage has at most one gate, at most one gate belongs to each change. -/
private theorem card_sigma_fiber_le_one {m n : ℕ} {Γ : Fin m → Type*} [Fintype (Σ i, Γ i)]
    (hΓ : ∀ i, Subsingleton (Γ i)) (hpos : ∀ γ : Σ i, Γ i, 0 < (γ.1 : ℕ))
    (f : (Σ i, Γ i) → Fin n) (hf : ∀ γ, (f γ : ℕ) = γ.1 - 1) (t : Fin n) :
    #{γ | f γ = t} ≤ 1 := by
  refine card_le_one.2 fun γ hγ γ' hγ' => ?_
  simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, hf] at hγ hγ'
  have h1 := hpos γ
  have h2 := hpos γ'
  obtain ⟨i, g⟩ := γ
  obtain ⟨i', g'⟩ := γ'
  obtain rfl : i = i' := Fin.ext (by dsimp only at hγ hγ' h1 h2; omega)
  rw [(hΓ i).elim g g']

/-- The reference vectors of equal lists of frames agree along the identification of their
registers. -/
private theorem castVector_framesRef {L q : ℕ} [NeZero q]
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)))
    {Fs₁ Fs₂ : List (Frame (cellCenterPos L) q (ProtocolParty k))} (h : Fs₁ = Fs₂) :
    castVector (congrArg (framesSystem q (cellCenterPos L) · fun _ ↦ Unit) h) (framesRef Ω Fs₁) =
      framesRef Ω Fs₂ := by
  subst h
  rfl

/-- **A protocol from a bounded trajectory of sheets.** Let `L ≥ 2` and `L ≤ 2 ^ k < 2 L`, let
`‖Ω‖ = 1`, and let `st t` be lists of encoded frames on the parties of the hierarchy of
`[0, 2 ^ k] ^ 2`, read at the cell centers, such that:

* the frames of `st 0` have no holes, and each is held entirely by one party `holder F`;
* for every change `t` of the schedule there is an original circuit `c t` from the registers of
  `st t` to those of `st (t + 1)` that is a bounded change from the reference vector of `st t` to
  that of `st (t + 1)`, with participants used by the event of the change, at most `r` pair
  effects and at most `r` pair sources per monomial, at most `K ≤ C_K L ^ kK` monomials and
  coefficient sum, and error `ε ≤ C_E L⁻²⁰`;
* at the end of the schedule the frames are `M :: Fs`, where the raw owner of every site in the
  main frame `M` is its unit-square party and the holes of `M` are trivial, every hole of the
  other sheets satisfies the frame constraint at accuracy `L⁻⁶⁰`, and the other sheets carry at
  most `C_E L³` holes.

If `C_N ≥ 5042`, there is a dyadic protocol with the bounds of
`DyadicProtocol.IsDistributionProtocol` for `Ω`, the count constant `C_N`, the expansion constant
`C_K`, the error constant `C_E`, and the constants `b = 64 · 189`, `kK` and
`r`, including the bound `r` on the pair sources of each monomial. Its initial memory is the
memory of the raw frames `st 0`, each held privately by one party, with the product initial
vector of their reference vectors; its first change is empty, then come the changes of the
schedule, and its last change is the final regrouping into the physical registers.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, `06-geometry.tex`, lines 12–53,
and its proof, lines 572–681; Theorem 5.2, item 3, `04-compression.tex`, lines 143–147. -/
theorem exists_isDistributionProtocol_of_frames {L q k : ℕ} [NeZero q] (hL : 2 ≤ L)
    (hkL : L ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * L) (large : DyadicSquare k → Bool)
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hΩ : ‖Ω‖ = 1)
    (st : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)))
    (hne : ∀ t ≤ (protocolSchedule k large).length, st t ≠ [])
    (holder : Frame (cellCenterPos L) q (ProtocolParty k) → ProtocolParty k)
    (hraw : ∀ F ∈ st 0, F.holes = []) (hown : ∀ F ∈ st 0, ∀ x, F.owner x = holder F)
    (c : ∀ t, OriginalCircuit (framesSystem q (cellCenterPos L) (st t) fun _ ↦ Unit)
      (framesSystem q (cellCenterPos L) (st (t + 1)) fun _ ↦ Unit))
    {r K kK : ℕ} {C_N C_K C_E ε : ℝ}
    (hc : ∀ t (ht : t < (protocolSchedule k large).length),
      (c t).IsBoundedChange {p | EventUses ((protocolSchedule k large)[t]).1 p} r K ε
        (framesRef Ω (st t)) (framesRef Ω (st (t + 1))))
    (hsrc : ∀ t < (protocolSchedule k large).length, (c t).IsSourceBounded r)
    (M : Frame (cellCenterPos L) q (ProtocolParty k))
    (Fs : List (Frame (cellCenterPos L) q (ProtocolParty k)))
    (hfin : st (protocolSchedule k large).length = M :: Fs)
    (hMown : ∀ v, M.owner v = .inl (unitSquare hkL v)) (hM : ∀ h ∈ M.holes, h.patch.outer = ∅)
    (hε : ∀ F ∈ Fs, ∀ h ∈ F.holes, ‖toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹)
    (hholes : (Fs.map fun F => (F.holes.length : ℝ)).sum ≤ C_E * (L : ℝ) ^ 3)
    (hC : 5042 ≤ C_N) (hK : (K : ℝ) ≤ C_K * (L : ℝ) ^ kK) (hεC : ε ≤ C_E / (L : ℝ) ^ 20) :
    ∃ D : DyadicProtocol L q (ProtocolParty k),
      D.IsDistributionProtocol Ω C_N C_K C_E (64 * 189) kK r := by
  classical
  set n := (protocolSchedule k large).length with hn
  -- the initial reference vector is the product of the vectors of the copies held by the parties
  have hcard : ∀ F ∈ st 0, ∀ p ≠ holder F, Fintype.card (F.system p) = 1 := fun F hF p hp ↦
    Frame.card_system_eq_one_of_holes_eq_nil (hraw F hF) (hown F hF) hp
  let φ : ∀ p, EuclideanSpace ℂ (framesSystem q (cellCenterPos L) (st 0) (fun _ ↦ Unit) p) :=
    fun p ↦ heldRef Ω holder p (st 0)
  have hφ1 : ∀ p, ‖φ p‖ = 1 := fun p ↦ norm_heldRef Ω holder p (st 0) hcard fun F hF ↦ by
    rw [F.norm_regRef, F.norm_refVec_of_holes_eq_nil (hraw F hF), hΩ]
  let x₀ : EuclideanSpace ℂ (Config (framesSystem q (cellCenterPos L) (st 0) fun _ ↦ Unit)) :=
    WithLp.toLp 2 (productVector fun p x ↦ φ p x)
  have hφ : x₀ = framesRef Ω (st 0) := toLp_productVector_heldRef Ω holder (st 0) hcard
  have hinj : Function.Injective M.owner := fun v w h => by
    rw [hMown, hMown] at h
    exact unitSquare_injective hkL (Sum.inl_injective h)
  let d : ProtocolParty k → ℕ := fun p => if p ∈ Set.range M.owner then q else 1
  have hd : ∀ x, d (M.owner x) = q := fun x => by simp [d]
  have hd1 : ∀ p ∉ Set.range M.owner, d p = 1 := fun p hp => by simp only [d]; exact ite_eq_right hp
  have hrange : Set.range (fun v => (.inl (unitSquare hkL v) : ProtocolParty k)) =
      Set.range M.owner := congrArg Set.range (funext hMown).symm
  have hsysn : framesSystem q (cellCenterPos L) (M :: Fs) (fun _ ↦ Unit) =
      framesSystem q (cellCenterPos L) (st n) fun _ ↦ Unit :=
    congrArg (framesSystem q (cellCenterPos L) · fun _ ↦ Unit) hfin.symm
  let e := (readoutCircuit d M Fs (fun _ ↦ Unit) hinj hd hd1).castSystems hsysn rfl
  have he0 : e.nonprivateCount = 0 := by
    simp only [e, nonprivateCount_castSystems, nonprivateCount_readoutCircuit]
  have hN : paddedSide L = 2 ^ k :=
    le_antisymm (paddedSide_le_of_le_pow hkL) (pow_le_paddedSide hk2)
  let c₀ := OriginalCircuit.done (framesSystem q (cellCenterPos L) (st 0) fun _ ↦ Unit)
  let D : DyadicProtocol L q (ProtocolParty k) :=
    { placement := protocolPlacement k
      changes := n + 2
      system := chainSystem (framesSystem q (cellCenterPos L) (st 0) fun _ ↦ Unit)
        (fun t => framesSystem q (cellCenterPos L) (st t) fun _ ↦ Unit) n
        (physicalSystem d (readoutPrivate M Fs fun _ ↦ Unit))
      fintype_system := instFintypeChainSystem _ _ _ _
      decidableEq_system := instDecidableEqChainSystem _ _ _ _
      fintype_privateOutput := fun _ ↦ inferInstance
      decidableEq_privateOutput := fun _ ↦ inferInstance
      initialVector := φ
      norm_initialVector := hφ1
      step := chainStep c₀ c e
      reference := chainVec x₀ (fun t => framesRef Ω (st t))
        (toEuclideanLin e.op (framesRef Ω (st n)))
      reference_zero := rfl
      site := fun v => .inl (unitSquare hkL v)
      site_injective := fun v w h => unitSquare_injective hkL (Sum.inl_injective h)
      placement_site := fun v => ⟨rfl, rfl, rfl⟩
      physicalDimension := d
      physicalDimension_site := fun v => by rw [← hMown]; exact hd v
      physicalDimension_eq_one := fun p hp => hd1 p (by rwa [← hrange])
      privateOutput := readoutPrivate M Fs fun _ ↦ Unit
      finalSystemEquiv := fun p ↦
        Equiv.cast (congrFun (chainSystem_succ_of_lt (Nat.lt_succ_self n)) p)
      squareParty := protocolSquareParty hN
      repaintingSquare := repaintedSquareAt large
      frames := fun t => st (t - 1) }
  let _ : ∀ t p, Fintype (D.system t p) := D.fintype_system
  let _ : ∀ t p, DecidableEq (D.system t p) := D.decidableEq_system
  -- the properties of every change
  have hQ := chainStep_bounds (c₀ := c₀) (c := c) (e := e) (r := r) (K := K)
    (fun t => {p | EventUses (eventAt large t) p}) rfl
    (fun t ht => ⟨(hc t ht).nonprivateCount_le,
      fun g => by rw [eventAt_eq ⟨Nat.succ_pos t, ht⟩]; exact (hc t ht).participants_subset g,
      (hc t ht).isExpansionBounded, (hc t ht).isMonomialBounded, hsrc t ht⟩) he0
  -- the gates of the protocol belong to the changes of the schedule
  have hgate : ∀ t, (D.step t).nonprivateLocations → 0 < t ∧ t - 1 < n := fun t g => by
    by_contra h
    have h' : ¬(0 < t ∧ t ≤ n) := fun h' => h ⟨h'.1, by omega⟩
    exact (isEmpty_nonprivateLocations_of_nonprivateCount_eq_zero ((hQ t).2.1 h')).false g
  -- an additional party is the placeholder of a non-root square, used only by its repainting
  have hadd : ∀ p, p ∉ Set.range D.squareParty → ∃ S : HierarchySquare (paddedSide L),
      2 ^ S.val.1 < paddedSide L ∧
        (D.placement.scale p, D.placement.blockX p, D.placement.blockY p) = S.val ∧
        ∀ t < D.changes, ∀ g, p ∈ (D.step t).participants g → D.repaintingSquare t = some S.val :=
          by
    intro p hp
    obtain ⟨R, rfl⟩ := exists_eq_inr_of_notMem_range_protocolSquareParty hN p hp
    refine ⟨⟨R.val.toTriple, by rw [hN]; exact (protocolPlacement_inGrid k) (.inr R)⟩, ?_, rfl,
      fun t _ g hg => ?_⟩
    · change 2 ^ (R.val.1 : ℕ) < paddedSide L
      rw [hN]
      exact Nat.pow_lt_pow_right (by norm_num) R.property
    · exact repaintedSquareAt_eq_some_iff.2 ⟨hgate t g, R.val, (hQ t).2.2.1 g (mem_coe.2 hg), rfl⟩
  have hrs_near : ∀ t < D.changes, ∀ S, D.repaintingSquare t = some S →
      ∀ g, ∀ p ∈ (D.step t).participants g,
        S.1 ≤ D.placement.scale p + 1 ∧ D.placement.scale p ≤ S.1 + 1 ∧
          Nat.dist (D.placement.anchor p).1 (dyadicAnchor S.1 S.2.1) ≤ 64 * 189 * 2 ^ S.1 ∧
          Nat.dist (D.placement.anchor p).2 (dyadicAnchor S.1 S.2.2) ≤ 64 * 189 * 2 ^ S.1 := by
    intro t _ S hS g p hp
    obtain ⟨-, T, hT, rfl⟩ := repaintedSquareAt_eq_some_iff.1 hS
    have hu : EventUses (eventAt large t) p := (hQ t).2.2.1 g (mem_coe.2 hp)
    rw [hT] at hu
    obtain ⟨h1, h2, h3, h4⟩ := near_of_eventUses_repaint hu
    have hpow : 6 * 2 ^ (T.1 : ℕ) ≤ 64 * 189 * 2 ^ (T.1 : ℕ) :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact ⟨Nat.le_succ_of_le h1, h2, h3.le.trans hpow, h4.le.trans hpow⟩
  -- the initial copies of `Ω`, each held privately by one party
  have hinit : D.frames 0 ≠ [] ∧ ∃ holder : Frame (cellCenterPos L) q (ProtocolParty k) →
      ProtocolParty k, (∀ F ∈ D.frames 0, F.holes = [] ∧ ∀ x, F.owner x = holder F) ∧
        ∃ e : ∀ p, D.system 0 p ≃ framesSystem q (cellCenterPos L) (D.frames 0) (fun _ ↦ Unit) p,
          ∀ [NeZero q], ∀ p, D.initialVector p = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (e p).symm (heldRef Ω holder p (D.frames 0)) := by
    refine ⟨hne 0 (Nat.zero_le _), holder, fun F hF => ⟨hraw F hF, hown F hF⟩,
      fun _ ↦ Equiv.refl _, fun p ↦ ?_⟩
    ext x
    rfl
  -- the intermediate reference vectors are the reference vectors of the frames
  have hframes : ∀ [NeZero q], ∀ t, 0 < t → t < D.changes →
      (∀ F ∈ D.frames t, ‖F.refVec Ω‖ ≤ 1) ∧
        ∃ e : ∀ p, D.system t p ≃ framesSystem q (cellCenterPos L) (D.frames t) (fun _ ↦ Unit) p,
          D.reference t = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight e).symm
            (framesRef Ω (D.frames t)) := by
    intro _ t ht0 htn
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hs : s ≤ n := by change s + 1 < n + 2 at htn; omega
    exact ⟨fun F _ => (F.norm_refVec_le Ω).trans hΩ.le, fun p ↦ Equiv.cast (congrFun
      (chainSystem_succ_of_le (A := framesSystem q (cellCenterPos L) (st 0) fun _ ↦ Unit)
        (B := fun t => framesSystem q (cellCenterPos L) (st t) fun _ ↦ Unit)
        (Z := physicalSystem d (readoutPrivate M Fs fun _ ↦ Unit)) hs) p),
      chainVec_succ_of_le x₀ (fun t => framesRef Ω (st t))
        (toEuclideanLin e.op (framesRef Ω (st n))) hs⟩
  -- every intermediate stage has a frame
  have hnil : ∀ t, 0 < t → t < D.changes → D.frames t ≠ [] := fun t ht0 htn =>
    hne (t - 1) (by change t < n + 2 at htn; omega)
  -- before the readout, the main frame is held by the parties of the sites
  have hmain : ∃ M' Fs', D.frames (D.changes - 1) = M' :: Fs' ∧ ∀ v, M'.owner v = D.site v :=
    ⟨M, Fs, by change st (n + 2 - 1 - 1) = _; simpa using hfin, hMown⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hC0 : 0 ≤ C_N := by linarith
  have hCE : 0 ≤ C_E := nonneg_of_sum_map_natCast_le_mul hholes (by positivity)
  let chg : D.Gate → Fin n := fun γ => ⟨(γ.1 : ℕ) - 1, (hgate γ.1 γ.2).2⟩
  have hchg : ∀ t, #{γ | chg γ = t} ≤ 1 :=
    card_sigma_fiber_le_one (fun i => Fintype.card_le_one_iff_subsingleton.1
      ((card_nonprivateLocations _).trans_le (hQ i).1)) (fun γ => (hgate γ.1 γ.2).1) chg
      fun _ => rfl
  refine ⟨D, ⟨?_, ?_, fun j r s => (protocolPlacement_blockBounded k j r s).trans (by norm_num),
    protocolSquareParty_injective hN, fun _ => rfl, hadd,
    fun _ _ hS => exists_hierarchySquare_of_repaintedSquareAt hN hS,
    fun _ _ _ _ h₁ h₂ hS₁ hS₂ => repaintedSquareAt_eq_some_of_le h₁ h₂ hS₁ hS₂, hrs_near, hinit,
    ?_, fun t _ => (hQ t).1.trans (by norm_num), fun t _ g => ?_,
    fun t _ => isMonomialBounded_mono _ (hQ t).2.2.2.2.1 (Nat.le_floor (by exact_mod_cast hK)),
    fun t _ => isExpansionBounded_mono _ (hQ t).2.2.2.1 le_rfl hK, fun p => ?_,
    fun t _ g p hp p' hp' => EventUses.scale_le ((hQ t).2.2.1 g hp) ((hQ t).2.2.1 g hp'),
    fun t _ g p hp p' hp' => ?_, hframes, hnil, hmain, fun t _ => ?_, ?_,
    fun t _ => (hQ t).2.2.2.2.2⟩⟩
  · exact fun p => ⟨((protocolPlacement_inGrid k) p).1.trans (pow_le_paddedSide hk2),
      ((protocolPlacement_inGrid k) p).2.trans (pow_le_paddedSide hk2)⟩
  · have h := three_mul_card_protocolParty_lt hk2
    have h' : (3 * Fintype.card (ProtocolParty k) : ℝ) ≤ 32 * (L : ℝ) ^ 2 := by exact_mod_cast h.le
    nlinarith [sq_nonneg (L : ℝ)]
  · have h := length_protocolSchedule_le_cube hk2 large
    have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
    change ((n + 2 : ℕ) : ℝ) ≤ C_N * (L : ℝ) ^ 3
    push_cast
    nlinarith
  · exact (card_le_card fun p hp => by
      simpa using (hQ t).2.2.1 g (mem_coe.2 hp)).trans ((card_eventUses_le (eventAt large t)).trans
        (by norm_num))
  · rw [DyadicProtocol.participation_eq_card]
    exact (participation_le_of_schedule chg hchg p _ fun γ hγ => by
      have h := (hQ γ.1).2.2.1 γ.2 hγ
      rwa [eventAt_eq (hgate γ.1 γ.2)] at h).trans (by norm_num)
  · have h := EventUses.anchor_dist_le ((hQ t).2.2.1 g hp) ((hQ t).2.2.1 g hp')
    exact ⟨h.1.trans (Nat.mul_le_mul_right _ (by norm_num)),
      h.2.trans (Nat.mul_le_mul_right _ (by norm_num))⟩
  · have hδ : 0 ≤ C_E / (L : ℝ) ^ 20 := div_nonneg hCE (by positivity)
    refine norm_chainStep_op_sub_le (c₀ := c₀) (c := c) (e := e) (x₀ := x₀)
      (y := fun t => framesRef Ω (st t)) (z := toEuclideanLin e.op (framesRef Ω (st n)))
      (fun _ => C_E / (L : ℝ) ^ 20) ?_ (fun t ht => (hc t ht).norm_op_sub_le.trans hεC)
      (by simpa using hδ) (fun _ _ => hδ) t
    simpa only [c₀, OriginalCircuit.op_done, Matrix.toLpLin_one, LinearMap.id_apply, hφ, sub_self,
      norm_zero] using hδ
  · refine D.exists_reference_changes_of_readoutCircuit M Fs (fun _ ↦ Unit) hinj hM
      (fun v => (hMown v).symm) (fun _ ↦ Equiv.refl _) hΩ (by omega) hε hholes
      (ξ := EuclideanSpace.single (fun _ ↦ ()) 1) (by simp) ?_
    have hz : D.reference D.changes = _ :=
      chainVec_succ_of_lt x₀ (fun t => framesRef Ω (st t))
        (toEuclideanLin e.op (framesRef Ω (st n))) (Nat.lt_succ_self n)
    rw [hz, ← castVector_framesRef Ω hfin.symm, toEuclideanLin_op_castSystems]
    rfl

end Approximation

end TNLean.PEPS
end

end

section

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame ManyBody QuantumCircuit QuantumCircuit.Party Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] {pos : ι → ℝ × ℝ}
  {Party : Type} [Fintype Party] [DecidableEq Party] {Ω : EuclideanSpace ℂ (ι → Fin q)}
  {W : Party → Type} [∀ p, Fintype (W p)] [∀ p, DecidableEq (W p)]
  {ξ : EuclideanSpace ℂ (Config W)} {r K rs : ℕ} {ε : ℝ}

/-- **Joining the changes of the events.** Let `es` be a list of events, each with a list of
changes `ops e`, and let `b i` be the stack of sheets at the start of the event number `i`. If,
for each event, stacks `seg i j` lead from `b i` to `b (i + 1)` through as many bounded changes
with at most `rs` pair sources in each monomial as the event has changes, with participants in `U`
of the event, then one sequence of stacks leads from `b 0` to the stack after the last event. Its
change number `t` has the same pair-source bound and participants in `U` of the event of the change
number `t` of the schedule. Every stack of the sequence is a stack of some event, so a property
`Q` of all these stacks holds along the whole sequence.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 82–100, 127–131 and 572–583. -/
theorem exists_frames_of_segments {E α : Type*} (U : E → Set Party) (ops : E → List α)
    (Q : List (Frame pos q Party) → Prop) :
    ∀ (es : List E) (b : ℕ → List (Frame pos q Party))
      (seg : ℕ → ℕ → List (Frame pos q Party)), (∀ i, seg i 0 = b i) →
      (∀ i (hi : i < es.length), seg i (ops es[i]).length = b (i + 1)) →
      (∀ i (hi : i < es.length), ∀ j < (ops es[i]).length,
        HasSourceBoundedChange Ω (seg i j) (seg i (j + 1)) ξ (U es[i]) r K rs ε) →
      (∀ i, Q (b i)) → (∀ i (hi : i < es.length), ∀ j ≤ (ops es[i]).length, Q (seg i j)) →
      ∃ st : ℕ → List (Frame pos q Party), st 0 = b 0 ∧
        st (es.flatMap fun e => (ops e).map (e, ·)).length = b es.length ∧
        (∀ t (ht : t < (es.flatMap fun e => (ops e).map (e, ·)).length),
          HasSourceBoundedChange Ω (st t) (st (t + 1)) ξ
            (U ((es.flatMap fun e => (ops e).map (e, ·))[t]).1) r K rs ε) ∧ ∀ t, Q (st t)
  | [], b, _, _, _, _, hQb, _ => ⟨b, rfl, rfl, fun t ht => absurd ht (by simp), hQb⟩
  | e :: es, b, seg, h0, hm, hstep, hQb, hQ => by
    obtain ⟨st', h0', hm', hstep', hQ'⟩ := exists_frames_of_segments U ops Q es
      (fun i => b (i + 1)) (fun i => seg (i + 1)) (fun i => h0 (i + 1))
      (fun i hi => hm (i + 1) (by simpa using hi)) (fun i hi => hstep (i + 1) (by simpa using hi))
      (fun i => hQb (i + 1)) (fun i hi => hQ (i + 1) (by simpa using hi))
    set m := (ops e).length with hm_def
    have hseg : seg 0 m = st' 0 := by rw [h0']; exact hm 0 (by simp)
    let st : ℕ → List (Frame pos q Party) := fun t => if t ≤ m then seg 0 t else st' (t - m)
    have hst : ∀ t, m ≤ t → st t = st' (t - m) := fun t ht => by
      rcases ht.lt_or_eq with ht | rfl
      · simp only [st, show ¬t ≤ m by omega, ite_false]
      · simp only [st, le_refl, ite_true, Nat.sub_self, hseg]
    have hlen : ((e :: es).flatMap fun e => (ops e).map (e, ·)).length =
        m + (es.flatMap fun e => (ops e).map (e, ·)).length := by
      simp [List.flatMap_cons, hm_def]
    refine ⟨st, by simp only [st, Nat.zero_le, ite_true, h0], ?_, fun t ht => ?_, fun t => ?_⟩
    · rw [hlen, hst _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hm']
      rfl
    swap
    · by_cases htm : t ≤ m
      · simp only [st, htm, ite_true]
        exact hQ 0 (by simp) t htm
      · simp only [st, htm, ite_false]
        exact hQ' _
    · rw [hlen] at ht
      simp only [List.flatMap_cons]
      rcases Nat.lt_or_ge t m with htm | htm
      · rw [List.getElem_append_left (by simpa using htm)]
        simp only [List.getElem_map]
        have h1 : st t = seg 0 t := by simp only [st, htm.le, ite_true]
        have h2 : st (t + 1) = seg 0 (t + 1) := by simp only [st, show t + 1 ≤ m from htm, ite_true]
        rw [h1, h2]
        exact hstep 0 (by simp) t htm
      · rw [List.getElem_append_right (by simpa using htm)]
        rw [hst t htm, hst (t + 1) (by omega), show t + 1 - m = t - m + 1 by omega]
        simpa [hm_def] using hstep' (t - m) (by omega)

/-- **A protocol from the existence of the changes.** The form of
`exists_isDistributionProtocol_of_frames` in which each change of the schedule is a bounded change
of the sheets with at most `r` pair effects and at most `r` pair sources in each monomial, given by
its existence.

Polynomial-PEPS manuscript, Proposition 7.1 `prop:protocol`, `06-geometry.tex`, lines 12–53,
and its proof, lines 572–681; Theorem 5.2, item 3, `04-compression.tex`, lines 143–147. -/
theorem exists_isDistributionProtocol_of_hasSourceBoundedChange {L k : ℕ} (hL : 2 ≤ L)
    (hkL : L ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * L) (large : DyadicSquare k → Bool)
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hΩ : ‖Ω‖ = 1)
    (st : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)))
    (hne : ∀ t ≤ (protocolSchedule k large).length, st t ≠ [])
    (holder : Frame (cellCenterPos L) q (ProtocolParty k) → ProtocolParty k)
    (hraw : ∀ F ∈ st 0, F.holes = []) (hown : ∀ F ∈ st 0, ∀ x, F.owner x = holder F)
    {kK : ℕ} {C_N C_K C_E : ℝ}
    (hc : ∀ t (ht : t < (protocolSchedule k large).length),
      HasSourceBoundedChange Ω (st t) (st (t + 1))
        (EuclideanSpace.single (fun _ : ProtocolParty k ↦ ()) 1)
        {p | EventUses ((protocolSchedule k large)[t]).1 p} r K r ε)
    (M : Frame (cellCenterPos L) q (ProtocolParty k))
    (Fs : List (Frame (cellCenterPos L) q (ProtocolParty k)))
    (hfin : st (protocolSchedule k large).length = M :: Fs)
    (hMown : ∀ v, M.owner v = .inl (unitSquare hkL v)) (hM : ∀ h ∈ M.holes, h.patch.outer = ∅)
    (hε : ∀ F ∈ Fs, ∀ h ∈ F.holes, ‖toEuclideanLin h.patch.proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹)
    (hholes : (Fs.map fun F => (F.holes.length : ℝ)).sum ≤ C_E * (L : ℝ) ^ 3)
    (hC : 5042 ≤ C_N) (hK : (K : ℝ) ≤ C_K * (L : ℝ) ^ kK) (hεC : ε ≤ C_E / (L : ℝ) ^ 20) :
    ∃ D : DyadicProtocol L q (ProtocolParty k),
      D.IsDistributionProtocol Ω C_N C_K C_E (64 * 189) kK r := by
  classical
  have hCE : 0 ≤ C_E := nonneg_of_sum_map_natCast_le_mul hholes (by positivity)
  set n := (protocolSchedule k large).length with hn
  set st' : ℕ → List (Frame (cellCenterPos L) q (ProtocolParty k)) := fun t => st (min t n)
  have hst' : ∀ t ≤ n, st' t = st t := fun t ht => by simp only [st', min_eq_left ht]
  have hall : ∀ t, HasSourceBoundedChange Ω (st' t) (st' (t + 1))
      (EuclideanSpace.single (fun _ : ProtocolParty k ↦ ()) 1)
      (if h : t < n then {p | EventUses ((protocolSchedule k large)[t]).1 p} else ∅) r K r
      (max ε 0) := fun t => by
    by_cases h : t < n
    · rw [hst' t h.le, hst' (t + 1) h]
      simp only [h, dite_true]
      exact (hc t h).mono le_rfl le_rfl le_rfl le_rfl (le_max_left _ _)
    · have h1 : st' t = st n := by simp only [st', min_eq_right (not_lt.1 h)]
      have h2 : st' (t + 1) = st n := by simp only [st', min_eq_right (by omega : n ≤ t + 1)]
      rw [h1, h2]
      exact QuantumCircuit.Party.hasSourceBoundedChange_refl _ _ _ _ _ _ _ (le_max_right _ _)
  refine exists_isDistributionProtocol_of_frames hL hkL hk2 large hΩ st'
    (fun t ht => by rw [hst' t ht]; exact hne t ht)
    holder
    (by simpa [st'] using hraw) (by simpa [st'] using hown) (fun t => (hall t).choose)
    (fun t ht => ?_) (fun t ht => ?_) M Fs (by rw [hst' n le_rfl]; exact hfin) hMown hM hε
    hholes hC hK (max_le hεC (div_nonneg hCE (by positivity)))
  · have ht' : t < n := ht
    exact (hall t).choose_spec.1.mono (fun p hp => by simpa [ht'] using hp) le_rfl le_rfl le_rfl
  · exact (hall t).choose_spec.2

end TNLean.PEPS.Approximation
end

end
