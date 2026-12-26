/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.FrameChanges.DyadicDirectRepaintingStep
public import TNLean.PEPS.Approximation.FrameChanges.DyadicPointTreatmentStep
public import TNLean.PEPS.Approximation.FrameChanges.DyadicProtocolOwners
public import QICLean.Circuit.Party.Sheet.StackChange
public import TNLean.PEPS.Approximation.Frames.SheetStack

/-!
# The changes of the dyadic protocol as bounded changes

Each change of the schedule of Proposition 7.1 of the polynomial-PEPS manuscript is one of the
following operations on the sheets (`06-geometry.tex`, lines 135–241, 328–339 and 507–541):
a direct repainting, the resize of one hole, the point treatment of one mark of a bulk
operation or its removal, a birth or death on one sheet, and the lens exchange of two sheets.
The step theorems of these operations each produce a circuit of a few parties on the registers of
the encoded frames. This file shows that these parties are used by the event of the change
(`Approximation.EventUses`), with the raw owners of the frames read through the party map of the
repainting (`Approximation.labelParty`), and turns the lens exchange into a bounded change
(`QuantumCircuit.Party.OriginalCircuit.IsBoundedChange`). The placeholder
label of a repainting is read as the fresh placeholder party of that repainting
(`06-geometry.tex`, lines 91–100).

* `Approximation.eventUses_labelParty_protocolLevelLabels`,
  `Approximation.eventUses_labelParty_newParty` : the labels that a repainting reads,
  those of the nine blocks around the repainted block and its new label, are held
  by parties the repainting uses.
* `Approximation.eventUses_labelParty_protocolLevelLabels_junction` : the labels of the blocks
  of the root square among the nine blocks that a resize reads are held by parties the resize
  uses; a block outside the root square carries the placeholder label.
* `Approximation.isBoundedChange_of_exchange` : the lens exchanges as bounded changes.

The frames of the sheets and the premises of the step theorems are those of the step theorems;
this file does not construct them.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`,
  `06-geometry.tex`, lines 25–41 (statement), 91–100 (the fresh placeholder party), 328–541 (the
  operations), 572–596 (bounded gates and the parties of each change); Lemmas 6.3, 6.5 and 6.6,
  `05-frames.tex`.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.Approximation

open EncodedFrame Matrix QuantumCircuit.Party Metric

/-! ### The parties used by a repainting -/

/-- The block indices of a square of the hierarchy, as a block of its level. -/
def DyadicSquare.index {k : ℕ} (S : DyadicSquare k) : ℤ × ℤ :=
  (((S.2.1 : ℕ) : ℤ), ((S.2.2 : ℕ) : ℤ))

variable {k : ℕ}

/-- **Block labels of a repainting.** In the repainting of a square `R` of level `2 ^ j'`, the
label of a block that differs from `R` by at most one in each index, at any stage of the pass to
the level, is held by a party that the repainting uses: the block party of a square of the
hierarchy next to `R`, or the fresh placeholder party of `R`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 82–100 and 585–609
(`eq:geometry-active-labels`). -/
theorem eventUses_labelParty_protocolLevelLabels (R : RepaintedSquare k) (done : Set (ℤ × ℤ))
    {Q : ℤ × ℤ} (hQ : |Q.1 - R.val.index.1| ≤ 1 ∧ |Q.2 - R.val.index.2| ≤ 1) :
    EventUses (.inl R.val) (labelParty R (protocolLevelLabels k R.val.1 done Q)) := by
  rcases levelLabels_mem_validLabels R.property done Q with h | ⟨Q', h⟩
  · unfold protocolLevelLabels
    rw [h, labelParty_guidePlaceholder]
    rfl
  · unfold protocolLevelLabels
    rw [← h]
    dsimp only
    rw [labelParty_toTriple]
    have hu := repaintingUses_of_levelLabels Sum.inl_injective inl_ne_guidePlaceholder _ R.val.1
      done hQ h.symm
    simp only [DyadicSquare.index, Int.toNat_natCast] at hu
    exact hu

/-- **The new label of a repainting.** The new label of the repainted square is held by its own
block party, which the repainting uses.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 82–100. -/
theorem eventUses_labelParty_newParty (R : RepaintedSquare k) :
    EventUses (.inl R.val) (labelParty R (newParty Sum.inl R.val.1 R.val.index)) := by
  have h : (newParty Sum.inl R.val.1 R.val.index : GuideLabel) = .inl R.val.toTriple := by
    simp [newParty, DyadicSquare.index, DyadicSquare.toTriple]
  rw [h, labelParty_toTriple]
  exact ⟨R.val.2.1, R.val.2.2, by omega, by omega, by omega, by omega, Or.inl rfl⟩

/-- **The placeholder of a repainting.** The placeholder label is held by the fresh placeholder
party of the repainting, which only that repainting uses.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 91–100 and 627–630. -/
theorem eventUses_labelParty_guidePlaceholder (R : RepaintedSquare k) :
    EventUses (.inl R.val) (labelParty R guidePlaceholder) := by
  rw [labelParty_guidePlaceholder]
  rfl

/-- A block of the window of radius one about a block differs from it by at most one in each
index. -/
theorem abs_sub_le_one_of_mem_blockWindow {R' S : ℤ × ℤ} (h : R' ∈ blockWindow 1) :
    |(R' + S).1 - S.1| ≤ 1 ∧ |(R' + S).2 - S.2| ≤ 1 := by
  simp only [blockWindow, Finset.mem_product, Finset.mem_Icc, Nat.cast_one] at h
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, abs_le]
  omega

/-- **Parties of a direct repainting.** The parties of the step theorem of a direct repainting,
the owners of the labels of the nine blocks around the repainted square before or after it, are
used by the repainting.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 507–527 and 585–596. -/
theorem coe_subset_eventUses_of_window (R : RepaintedSquare k) (done done' : Set (ℤ × ℤ))
    {P : Finset (ProtocolParty k)}
    (hP : ∀ x ∈ P, ∃ R' ∈ blockWindow 1,
      x = labelParty R (protocolLevelLabels k R.val.1 done (R' + R.val.index)) ∨
        x = labelParty R (protocolLevelLabels k R.val.1 done' (R' + R.val.index))) :
    (↑P : Set (ProtocolParty k)) ⊆ {p | EventUses (.inl R.val) p} := by
  intro x hx
  obtain ⟨R', hR', rfl | rfl⟩ := hP x hx
  · exact eventUses_labelParty_protocolLevelLabels R done (abs_sub_le_one_of_mem_blockWindow hR')
  · exact eventUses_labelParty_protocolLevelLabels R done' (abs_sub_le_one_of_mem_blockWindow hR')

/-- **Parties of a point treatment.** The parties of the step theorem of a point treatment, the
owners of the new label and of the labels of the nine blocks around the repainted square, are
used by the repainting.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 328–339, 481–505 and 585–596. -/
theorem coe_blockParties_subset_eventUses (R : RepaintedSquare k) (done : Set (ℤ × ℤ)) :
    (↑(blockParties (labelParty R) (protocolLevelLabels k R.val.1 done) R.val.index
        (newParty Sum.inl R.val.1 R.val.index)) : Set (ProtocolParty k)) ⊆
      {p | EventUses (.inl R.val) p} := by
  intro x hx
  rcases mem_blockParties.1 hx with rfl | ⟨R', hR', rfl⟩
  · exact eventUses_labelParty_newParty R
  · exact eventUses_labelParty_protocolLevelLabels R done (abs_sub_le_one_of_mem_blockWindow hR')

/-! ### The parties used by a junction resize -/

/-- The indices of a grid corner of the hierarchy, as a corner of its level. -/
def DyadicJunction.index {k : ℕ} (J : DyadicJunction k) : ℤ × ℤ :=
  (((J.2.1 : ℕ) : ℤ), ((J.2.2 : ℕ) : ℤ))

/-- **Block labels of a junction resize.** At the end of the pass to level `2 ^ j`, when every
block of the root square carries its new label, the label of a block of the root square among
the nine blocks around the block below and to the left of the junction `J` of scale `j` is held
by a block party that the resize at `J` uses, whatever the repainting `R` whose party map reads
the labels.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 127–131 and 594: “Resizing uses the
current block labels near its junction”. -/
theorem eventUses_labelParty_protocolLevelLabels_junction (R : RepaintedSquare k)
    (J : DyadicJunction k) {done : Set (ℤ × ℤ)}
    (hd : {Q | InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) Q} ⊆ done) {R' : ℤ × ℤ}
    (hR' : R' ∈ blockWindow 1)
    (hin : InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) (R' + (J.index.1 - 1, J.index.2 - 1))) :
    EventUses (.inr J)
      (labelParty R (protocolLevelLabels k J.1 done (R' + (J.index.1 - 1, J.index.2 - 1)))) := by
  set Q := R' + (J.index.1 - 1, J.index.2 - 1) with hQ
  have hM : (2 : ℤ) ^ (k - (J.1 : ℕ)) = ((2 ^ (k - (J.1 : ℕ)) : ℕ) : ℤ) := by push_cast; rfl
  obtain ⟨h1, h2, h3, h4⟩ := hin
  rw [hM] at h2 h4
  let S : DyadicSquare k := ⟨J.1, ⟨Q.1.toNat, by omega⟩, ⟨Q.2.toNat, by omega⟩⟩
  have hl : protocolLevelLabels k J.1 done Q = .inl S.toTriple := by
    have hin' : InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) Q := ⟨h1, hM ▸ h2, h3, hM ▸ h4⟩
    simp only [protocolLevelLabels, levelLabels, hin', hd hin', ↓reduceIte, newParty,
      DyadicSquare.toTriple, S]
  rw [hl, labelParty_toTriple]
  simp only [blockWindow, Finset.mem_product, Finset.mem_Icc, Nat.cast_one] at hR'
  simp only [hQ, DyadicJunction.index, Prod.fst_add, Prod.snd_add] at h1 h3 ⊢
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [DyadicSquare.toTriple, S, hQ,
    DyadicJunction.index, Prod.fst_add, Prod.snd_add] <;> omega

/-- **Parties of a junction resize, in-root labels.** If every party of a set `P` is the party,
under the party map of a repainting `R`, of the label of a block of the root square among the nine
blocks around the block below and to the left of the junction `J`, at the end of the pass to the
level of `J`, then every party of `P` is used by the resize at `J`. This is the form of the
parties of `resize_step` once the blocks outside the root square are discarded.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 127–131, 529–541 and 594. -/
theorem coe_subset_eventUses_of_junctionWindow (R : RepaintedSquare k) (J : DyadicJunction k)
    {done : Set (ℤ × ℤ)} (hd : {Q | InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) Q} ⊆ done)
    {P : Finset (ProtocolParty k)}
    (hP : ∀ x ∈ P, ∃ R' ∈ blockWindow 1,
      InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) (R' + (J.index.1 - 1, J.index.2 - 1)) ∧
        x = labelParty R (protocolLevelLabels k J.1 done (R' + (J.index.1 - 1, J.index.2 - 1)))) :
    (↑P : Set (ProtocolParty k)) ⊆ {p | EventUses (.inr J) p} := by
  intro x hx
  obtain ⟨R', hR', hin, rfl⟩ := hP x hx
  exact eventUses_labelParty_protocolLevelLabels_junction R J hd hR' hin

/-- **Parties of a junction resize.** The parties of `resize_step` at the junction
`J`, read through the party map of a repainting `R` at the end of the pass to the level of `J`, are
used by the resize at `J`, except possibly the placeholder party of `R`, which holds the label of
the blocks outside the root square.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 91–100, 127–131, 529–541 and 594. -/
theorem coe_subset_eventUses_of_junctionWindow_placeholder (R : RepaintedSquare k)
    (J : DyadicJunction k) {done : Set (ℤ × ℤ)}
    (hd : {Q | InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) Q} ⊆ done) {P : Finset (ProtocolParty k)}
    (hP : ∀ x ∈ P, ∃ R' ∈ blockWindow 1,
      x = labelParty R (protocolLevelLabels k J.1 done (R' + (J.index.1 - 1, J.index.2 - 1)))) :
    (↑P : Set (ProtocolParty k)) ⊆
      {p | EventUses (.inr J) p ∨ p = labelParty R guidePlaceholder} := by
  classical
  intro x hx
  obtain ⟨R', hR', rfl⟩ := hP x hx
  by_cases hin : InRoot ((2 : ℤ) ^ (k - (J.1 : ℕ))) (R' + (J.index.1 - 1, J.index.2 - 1))
  · exact Or.inl (eventUses_labelParty_protocolLevelLabels_junction R J hd hR' hin)
  · right
    simp only [protocolLevelLabels, levelLabels, hin, ↓reduceIte]

/-! ### The operations as bounded changes -/

/-- **The hole ratio of the protocol is below `1/4000`.** The smallness of `ε₀` in the constants
of the protocol, `2 ε₀ (a₀ + 1) ≤ a₀ / 2` with `a₀ = 1/5000`, gives `ε₀ < 1/4000`, the condition
under which the outer holes of the treated guides are disjoint
(`homogenize_reading_outerHoles_disjoint`).

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 341–355 and 559–570. -/
theorem IsProtocolConstants.lt_one_div_four_thousand {K₀ ε₀ ν a D B₀ : ℝ}
    (hc : IsProtocolConstants K₀ ε₀ ν a D B₀) :
    ε₀ < 1 / 4000 := by
  have h := hc.ε₀_small
  have h0 := hc.ε₀_pos
  rw [angularConstant] at h
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] {pos : ι → ℝ × ℝ}
  {Party : Type} [Fintype Party] [DecidableEq Party] {Ω : EuclideanSpace ℂ (ι → Fin q)}
  {S : Set Party} {r K : ℕ} {ε : ℝ}

/-- **The lens exchange as a bounded change.** The conclusion of the step theorem of the lens
exchange (`edgeExchange_step_guideFrame`): an allowed relabelling `g` of the bases of the parties
without pair sources, followed by an allowed word `R` without pair sources (the renaming of the two
sheets), followed by an allowed word using only the neighbouring owner `C` without pair sources,
with error `ε` on the product of the reference vectors, is a bounded change of the two sheets
without nonprivate gate, for every set of participants and all bounds.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 183–221, 389–430 and 440–445; Lemma 6.6
`lem:exchange`, `05-frames.tex`. -/
theorem isBoundedChange_of_exchange {F₁ F₂ G₁ G₂ F₁' F₂' : Frame pos q Party} {C : Party}
    {R : Word (fun p ↦ G₁.system p × G₂.system p) (fun p ↦ F₁'.system p × F₂'.system p)}
    (hR : R.IsAllowed) (hR0 : R.sourceCount = 0)
    (h : ∃ g : Word (fun p ↦ F₁.system p × F₂.system p) (fun p ↦ G₁.system p × G₂.system p),
      g.IsAllowed ∧ g.sourceCount = 0 ∧
      ∃ w : Word (fun p ↦ F₁'.system p × F₂'.system p) (fun p ↦ F₁'.system p × F₂'.system p),
        w.IsAllowed ∧ w.UsesOnly {C} ∧ w.sourceCount = 0 ∧
        ‖toEuclideanLin (Word.op ((g.comp R).comp w)) (pairRef F₁ F₂ Ω) -
          pairRef F₁' F₂' Ω‖ ≤ ε) :
    ∃ c : OriginalCircuit (fun p ↦ F₁.system p × F₂.system p)
        (fun p ↦ F₁'.system p × F₂'.system p),
      c.nonprivateCount = 0 ∧
        c.IsBoundedChange S r K ε (pairRef F₁ F₂ Ω) (pairRef F₁' F₂' Ω) := by
  obtain ⟨g, hg, hg0, w, hw, -, hw0, herr⟩ := h
  have hA : Word.IsAllowed ((g.comp R).comp w) := (hg.comp hR).comp hw
  have h0 : Word.sourceCount ((g.comp R).comp w) = 0 := by
    simp only [Word.sourceCount, Word.sources_comp, List.length_append] at hg0 hR0 hw0 ⊢
    omega
  exact ⟨_, Word.nonprivateCount_toOriginalCircuit_of_sourceCount_eq_zero _ hA h0,
    Word.isBoundedChange_toOriginalCircuit_of_sourceCount_eq_zero hA h0 S r K herr⟩

end TNLean.PEPS.Approximation
