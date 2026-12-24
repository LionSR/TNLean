/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Party.Compression.PartialExpansion.Choices
public import QICLean.Circuit.Party.Syntax.OwnerMap
public import QICLean.Circuit.Party.Syntax.PartySelector
public import TNLean.Network.DistributedContraction.DistributedOperatorContraction

/-! # Gate labels visible at one party

For the all-party grouping, the occurrences touched by the grouped owner of an
original party are exactly the gates in which it participates. The partial
choice at that party is therefore reconstructed from the labels carried by its
incident gates, and this reconstruction agrees with projecting a global
choice.

Source: polynomial-PEPS, `04-compression.tex`, lines 351–381 and 565–579.

It also contains the following results.

* `QuantumCircuit.Party.SourceCircuit.originalGateLabelsAtOfAllChoices_eq_restrictGates`: incident
  labels after reindexing all-party choices.
-/

@[expose] public section

section IncidentGateLabels

/-!
Source: September 24, 2026, polynomial-PEPS manuscript, 04-compression.tex,
thm:compression; Theorem 5.2 and its proof.
Manuscript revision: openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Independently formalized; no upstream Lean proof text reused.
-/

noncomputable section
namespace QuantumCircuit.Party.SourceCircuit
open TNLean.Network
variable {P : Type} [DecidableEq P]

/-- The all-party grouping retains every original party with its actual label.
Source: polynomial-PEPS 04-compression.tex, lines 409–417. -/
theorem partySelector_affectedOwner_all_apply (p q : P) :
    partySelector (some (⟨p, rfl⟩ : {p : P // (fun _ : P => true) p = true}))
        (affectedOwner (fun _ => true) q) = partySelector p q := by
  apply Bool.eq_iff_iff.mpr
  simp [partySelector, affectedOwner]

/-- Selecting the grouped owner of one original party touches exactly its
original incident gates. Source: polynomial-PEPS 04-compression.tex, lines 351–381. -/
theorem isTouched_groupedParty_iff {X Y : P → Type} (w : SourceCircuit X Y)
    (p : P) (g : w.gateLocations) :
    w.IsTouched (fun q => partySelector (some ⟨p, rfl⟩)
      (affectedOwner (fun _ : P => true) q)) g ↔ p ∈ w.participants g := by
  constructor
  · rintro ⟨q, hq, hsel⟩
    have hs : partySelector p q = true :=
      (partySelector_affectedOwner_all_apply p q).symm.trans hsel
    rw [partySelector_eq_true_iff] at hs
    subst q
    exact hq
  · intro hp
    refine ⟨p, hp, ?_⟩
    exact (partySelector_affectedOwner_all_apply p p).trans (partySelector_eq_true_iff.mpr rfl)

open Classical in
/-- The actual shared original-gate labels visible at one party.
Source: polynomial-PEPS 04-compression.tex, lines 565–579. -/
abbrev OriginalGateLabelsAt {X Y : P → Type} (w : SourceCircuit X Y) (p : P) :=
  DistributedOperatorContraction.GateLabelsAt
    (Finset.univ : Finset w.nonemptyGateLocations)
    (fun g => w.participants g.val) (fun g => w.branchLabels g.val) p

open Classical in
/-- Construct the actual incident partial choices from the gate labels carried
by the party's incident gates. Source: polynomial-PEPS 04-compression.tex,
lines 351–381 and 565–579. -/
def choicesOfOriginalGateLabelsAt {X Y : P → Type} (w : SourceCircuit X Y) (p : P)
    (ξ : OriginalGateLabelsAt w p) :
    Choices (fun q => partySelector (some ⟨p, rfl⟩)
      (affectedOwner (fun _ : P => true) q)) w :=
  choicesOfTouchedLabels _ w (fun g hg =>
    let hp := (isTouched_groupedParty_iff w p g).mp hg
    ξ ⟨⟨⟨g, ⟨p, hp⟩⟩, Finset.mem_univ _⟩, hp⟩)

open Classical in
/-- Restrict the labels of a genuine all-party choice to the gates visible at
an original party. Source: polynomial-PEPS 04-compression.tex, lines 565–579. -/
def originalGateLabelsAtOfAllChoices {X Y : P → Type} (w : SourceCircuit X Y) (p : P)
    (ξ : Choices (fun _ => true) w) : OriginalGateLabelsAt w p :=
  fun g => allChoicesNonemptyLabelsEquiv w ξ g.val.val

open Classical in
/-- The incident choices reconstructed from incident gate labels are precisely the
restriction of the actual all-party choices. No unused gate label is chosen.
Source: polynomial-PEPS 04-compression.tex, lines 351–381 and 565–579. -/
theorem choicesOfOriginalGateLabelsAt_eq_projectAllChoices {X Y : P → Type}
    (w : SourceCircuit X Y) (p : P) (ξ : Choices (fun _ => true) w) :
    choicesOfOriginalGateLabelsAt w p (originalGateLabelsAtOfAllChoices w p ξ) =
      projectAllChoices (fun q => partySelector (some ⟨p, rfl⟩)
        (affectedOwner (fun _ : P => true) q)) w ξ := by
  apply (choicesTouchedLabelsEquiv _ w).injective
  funext g hg
  exact (choiceAt_choicesOfTouchedLabels _ w _ g hg).trans
    (choiceAt_projectAllChoices _ w ξ g hg).symm

end QuantumCircuit.Party.SourceCircuit

end

end IncidentGateLabels

section LocalGateLabelCompatibility

/-! # Incident labels after reindexing all-party choices

The original labels visible at a party agree with restriction of the supplied
label function on nonempty gate occurrences. This identity applies separately
to the ket and bra label functions and retains the original occurrence tags.

Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 351–381
and 565–579.
-/

noncomputable section

namespace QuantumCircuit.Party.SourceCircuit

open TNLean.Network

variable {P : Type} [DecidableEq P]

open Classical in
/-- Recovering an all-party choice from its original gate-label function and
then taking its incident labels gives the restriction of that same function.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 351–381
and 565–579. -/
theorem originalGateLabelsAtOfAllChoices_eq_restrictGates
    {X Y : P → Type} (w : SourceCircuit X Y) (p : P)
    (η : (g : w.nonemptyGateLocations) → w.branchLabels g.val) :
    originalGateLabelsAtOfAllChoices w p ((allChoicesNonemptyLabelsEquiv w).symm η) =
      DistributedOperatorContraction.restrictGates
        (Finset.univ : Finset w.nonemptyGateLocations)
        (fun g ↦ w.participants g.val) (fun g ↦ w.branchLabels g.val)
        (fun g : DistributedOperatorContraction.ActiveGate
          (Finset.univ : Finset w.nonemptyGateLocations) ↦ η g.val) p := by
  funext g
  change allChoicesNonemptyLabelsEquiv w
      ((allChoicesNonemptyLabelsEquiv w).symm η) g.val.val = η g.val.val
  exact congrFun ((allChoicesNonemptyLabelsEquiv w).apply_symm_apply η) g.val.val

end QuantumCircuit.Party.SourceCircuit

end

end LocalGateLabelCompatibility
