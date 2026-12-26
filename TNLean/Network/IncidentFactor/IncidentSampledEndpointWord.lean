/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Party.Compression.SourceSampling.EndpointWord
public import QICLean.Circuit.Party.Compression.SourceSampling.Samples
public import TNLean.Network.DistributedContraction.IncidentGateLabels

/-!
# Sampled endpoint operations determined by incident labels

Two independent assignments of the labels at the gates incident to one original party, and one
sample index at each source slot with an endpoint at that party, determine the sampled endpoint
operation at the party. At both endpoints of such a slot the same sample index and the same
Gaussian array, indexed by the ordered pair of incident labels, are used; at a slot with no
endpoint at the party the endpoint matrices are identities. The operation is the one at the
party of the endpoint word of the slots of the expansion along all parties.

The sample indices are indexed by the slots of the expansion along the one party, in their
order; no label or sample index at another gate or slot is chosen.

Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 253–267, 279–355, 409–434
and 565–588.

It also contains the following results.

* `QuantumCircuit.Party.SourceCircuit.partyOp_sampledEndpointWord_eq_incidentSampledEndpointOp`:
  comparing the sampled endpoint operation with its incident construction.
-/

@[expose] public section

section IncidentSampledEndpointWord

noncomputable section

open Matrix ManyBody

namespace QuantumCircuit.Party.SourceCircuit

variable {P : Type} [DecidableEq P] [Fintype P] {X Y : P → Type}

omit [Fintype P] in
/-- A party of the original circuit is affected in the expansion along it alone exactly when it
is that party. -/
theorem partySelector_affectedOwner_all_eq_true_iff (p t : P) :
    partySelector (some (⟨p, rfl⟩ : {_p : P // true = true}))
        (affectedOwner (fun _ ↦ true) t) = true ↔ t = p := by
  rw [partySelector_affectedOwner_all_apply, partySelector_eq_true_iff]

/-- A slot of the expansion along all parties is incident to the original party `p` when `p` is
one of the two endpoints of its source position. -/
abbrev IsIncidentSlot (w : SourceCircuit X Y) (p : P)
    (i : Fin (partialSlots (fun _ ↦ true) w).length) : Prop :=
  (w.endpoints (partialSlotEquiv (fun _ ↦ true) w i).val).1 = p ∨
    (w.endpoints (partialSlotEquiv (fun _ ↦ true) w i).val).2 = p

/-- The slot of the expansion along the party `p` alone that carries a slot of the expansion
along all parties with an endpoint at `p`: both enumerate the same source position. Source:
polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 253–267 and 383–417. -/
def incidentSlot (w : SourceCircuit X Y) (p : P) (i : Fin (partialSlots (fun _ ↦ true) w).length)
    (h : IsIncidentSlot w p i) :
    Fin (partialSlots (fun t ↦ partySelector (some ⟨p, rfl⟩)
      (affectedOwner (fun _ ↦ true) t)) w).length :=
  (partialSlotEquiv _ w).symm ⟨(partialSlotEquiv (fun _ ↦ true) w i).val,
    h.imp (fun h ↦ (partySelector_affectedOwner_all_eq_true_iff p _).mpr h)
      (fun h ↦ (partySelector_affectedOwner_all_eq_true_iff p _).mpr h)⟩

/-- The gate of a slot with an endpoint at `p`, as a gate incident to `p`. -/
def incidentSlotGate (w : SourceCircuit X Y) (p : P)
    (i : Fin (partialSlots (fun _ ↦ true) w).length)
    (h : IsIncidentSlot w p i) :
    TNLean.Network.DistributedOperatorContraction.GateAt
      (Finset.univ : Finset w.nonemptyGateLocations) (fun g ↦ w.participants g.val) p :=
  have hp : p ∈ w.participants (partialSlotEquiv (fun _ ↦ true) w i).val.1 := h.elim
    (fun h ↦ h ▸ (w.endpoints_mem_participants _).1)
    (fun h ↦ h ▸ (w.endpoints_mem_participants _).2)
  ⟨⟨⟨(partialSlotEquiv (fun _ ↦ true) w i).val.1, ⟨p, hp⟩⟩, Finset.mem_univ _⟩, hp⟩

variable (w : SourceCircuit X Y) (k : ℕ)
  (lam : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Fin (min (w.sourceDims e).1 (w.sourceDims e).2) → ℝ)
  (E : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Matrix (w.leftBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)
  (F : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Matrix (w.rightBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)

/-- The sampled endpoint operation at the original party `p`, determined by two independent
assignments `η`, `θ` of the labels at the gates incident to `p` and a sample index `j` at each
slot with an endpoint at `p`: the operation at `p` of the endpoint word of the slots of the
expansion along all parties whose endpoint matrices are, at a slot with an endpoint at `p`, the
sampled endpoint matrices of its source position at the labels of `η`, `θ` and the sample index
of `j`, and identities at the other slots. It acts on the bases of `p` in the system of the
source slots. No label, sample index, positivity or normalization outside `p` is used. Source:
polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 253–267, 279–355, 409–434 and
565–588. -/
def incidentSampledEndpointOp (p : P) (η θ : OriginalGateLabelsAt w p)
    (j : Fin (partialSlots (fun t ↦ partySelector (some ⟨p, rfl⟩)
      (affectedOwner (fun _ ↦ true) t)) w).length → Fin k)
    (ω : SourceGaussianSamples w k) :
    Matrix (allSourceSystem w (some ⟨p, rfl⟩)) (allSourceSystem w (some ⟨p, rfl⟩)) ℂ :=
  PartyCircuit.partyOp (SourceInventory.endpointWord
    (blockSystem (affectedOwner fun _ ↦ true) fun _ ↦ Unit) (partialSlots (fun _ ↦ true) w)
    (partialSlotBases (fun _ ↦ true) w)
    (fun i ↦ if h : IsIncidentSlot w p i then
        sampledEndpointLeft w k lam E (partialSlotEquiv (fun _ ↦ true) w i).val
          (η (incidentSlotGate w p i h), θ (incidentSlotGate w p i h))
          (j (incidentSlot w p i h)) ω
      else 1)
    (fun i ↦ if h : IsIncidentSlot w p i then
        sampledEndpointRight w k lam F (partialSlotEquiv (fun _ ↦ true) w i).val
          (η (incidentSlotGate w p i h), θ (incidentSlotGate w p i h))
          (j (incidentSlot w p i h)) ω
      else 1)) (some ⟨p, rfl⟩)

end QuantumCircuit.Party.SourceCircuit

end

end IncidentSampledEndpointWord

section IncidentSampledEndpointComparison

/-!
## Comparing the sampled endpoint operation with its incident construction

At one original party, the sampled endpoint word of the expansion along all parties acts as the
operation constructed from the labels at the incident gates and the sample indices at the
incident slots. The operation of an endpoint word at a party reads only the endpoint matrices of
the slots with an endpoint at that party, and there both constructions use the same source
position, the same ket and bra labels, the same sample index and the same Gaussian array.

Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 253–267, 279–355, 409–434
and 565–588.
-/

noncomputable section

open Matrix ManyBody

namespace QuantumCircuit.Party.SourceCircuit

variable {P : Type} [DecidableEq P] {X Y : P → Type}

/-- A slot whose left endpoint, read on the blocks of all parties, is the block of `p` is
incident to `p`. -/
private theorem isIncidentSlot_of_left (w : SourceCircuit X Y) (p : P)
    (i : Fin (partialSlots (fun _ ↦ true) w).length)
    (h : ((partialSlots (fun _ ↦ true) w).get i).left = some ⟨p, rfl⟩) :
    IsIncidentSlot w p i := by
  rw [(partialSlot_spec _ w i).1, affectedOwner, dite_eq_left rfl] at h
  exact Or.inl (congrArg Subtype.val (Option.some.inj h))

/-- A slot whose right endpoint, read on the blocks of all parties, is the block of `p` is
incident to `p`. -/
private theorem isIncidentSlot_of_right (w : SourceCircuit X Y) (p : P)
    (i : Fin (partialSlots (fun _ ↦ true) w).length)
    (h : ((partialSlots (fun _ ↦ true) w).get i).right = some ⟨p, rfl⟩) :
    IsIncidentSlot w p i := by
  rw [(partialSlot_spec _ w i).2, affectedOwner, dite_eq_left rfl] at h
  exact Or.inr (congrArg Subtype.val (Option.some.inj h))

/-- The slot of the expansion along `p` alone carrying an incident slot enumerates its source
position, so the restricted sample assignment reads the sample index of the slot. -/
private theorem allSourceSlotEquiv_symm_incidentSlot (w : SourceCircuit X Y) (p : P)
    (i : Fin (partialSlots (fun _ ↦ true) w).length) (h : IsIncidentSlot w p i) :
    (allSourceSlotEquiv w).symm (partialSlotEquiv _ w (incidentSlot w p i h)).val = i := by
  rw [incidentSlot, Equiv.apply_symm_apply, Equiv.symm_apply_eq, allSourceSlotEquiv_apply]

variable [Fintype P] (w : SourceCircuit X Y) (k : ℕ)
  (lam : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Fin (min (w.sourceDims e).1 (w.sourceDims e).2) → ℝ)
  (E : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Matrix (w.leftBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)
  (F : ∀ e : w.sourceLocations, w.branchLabels e.1 →
    Matrix (w.rightBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)

/-- **The sampled endpoint operation at an original party is the operation constructed from its
incident labels and samples.** For two branches `ξ`, `ζ` of the expansion along all parties and
a sample index `a i` at every slot, the endpoint word with the sampled endpoint matrices acts at
`p` as `incidentSampledEndpointOp` at the labels of `ξ`, `ζ` at the gates incident to `p` and
the sample indices at the slots incident to `p`. Empty inventories, sample sets and bases are
included; no positivity, normalization, extension of labels or samples, or factorization is
assumed. Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 253–267, 279–355,
409–434 and 565–588. -/
theorem partyOp_sampledEndpointWord_eq_incidentSampledEndpointOp (p : P)
    (ξ ζ : Choices (fun _ ↦ true) w) (a : Fin (partialSlots (fun _ ↦ true) w).length → Fin k)
    (ω : SourceGaussianSamples w k) :
    let s := fun i ↦ (partialSlotEquiv (fun _ ↦ true) w i).val
    let label := fun i ↦
      (partialSlotChoice (fun _ ↦ true) w ξ i, partialSlotChoice (fun _ ↦ true) w ζ i)
    PartyCircuit.partyOp (SourceInventory.endpointWord
        (blockSystem (affectedOwner fun _ ↦ true) fun _ ↦ Unit) (partialSlots (fun _ ↦ true) w)
        (partialSlotBases (fun _ ↦ true) w)
        (fun i ↦ sampledEndpointLeft w k lam E (s i) (label i) (a i) ω)
        (fun i ↦ sampledEndpointRight w k lam F (s i) (label i) (a i) ω)) (some ⟨p, rfl⟩) =
      incidentSampledEndpointOp w k lam E F p (originalGateLabelsAtOfAllChoices w p ξ)
        (originalGateLabelsAtOfAllChoices w p ζ)
        (fun i ↦ a ((allSourceSlotEquiv w).symm (partialSlotEquiv
          (fun t ↦ partySelector (some ⟨p, rfl⟩) (affectedOwner (fun _ ↦ true) t)) w i).val))
        ω := by
  intro s label
  refine SourceInventory.partyOp_endpointWord_congr _ _ _ _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have h := isIncidentSlot_of_left w p i hi
    refine Eq.trans ?_ (dite_eq_left h).symm
    dsimp only
    rw [allSourceSlotEquiv_symm_incidentSlot w p i h]
    rfl
  · have h := isIncidentSlot_of_right w p i hi
    refine Eq.trans ?_ (dite_eq_left h).symm
    dsimp only
    rw [allSourceSlotEquiv_symm_incidentSlot w p i h]
    rfl

end QuantumCircuit.Party.SourceCircuit

end

end IncidentSampledEndpointComparison
