/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Circuit.Party.Compression.Construction
import TNLean.Network.SampledApproximation.UniformApproximateSampledNetwork
import QICLean.Analysis.Real.ExplicitThresholds

/-!
# Compression of the actual density of a distributed construction

A distributed construction carries its gates together with their actual monomial expansions.
Its gate operators are the sums of those expansions. Reading each gate as that operator gives
a construction with prescribed gate operators, with the same input, local operations,
participating sets, physical outputs and physical density. Each expansion is exact, so it
serves at every inverse-power accuracy, and the compression theorem (Theorem 5.2) applies to
a family of distributed constructions with the uniform bounds of its statement. The expansions
of a distributed construction consist of allowed monomials and carry no messages, so this is
the case of Theorem 5.2 without messages; the case with messages is
`GateMapConstruction.exists_uniform_message_sampled_network`.

The output is a literal operator tensor network `σ`: one node per party, finite virtual
links with uniformly polynomial alphabets, a constant bound on the number of links at a party,
and every link joining two parties of a common original nonprivate gate. Keeping the gate
arity bound `a` separate from the party lifetime bound `b` (`a ≤ b`) gives degree at most
`2 b (a - 1)` on the same sampled network, specializing to `2 b (b - 1)` when `a = b`. It
satisfies `‖σ - ρ‖₁ ≤ L⁻ᵖ` for the actual, possibly subnormalized, physical density `ρ`.
Remark 5.3 then combines this absolute error with a separately proved bound
`‖ρ - |Ω⟩⟨Ω|‖₁ ≤ η`: `‖σ - |Ω⟩⟨Ω|‖₁ ≤ L⁻ᵖ + η` and `1 - η ≤ Re Tr ρ ≤ 1`. Nothing is
renormalized, `σ` need be neither positive nor Hermitian, and no bound on discarded
dimensions or Schmidt ranks enters.

The exterior scalar is absorbed at an existing party: the construction data carry the
nonempty-party convention, a degenerate-case reading of the source recorded in
`docs/paper-gaps/polypeps_nonempty_parties.tex` and marked on the QICLean structure
`DistributedConstructionData`.

## Main results

In `QuantumCircuit.Party.DistributedConstruction`:
* `toGateMapConstruction`: a distributed construction read with the operators of its own gate
  expansions.
* `physicalDensity_toGateMapConstruction`: this reading keeps the physical density.
* `uniform_sampled_network_of_sum_le_of_arity_lifetime`: Theorem 5.2 without messages for
  separate arity `a` and lifetime `b` (`a ≤ b`), with explicit polynomial constants and
  degree at most `2 b (a - 1)`.
* `uniform_sampled_network_of_sum_le`, `exists_uniform_sampled_network`, and
  `exists_uniform_sampled_network_sub_pure_le`: the equal-bound (`a = b`) specializations and
  Remark 5.3 for a family of distributed constructions.
* `exists_uniform_sampled_network_of_arity_lifetime` and
  `exists_uniform_sampled_network_sub_pure_le_of_arity_lifetime`: the separate-arity
  existential and Remark 5.3 forms.

## References

* Polynomial-PEPS manuscript (Sept 24 2026), Theorem 5.2 (`thm:compression`),
  `04-compression.tex:137–175`, and Remark 5.3 (`rem:compression-retained-norm`),
  `04-compression.tex:602–611`; one-dimensional note, Part II, proof of Theorem B,
  `part2b_mps_protocol.tex:587–614`.
-/

/-!
Source: September 24, 2026, polynomial-PEPS manuscript, 04-compression.tex,
thm:compression and rem:compression-retained-norm; Theorem 5.2 and Remark 5.3.
Manuscript revision: openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Independently formalized; no upstream Lean proof text reused.
-/

noncomputable section
open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace QuantumCircuit.Party
open TNLean.Network ManyBody

section FixedParty

variable {P : Type} [DecidableEq P]

namespace SourceCircuit

open GateIncidence

variable {X Y : P → Type}

open Classical in
/-- The actual source-density network inherits separate participant and
participation bounds from its nonempty gate occurrences.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex:140–142,581–588`. -/
theorem card_incidentSourceDensityLinks_le_of_arity_lifetime
    (w : SourceCircuit X Y) (arity lifetime : ℕ)
    (harity : ∀ g : w.nonemptyGateLocations, (w.participants g.val).card ≤ arity)
    (hlifetime : ∀ p, w.participationCount p ≤ lifetime) (p : P) :
    (incidentDistributedLinks (Finset.univ : Finset w.nonemptyGateLocations)
      (fun g ↦ w.participants g.val) (sourceGateRoot w) p).card ≤
        2 * lifetime * (arity - 1) := by
  apply card_incidentDistributedLinks_le_of_arity_lifetime
    (Finset.univ : Finset w.nonemptyGateLocations)
    (fun g ↦ w.participants g.val) (sourceGateRoot w) arity lifetime
    (fun g _ ↦ sourceGateRoot_mem w g) (fun g _ ↦ harity g) p
  rw [card_incidentNonemptyGates_eq_participationCount]
  exact hlifetime p

end SourceCircuit

namespace OriginalCircuit

variable {X Y : P → Type} [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)] [∀ p, Fintype (Y p)]
  [∀ p, DecidableEq (Y p)]

open Classical in
/-- The actual replacement used for the physical density has the original
participant bound and lifetime bound, independently of its precision.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex:199–229,581–588`. -/
theorem card_incidentPhysicalFirstDensityLinks_le_of_arity_lifetime (w : OriginalCircuit X Y)
    {r arity lifetime : ℕ} {S δ : ℝ} (hδ : 0 < δ)
    (hb : w.IsExpansionBounded r S)
    (harity : ∀ g : w.nonprivateLocations, (w.participants g).card ≤ arity)
    (hlifetime : ∀ p, w.participation p ≤ lifetime) :
    let R := w.replacement hδ hb
    ∀ p, (incidentDistributedLinks (Finset.univ : Finset R.nonemptyGateLocations)
      (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R) p).card ≤
        2 * lifetime * (arity - 1) := by
  intro R p
  apply R.card_incidentSourceDensityLinks_le_of_arity_lifetime arity lifetime
  · intro g
    have hpart := w.participants_replacementLocationsEquiv hδ hb
      ((w.replacementLocationsEquiv hδ hb).symm g.val)
    rw [Equiv.apply_symm_apply] at hpart
    exact (congrArg Finset.card hpart).trans_le (harity _)
  · exact w.participationCount_replacement_le hδ hb hlifetime

omit [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] in
/-- Reading an original circuit as its effect circuit keeps the bound
on the number of participants at each gate.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex:21–43,590–600`. -/
theorem card_participants_toEffectCircuit_le_of_arity
    (w : OriginalCircuit X Y) {arity : ℕ}
    (harity : ∀ g : w.nonprivateLocations, (w.participants g).card ≤ arity)
    (g : w.toEffectCircuit.gateLocations) : (w.toEffectCircuit.participants g).card ≤ arity := by
  rw [← w.toEffectCircuitLocationsEquiv.apply_symm_apply g,
    participants_toEffectCircuitLocationsEquiv]
  exact harity _

end OriginalCircuit

namespace EffectCircuit

/-- The operator of every recorded gate occurrence: the sum of its own monomial list.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 21–43. -/
def expansionGateMaps : {X Y : P → Type} → [∀ p, Fintype (X p)] → [∀ p, DecidableEq (X p)] →
    (c : EffectCircuit X Y) → c.GateMaps
  | _, _, _, _, PartyCircuit.done _ => PUnit.unit
  | _, _, _, _, @PartyCircuit.gate _ _ _ _ _ _ _ _ g => WeightedGate.ev g ()
  | _, _, _, _, PartyCircuit.localOp _ _ _ => PUnit.unit
  | _, _, _, _, PartyCircuit.localOps _ => PUnit.unit
  | _, _, _, _, @PartyCircuit.comp _ _ _ _ _ _ _ c c' => (expansionGateMaps c, expansionGateMaps c')

/-- The monomial list already recorded at every gate occurrence.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 21–43 and 590–600. -/
def expansionGateLists : {X Y : P → Type} → (c : EffectCircuit X Y) → c.GateLists
  | _, _, PartyCircuit.done _ => PUnit.unit
  | _, _, PartyCircuit.gate _ _ g => g
  | _, _, PartyCircuit.localOp _ _ _ => PUnit.unit
  | _, _, PartyCircuit.localOps _ => PUnit.unit
  | _, _, PartyCircuit.comp c c' => (expansionGateLists c, expansionGateLists c')

/-- Reexpanding every gate by its own recorded list gives back the circuit.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 590–600. -/
theorem reexpand_expansionGateLists : {X Y : P → Type} → (c : EffectCircuit X Y) →
    reexpand c (expansionGateLists c) = c
  | _, _, PartyCircuit.done _ => rfl
  | _, _, PartyCircuit.gate _ _ _ => rfl
  | _, _, PartyCircuit.localOp _ _ _ => rfl
  | _, _, PartyCircuit.localOps _ => rfl
  | _, _, PartyCircuit.comp c c' => by
    change PartyCircuit.comp (reexpand c (expansionGateLists c))
      (reexpand c' (expansionGateLists c')) = _
    rw [reexpand_expansionGateLists c, reexpand_expansionGateLists c']

/-- Reexpanding every gate by its own recorded list keeps the effect-count and coefficient-sum
bounds. Source: polynomial-PEPS Theorem 5.2, item 3, `04-compression.tex`, lines 143–149 and
199–208. -/
theorem isExpansionBounded_reexpand_expansionGateLists {X Y : P → Type} {r : ℕ} {S : ℝ}
    (c : EffectCircuit X Y) (h : IsExpansionBounded r S c) :
    IsExpansionBounded r S (reexpand c (expansionGateLists c)) := by
  rw [reexpand_expansionGateLists]
  exact h

/-- Reexpanding every gate by its own recorded list keeps the monomial counts.
Source: polynomial-PEPS Theorem 5.2, item 3, `04-compression.tex`, lines 143–149. -/
theorem monomialCount_reexpand_expansionGateLists_le {X Y : P → Type} {K : ℕ}
    (c : EffectCircuit X Y) (h : ∀ g, c.monomialCount g ≤ K) :
    ∀ g, (reexpand c (expansionGateLists c)).monomialCount g ≤ K := by
  rw [reexpand_expansionGateLists]
  exact h

/-- Evaluation with the sums of the recorded expansions is the operator of the circuit.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 21–36. -/
theorem evalWithGateMaps_expansionGateMaps [Fintype P] : {X Y : P → Type} →
    [∀ p, Fintype (X p)] → [∀ p, DecidableEq (X p)] → (c : EffectCircuit X Y) →
      c.evalWithGateMaps c.expansionGateMaps = c.op WeightedGate.ev
  | _, _, _, _, PartyCircuit.done _ => by
    simp [evalWithGateMaps]
  | _, _, _, _, PartyCircuit.gate _ _ _ => by
    simp [evalWithGateMaps, expansionGateMaps]
    rfl
  | _, _, _, _, PartyCircuit.localOp _ _ _ => rfl
  | _, _, _, _, PartyCircuit.localOps _ => by
    simp [evalWithGateMaps]
  | _, _, _, _, PartyCircuit.comp c c' => by
    change evalWithGateMaps c' (expansionGateMaps c') * evalWithGateMaps c (expansionGateMaps c) = _
    rw [PartyCircuit.op_comp, evalWithGateMaps_expansionGateMaps c,
      evalWithGateMaps_expansionGateMaps c']

/-- Each allowed gate on a cell of not exactly one party is approximated, with any nonnegative
error, by its own recorded expansion, whose sum is its operator.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 21–43 and 590–600. -/
theorem isGateApproximation_reexpand_expansionGateLists {δ : ℝ} (hδ : 0 ≤ δ) :
    {X Y : P → Type} → [∀ p, Fintype (X p)] → [∀ p, DecidableEq (X p)] →
    (c : EffectCircuit X Y) → c.IsAllowed WeightedGate.ev WeightedGate.IsAllowed →
    c.ForallGate (fun D _ _ _ ↦ D.card ≠ 1) →
      IsGateApproximation δ (reexpand c (expansionGateLists c))
        (reexpandGateMaps c (expansionGateLists c) (expansionGateMaps c))
  | _, _, _, _, PartyCircuit.done _, _, _ => trivial
  | _, _, _, _, PartyCircuit.gate _ _ _, hc, hD => ⟨hD, hc.2, hc.1, by
    simp only [expansionGateLists, expansionGateMaps, reexpandGateMaps, sub_self, norm_zero]
    exact hδ⟩
  | _, _, _, _, PartyCircuit.localOp _ _ _, hc, _ => hc
  | _, _, _, _, PartyCircuit.localOps _, hc, _ => hc
  | _, _, _, _, PartyCircuit.comp c c', hc, hD =>
    ⟨isGateApproximation_reexpand_expansionGateLists hδ c hc.1 hD.1,
      isGateApproximation_reexpand_expansionGateLists hδ c' hc.2 hD.2⟩

end EffectCircuit

namespace DistributedConstruction

variable [Fintype P] {X : P → Type} [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
  {d : P → ℕ} {V : P → Type} [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]

/-- A distributed construction read with prescribed gate operators: each nonprivate gate
is the sum of its own recorded monomial expansion. The input, local operations,
participating sets and physical outputs are unchanged.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 21–43, 137–151 and
590–600. -/
def toGateMapConstruction (C : DistributedConstruction P X d V) : GateMapConstruction P X d V :=
  { C.toDistributedConstructionData with
    circuit := C.circuit.toEffectCircuit
    gateMaps := C.circuit.toEffectCircuit.expansionGateMaps }

/-- Reading the gates as the sums of their expansions keeps the physical density.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 150–153 and 590–600. -/
theorem physicalDensity_toGateMapConstruction (C : DistributedConstruction P X d V) :
    C.toGateMapConstruction.physicalDensity = C.physicalDensity := by
  rw [DistributedConstruction.physicalDensity, OriginalCircuit.physicalDensity_eq,
    GateMapConstruction.physicalDensity, EffectCircuit.physicalDensityWithGateMaps]
  rw [show C.toGateMapConstruction.circuit.evalWithGateMaps C.toGateMapConstruction.gateMaps =
      C.circuit.op from
    (EffectCircuit.evalWithGateMaps_expansionGateMaps _).trans C.circuit.op_toEffectCircuit]
  rfl

/-- A sampled operator tensor network for `C` within `ε` in trace norm of `C.physicalDensity`,
with link alphabets at most `dimBound`, party incidence at most `degBound`, and every link
joining two parties of a common original nonprivate gate.
Source: polynomial-PEPS Theorem 5.2 (`thm:compression`), `04-compression.tex`, lines 150–175. -/
abbrev HasSampledOperatorNetwork (C : DistributedConstruction P X d V)
    (ε dimBound : ℝ) (degBound : ℕ) : Prop :=
  ∃ (Gate : Type) (_ : Fintype Gate) (_ : DecidableEq Gate)
    (participants : Gate → Finset P) (root : Gate → P)
    (hroot : ∀ g ∈ (Finset.univ : Finset Gate), root g ∈ participants g)
    (Label : Gate → Type) (_ : ∀ g, Fintype (Label g)) (k : ℕ)
    (c : (g : Gate) → Label g → ℂ)
    (T : (j : P) → DistributedOperatorContraction.GateLabelsAt
        (Finset.univ : Finset Gate) participants Label j →
      (DistributedOperatorContraction.SampleAt (Finset.univ : Finset Gate)
        participants j → Fin k) →
      Matrix (Fin (d j)) (Fin (d j)) ℂ),
    Matrix.traceNorm
        (DistributedOperatorContraction.contractedOperator Finset.univ participants root
          hroot Label k c T - C.physicalDensity) ≤ ε ∧
      (∀ e : DistributedOperatorContraction.Link Finset.univ participants root,
        (Fintype.card (DistributedOperatorContraction.alphabet Finset.univ participants
          root Label k e) : ℝ) ≤ dimBound) ∧
      (∀ j, (incidentDistributedLinks Finset.univ participants root j).card ≤ degBound) ∧
      (∀ e : DistributedOperatorContraction.Link Finset.univ participants root,
        ∀ j l, j ∈ distributedLinkParties root e.val → l ∈ distributedLinkParties root e.val →
          ∃ g : C.circuit.nonprivateLocations,
            j ∈ C.circuit.participants g ∧ l ∈ C.circuit.participants g)

/-- A sampled operator tensor network approximating both `C.physicalDensity` (within `ε`) and
a nearby pure state `|Ω⟩⟨Ω|` (within `ε + η`), together with the retained-norm bounds
`1 - η ≤ Re Tr ρ ≤ 1`, link-alphabet bound `dimBound`, degree bound `degBound`, and
common-original-gate locality.
Source: polynomial-PEPS Theorem 5.2 and Remark 5.3, `04-compression.tex`, lines 150–175 and
602–611. -/
abbrev HasSampledPureNetwork (C : DistributedConstruction P X d V)
    (Ω : EuclideanSpace ℂ ((j : P) → Fin (d j)))
    (ε η dimBound : ℝ) (degBound : ℕ) : Prop :=
  ∃ (Gate : Type) (_ : Fintype Gate) (_ : DecidableEq Gate)
    (participants : Gate → Finset P) (root : Gate → P)
    (hroot : ∀ g ∈ (Finset.univ : Finset Gate), root g ∈ participants g)
    (Label : Gate → Type) (_ : ∀ g, Fintype (Label g)) (k : ℕ)
    (c : (g : Gate) → Label g → ℂ)
    (T : (j : P) → DistributedOperatorContraction.GateLabelsAt
        (Finset.univ : Finset Gate) participants Label j →
      (DistributedOperatorContraction.SampleAt (Finset.univ : Finset Gate)
        participants j → Fin k) →
      Matrix (Fin (d j)) (Fin (d j)) ℂ),
    Matrix.traceNorm
        (DistributedOperatorContraction.contractedOperator Finset.univ participants root
          hroot Label k c T - Matrix.euclideanOuterProduct Ω Ω) ≤ ε + η ∧
      Matrix.traceNorm
        (DistributedOperatorContraction.contractedOperator Finset.univ participants root
          hroot Label k c T - C.physicalDensity) ≤ ε ∧
      1 - η ≤ C.physicalDensity.trace.re ∧
      C.physicalDensity.trace.re ≤ 1 ∧
      (∀ e : DistributedOperatorContraction.Link Finset.univ participants root,
        (Fintype.card (DistributedOperatorContraction.alphabet Finset.univ participants
          root Label k e) : ℝ) ≤ dimBound) ∧
      (∀ j, (incidentDistributedLinks Finset.univ participants root j).card ≤ degBound) ∧
      (∀ e : DistributedOperatorContraction.Link Finset.univ participants root,
        ∀ j l, j ∈ distributedLinkParties root e.val → l ∈ distributedLinkParties root e.val →
          ∃ g : C.circuit.nonprivateLocations,
            j ∈ C.circuit.participants g ∧ l ∈ C.circuit.participants g)

private theorem HasSampledOperatorNetwork.toPure
    {C : DistributedConstruction P X d V} {ε η dimBound : ℝ} {degBound : ℕ}
    (h : C.HasSampledOperatorNetwork ε dimBound degBound)
    (Ω : EuclideanSpace ℂ ((j : P) → Fin (d j))) (hΩ : ‖Ω‖ = 1)
    (hpure : Matrix.traceNorm (C.physicalDensity - Matrix.euclideanOuterProduct Ω Ω) ≤ η) :
    C.HasSampledPureNetwork Ω ε η dimBound degBound := by
  obtain ⟨Gate, _, _, participants, root, hroot, Label, _, k, c, T,
    herror, hdim, hinc, hlocal⟩ := h
  obtain ⟨hσ, hlow, hhigh⟩ := C.traceNorm_compression_sub_pure_le _ Ω hΩ herror hpure
  exact ⟨Gate, _, _, participants, root, hroot, Label, _, k, c, T,
    hσ, herror, hlow, hhigh, hdim, hinc, hlocal⟩

end DistributedConstruction

end FixedParty

namespace DistributedConstruction

section UniformCompression

attribute [local instance] Classical.propDecidable

variable {ι : Type*} (size : ι → ℝ) (hsize : ∀ i, 2 ≤ size i)
  (P : ι → Type) [∀ L, Fintype (P L)] [∀ L, DecidableEq (P L)]
  (X : ∀ L, P L → Type) [∀ L j, Fintype (X L j)] [∀ L j, DecidableEq (X L j)]
  (physicalDim : ∀ L, P L → ℕ)
  (V : ∀ L, P L → Type) [∀ L j, Fintype (V L j)] [∀ L j, DecidableEq (V L j)]
  (C₀ : ∀ L, DistributedConstruction (P L) (X L) (physicalDim L) (V L))

include hsize

/-- **Theorem 5.2 without messages, with separate arity and lifetime bounds and explicit
constants.** Under an absolute coefficient-sum bound `C_S * size L ^ s` at every nonprivate
gate, gate arity at most `a`, and party participation at most `b` (`a ≤ b`), every member of
the family admits a literal operator tensor network within `size L ^ (-p)` of its physical
density, with link alphabets at most `C_p * size L ^ α` for every
`C_p ≥ sumCompressionPrefactor r b C_N C_D C_K C_S` and every
`α ≥ sampledNetworkExponent r b n d u s p`, party incidence at most `2 * b * (a - 1)`, and
common-original-gate link locality.
Source: polynomial-PEPS Theorem 5.2 (`thm:compression`), `04-compression.tex`, lines
137–175, 199–208 and 565–600; one-dimensional note, Part II, `thm:B`,
`part2b_mps_protocol.tex:594–614`. -/
theorem uniform_sampled_network_of_sum_le_of_arity_lifetime
    (a b n d r u s : ℕ) (hab : a ≤ b) (C_N C_D C_K C_S : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ a)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (hexpansion₀ : ∀ L, (C₀ L).circuit.IsExpansionBounded r (C_S * size L ^ s))
    (p : ℝ) {C_p : ℝ} {α : ℕ}
    (hC : sumCompressionPrefactor r b C_N C_D C_K C_S ≤ C_p)
    (hα : sampledNetworkExponent r b n d u s p ≤ α) :
    ∀ L, (C₀ L).HasSampledOperatorNetwork (size L ^ (-p)) (C_p * size L ^ α)
      (2 * b * (a - 1)) := by
  have hsize0 : ∀ L, 0 ≤ size L := fun L ↦ (by norm_num : (0 : ℝ) ≤ 2).trans (hsize L)
  have hlifetime : ∀ L j, (C₀ L).circuit.toEffectCircuit.participationCount j ≤ b := by
    intro L j
    rw [← PartyCircuit.participation_eq_participationCount j (C₀ L).circuit.toEffectCircuit
      (PartyCircuit.forallGate_card_ne_one_mapGates _),
      OriginalCircuit.participation_toEffectCircuit]
    exact hlifetime₀ L j
  have hfamily :=
    GateMapConstruction.uniform_approximate_sampled_network_of_sum_le size hsize P X physicalDim
      V (fun L ↦ (C₀ L).toGateMapConstruction) b n d C_N C_D
      (fun L ↦ by
        change ((C₀ L).circuit.toEffectCircuit.numGates : ℝ) ≤ _
        rw [OriginalCircuit.numGates_toEffectCircuit]
        exact hN₀ L)
      hphysical₀
      (fun L g ↦ ((C₀ L).circuit.card_participants_toEffectCircuit_le_of_arity (harity₀ L)
        g).trans hab)
      hlifetime
      r C_K C_S u s p
      (fun L ↦ by
        obtain ⟨K, hK, hKb⟩ := hmonomial₀ L
        exact ⟨(C₀ L).circuit.toEffectCircuit.expansionGateLists, K,
          EffectCircuit.isExpansionBounded_reexpand_expansionGateLists _ (hexpansion₀ L),
          EffectCircuit.monomialCount_reexpand_expansionGateLists_le _
            ((C₀ L).circuit.monomialCount_toEffectCircuit_le_of_isMonomialBounded hK),
          hKb,
          (C₀ L).circuit.toEffectCircuit.isGateApproximation_reexpand_expansionGateLists
            (inv_nonneg.mpr (pow_nonneg (hsize0 L) _))
            (C₀ L).circuit.isAllowed_toEffectCircuit
            (PartyCircuit.forallGate_card_ne_one_mapGates _)⟩)
      hC hα
  intro L
  obtain ⟨lists, B, hB, hb, happrox, T, herror, hdim, _hinc, hlocal⟩ := hfamily L
  rw [physicalDensity_toGateMapConstruction] at herror
  refine ⟨_, _, _, _, _, _, _, _, _, _, T, herror, hdim, ?_, ?_⟩
  · intro j
    apply OriginalCircuit.card_incidentPhysicalFirstDensityLinks_le_of_arity_lifetime
      (arity := a) (lifetime := b)
    · intro g
      rw [EffectCircuit.participants_rescaledOriginal, EffectCircuit.participants_reexpand]
      exact (C₀ L).circuit.card_participants_toEffectCircuit_le_of_arity (harity₀ L) _
    · intro j
      rw [EffectCircuit.participation_rescaledOriginal, PartyCircuit.natCard_participants_mem,
        EffectCircuit.participationCount_reexpand]
      exact hlifetime L j
  · intro e j l hj hl
    obtain ⟨g, hjg, hlg⟩ := hlocal e j l hj hl
    change (C₀ L).circuit.toEffectCircuit.gateLocations at g
    change j ∈ (C₀ L).circuit.toEffectCircuit.participants g at hjg
    change l ∈ (C₀ L).circuit.toEffectCircuit.participants g at hlg
    refine ⟨(C₀ L).circuit.toEffectCircuitLocationsEquiv.symm g, ?_⟩
    rw [← OriginalCircuit.participants_toEffectCircuitLocationsEquiv, Equiv.apply_symm_apply]
    exact ⟨hjg, hlg⟩

/-- **Theorem 5.2 without messages, from coefficient-sum bounds (equal arity and lifetime).**
Specializes `uniform_sampled_network_of_sum_le_of_arity_lifetime` to `a = b`.
Source: polynomial-PEPS Theorem 5.2 (`thm:compression`), `04-compression.tex`, lines
137–175, 199–208 and 565–588. -/
theorem uniform_sampled_network_of_sum_le
    (b n d r u s : ℕ) (C_N C_D C_K C_S : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (hexpansion₀ : ∀ L, (C₀ L).circuit.IsExpansionBounded r (C_S * size L ^ s))
    (p : ℝ) {C_p : ℝ} {α : ℕ}
    (hC : sumCompressionPrefactor r b C_N C_D C_K C_S ≤ C_p)
    (hα : sampledNetworkExponent r b n d u s p ≤ α) :
    ∀ L, (C₀ L).HasSampledOperatorNetwork (size L ^ (-p)) (C_p * size L ^ α)
      (2 * b * (b - 1)) :=
  uniform_sampled_network_of_sum_le_of_arity_lifetime size hsize P X physicalDim V C₀
    b b n d r u s le_rfl C_N C_D C_K C_S hN₀ hphysical₀ harity₀ hlifetime₀
    hmonomial₀ hexpansion₀ p hC hα

/-- **Theorem 5.2 without messages, with explicit constants.** Under the hypotheses of
`exists_uniform_sampled_network`, every member of the family admits a literal operator tensor
network within `size L ^ (-p)` of its physical density, whose link alphabets are at most
`C_p * size L ^ α` for every `C_p ≥ compressionPrefactor r b C_N C_D C_K C_C` and every
`α ≥ compressionExponent r b n d u v p`. The incidence and link-locality bounds are those of
the compression theorem.
Source: polynomial-PEPS Theorem 5.2 (`thm:compression`), `04-compression.tex`, lines
137–175 and 565–588. -/
theorem uniform_sampled_network_of_le
    (b n d r u v : ℕ) (C_N C_D C_K C_C : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (htermwise₀ : ∀ L, (C₀ L).circuit.IsTermwiseBounded r (C_C * size L ^ v))
    (p : ℝ) {C_p : ℝ} {α : ℕ}
    (hC : compressionPrefactor r b C_N C_D C_K C_C ≤ C_p)
    (hα : compressionExponent r b n d u v p ≤ α) :
    ∀ L, (C₀ L).HasSampledOperatorNetwork (size L ^ (-p)) (C_p * size L ^ α)
      (2 * b * (b - 1)) :=
  uniform_sampled_network_of_sum_le size hsize P X physicalDim V C₀ b n d r u (u + v) C_N C_D
    C_K (max C_K 0 * max C_C 0) hN₀ hphysical₀ harity₀ hlifetime₀ hmonomial₀
    (fun L ↦ by
      obtain ⟨K, hK, hKb⟩ := hmonomial₀ L
      have hL0 : 0 ≤ size L := by linarith [hsize L]
      exact (C₀ L).circuit.isExpansionBounded_of_termwise_power_bounds (size L) (max C_K 0)
        (max C_C 0) u v hL0 (le_max_right _ _) hK
        (EffectCircuit.IsTermwiseBounded.mono_coefficient (htermwise₀ L)
          (mul_pow_le_max_zero_mul_pow C_C hL0 v))
        (hKb.trans (mul_pow_le_max_zero_mul_pow C_K hL0 u)))
    p (by rwa [compressionPrefactor_eq_sumCompressionPrefactor] at hC) hα

/-- **Theorem 5.2 without messages, for distributed constructions.** Consider a
family of distributed constructions, indexed by `ι` with sizes `size L ≥ 2`, whose nonprivate
gate count and physical dimensions are uniformly polynomial, whose nonprivate gates have at
most `b` participants, whose parties participate in at most `b` nonprivate gates over the
whole construction, and whose gate expansions have uniformly polynomially many monomials,
at most `r` pair effects per monomial and uniformly polynomially bounded coefficients. Then
for every `p > 0` there are constants, chosen before the family member, such that every
member admits a literal operator tensor network `σ`, with one node per party and the physical
ket and bra legs of that party, satisfying `‖σ - ρ‖₁ ≤ size L ^ (-p)` for the actual physical
density `ρ`. Its link alphabets are uniformly polynomial, each party meets at most
`2 b (b - 1)` links, and each link joins two parties of a common original nonprivate gate.

The actual expansions are exact, so they serve at every inverse-power accuracy. The constants
are `compressionPrefactor r b C_N C_D C_K C_C` and `compressionExponent r b n d u v p`, as in
`uniform_sampled_network_of_le`.
Source: polynomial-PEPS Theorem 5.2 (`thm:compression`), `04-compression.tex`, lines
137–175. -/
theorem exists_uniform_sampled_network
    (b n d r u v : ℕ) (C_N C_D C_K C_C : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (htermwise₀ : ∀ L, (C₀ L).circuit.IsTermwiseBounded r (C_C * size L ^ v))
    (p : ℝ) (hp : 0 < p) :
    ∃ (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      (C₀ L).HasSampledOperatorNetwork (size L ^ (-p)) (C_p * size L ^ α) (2 * b * (b - 1)) :=
  ⟨compressionPrefactor r b C_N C_D C_K C_C, compressionExponent r b n d u v p,
    (compressionPrefactor_pos r b C_N C_D C_K C_C).le, compressionExponent_pos r b n d u v hp,
    uniform_sampled_network_of_le size hsize P X physicalDim V C₀ b n d r u v C_N C_D C_K C_C hN₀
      hphysical₀ harity₀ hlifetime₀ hmonomial₀ htermwise₀ p le_rfl le_rfl⟩

/-- **Remark 5.3 for a family of distributed constructions.** Under the hypotheses of the
compression theorem, suppose that the actual physical density `ρ_L` of every member lies within
`η_L` in trace norm of the pure state of a unit vector `Ω_L`. Then for every `p > 0` there are
constants, chosen before the family member, such that every member admits a literal operator
tensor network `σ_L` with the resource bounds of the compression theorem and
`‖σ_L - |Ω_L⟩⟨Ω_L|‖₁ ≤ size L ^ (-p) + η_L`, while the retained norm satisfies
`1 - η_L ≤ Re Tr ρ_L ≤ 1`. The density `ρ_L` is not renormalized, and `σ_L` need be neither
positive nor Hermitian. No bound on private dimensions or Schmidt ranks is assumed.
Source: polynomial-PEPS Remark 5.3 (`rem:compression-retained-norm`), `04-compression.tex`,
lines 602–611, with Theorem 5.2, lines 137–175. -/
theorem exists_uniform_sampled_network_sub_pure_le
    (b n d r u v : ℕ) (C_N C_D C_K C_C : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (htermwise₀ : ∀ L, (C₀ L).circuit.IsTermwiseBounded r (C_C * size L ^ v))
    (Ω : ∀ L, EuclideanSpace ℂ ((j : P L) → Fin (physicalDim L j)))
    (hΩ : ∀ L, ‖Ω L‖ = 1) (η : ι → ℝ)
    (hpure : ∀ L, Matrix.traceNorm
      ((C₀ L).physicalDensity - Matrix.euclideanOuterProduct (Ω L) (Ω L)) ≤ η L)
    (p : ℝ) (hp : 0 < p) :
    ∃ (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      (C₀ L).HasSampledPureNetwork (Ω L) (size L ^ (-p)) (η L)
        (C_p * size L ^ α) (2 * b * (b - 1)) := by
  obtain ⟨C_p, α, hC, hα, hfamily⟩ := exists_uniform_sampled_network size hsize P X physicalDim V C₀
    b n d r u v C_N C_D C_K C_C hN₀ hphysical₀ harity₀ hlifetime₀ hmonomial₀ htermwise₀ p hp
  exact ⟨C_p, α, hC, hα, fun L ↦ (hfamily L).toPure (Ω L) (hΩ L) (hpure L)⟩

/-- Uniform compression with separate participant and lifetime bounds, from an absolute
coefficient-sum bound at every nonprivate gate.
The larger bound `b` is used for sampling; the same actual sampled network
has incidence at most `2 * b * (a - 1)`. No numerical degree is supplied as a premise.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex:137–175,565–600`;
one-dimensional note, Part II, `thm:B`, `part2b_mps_protocol.tex:594–614`. -/
theorem exists_uniform_sampled_network_of_arity_lifetime
    (a b n d r u s : ℕ) (hab : a ≤ b) (C_N C_D C_K C_S : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ a)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (hexpansion₀ : ∀ L, (C₀ L).circuit.IsExpansionBounded r (C_S * size L ^ s))
    (p : ℝ) (hp : 0 < p) :
    ∃ (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      (C₀ L).HasSampledOperatorNetwork (size L ^ (-p)) (C_p * size L ^ α) (2 * b * (a - 1)) :=
  ⟨sumCompressionPrefactor r b C_N C_D C_K C_S, sampledNetworkExponent r b n d u s p,
    by rw [sumCompressionPrefactor]; exact (sampledNetworkPrefactor_pos _ _ _ _ _ _).le,
    sampledNetworkExponent_pos _ _ _ _ _ _ hp,
    uniform_sampled_network_of_sum_le_of_arity_lifetime size hsize P X physicalDim V C₀
      a b n d r u s hab C_N C_D C_K C_S hN₀ hphysical₀ harity₀ hlifetime₀
      hmonomial₀ hexpansion₀ p le_rfl le_rfl⟩

/-- The same sampled network approximates a nearby pure state, retaining the
actual separate participant and lifetime incidence bound.
Source: polynomial-PEPS Remark 5.3, `04-compression.tex:602–611`, and
one-dimensional note, Part II, `thm:B`, `part2b_mps_protocol.tex:587–614`. -/
theorem exists_uniform_sampled_network_sub_pure_le_of_arity_lifetime
    (a b n d r u s : ℕ) (hab : a ≤ b) (C_N C_D C_K C_S : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.nonprivateCount : ℝ) ≤ C_N * size L ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * size L ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ a)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participation j ≤ b)
    (hmonomial₀ : ∀ L, ∃ K : ℕ, (C₀ L).circuit.IsMonomialBounded K ∧
      (K : ℝ) ≤ C_K * size L ^ u)
    (hexpansion₀ : ∀ L, (C₀ L).circuit.IsExpansionBounded r (C_S * size L ^ s))
    (Ω : ∀ L, EuclideanSpace ℂ ((j : P L) → Fin (physicalDim L j)))
    (hΩ : ∀ L, ‖Ω L‖ = 1) (η : ι → ℝ)
    (hpure : ∀ L, Matrix.traceNorm
      ((C₀ L).physicalDensity - Matrix.euclideanOuterProduct (Ω L) (Ω L)) ≤ η L)
    (p : ℝ) (hp : 0 < p) :
    ∃ (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      (C₀ L).HasSampledPureNetwork (Ω L) (size L ^ (-p)) (η L)
        (C_p * size L ^ α) (2 * b * (a - 1)) := by
  obtain ⟨C_p, α, hC, hα, hfamily⟩ :=
    exists_uniform_sampled_network_of_arity_lifetime size hsize P X physicalDim V C₀
      a b n d r u s hab C_N C_D C_K C_S hN₀ hphysical₀ harity₀ hlifetime₀
      hmonomial₀ hexpansion₀ p hp
  exact ⟨C_p, α, hC, hα, fun L ↦ (hfamily L).toPure (Ω L) (hΩ L) (hpure L)⟩

end UniformCompression

end DistributedConstruction

end QuantumCircuit.Party

section UniformMessageGateCompression

open scoped Matrix ComplexConjugate NNReal

namespace QuantumCircuit.Party.GateMapConstruction
open TNLean.Network ManyBody
attribute [local instance] Classical.propDecidable

/-- Original message-containing expansions available at every fixed
inverse-power precision yield uniform literal operator networks for the
original physical density. Polynomial bounds on the expanded monomial counts
and coefficients are derived from the original counts, individual coefficients,
and bounded polynomial-dimensional messages.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 32–43,
137–175, 565–588 and 590–600. -/
theorem exists_uniform_message_sampled_network
    {ι : Type*} (size : ι → ℝ) (hsize : ∀ i, 2 ≤ size i)
    (P : ι → Type) [∀ L, Fintype (P L)] [∀ L, DecidableEq (P L)]
    (X : ∀ L, P L → Type) [∀ L j, Fintype (X L j)] [∀ L j, DecidableEq (X L j)]
    (physicalDim : ∀ L, P L → ℕ)
    (V : ∀ L, P L → Type) [∀ L j, Fintype (V L j)] [∀ L j, DecidableEq (V L j)]
    (C₀ : ∀ L, GateMapConstruction (P L) (X L) (physicalDim L) (V L))
    (b n d : ℕ) (C_N C_D : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.numGates : ℝ) ≤ C_N * (size L) ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * (size L) ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participationCount j ≤ b)
    (hMessageAvailability : ∀ q : ℕ,
      ∃ (r m : ℕ) (C_K C_C C_M : ℝ) (u v z : ℕ), ∀ L,
          ∃ (lists : (C₀ L).circuit.MessageGateLists) (K : ℕ),
            (C₀ L).circuit.IsMessageResourceBounded r m K
              (C_M * (size L) ^ z) (C_C * (size L) ^ v) lists ∧
            (K : ℝ) ≤ C_K * (size L) ^ u ∧
            (C₀ L).circuit.IsMessageGateApproximation ((size L) ^ q)⁻¹
              lists (C₀ L).gateMaps)
    (p : ℝ) (hp : 0 < p) :
    let countC := 1 + max C_N 0
    let t := ⌈p⌉₊
    let q := n + t + ⌈16 * countC⌉₊
    ∃ (r : ℕ) (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      let C := C₀ L
      let ref := C.circuit
      let Goriginal := C.gateMaps
      let hL : 2 ≤ (size L) := hsize L
      let D : ℝ≥0 := ⟨(1 + max C_D 0) * (size L) ^ d, by positivity⟩
      ∃ lists : ref.GateLists,
        let w := ref.reexpand lists
        let G := ref.reexpandGateMaps lists Goriginal
        let hNre : (w.numGates : ℝ) ≤ countC * (size L) ^ n := by
          rw [ref.numGates_reexpand lists]
          exact (hN₀ L).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
        ∃ (B : ℝ≥0) (_ : 1 ≤ B)
          (hb : w.IsExpansionBounded r (B : ℝ))
          (happrox : w.IsGateApproximation ((size L) ^ q)⁻¹ G),
        let ε := ((size L) ^ t)⁻¹
        let hε : 0 < ε := by positivity
        let hbudget : w.IsGateApproximation (sourceGateBudget (ε / 2) w.numGates) G := by
          have hprecision : w.IsGateApproximation
              ((size L) ^ (n + ⌈(t : ℝ)⌉₊ + ⌈16 * countC⌉₊))⁻¹ G := by
            simpa only [Nat.ceil_natCast] using happrox
          simpa only [Real.rpow_neg (by linarith [hsize L] : 0 ≤ (size L)),
            Real.rpow_natCast] using
            w.isGateApproximation_budget_of_power_bound G (size L) countC (t : ℝ)
              w.numGates n (hsize L) (by dsimp [countC]; linarith [le_max_right C_N 0])
              hNre hprecision
        let W := w.rescaledOriginal (sourceGateBudget_pos (half_pos hε) _).le G hbudget
        let hbW := w.isExpansionBounded_rescaledOriginal
          (sourceGateBudget_pos (half_pos hε) _).le G hbudget hb
        let R := W.replacement (sourceGateBudget_pos hε w.numGates) hbW
        let k := binomialSampleCount (max 1 (Fintype.card R.sourceLocations))
          ((B : ℝ) ^ (4 * b) * (D : ℝ) ^ (4 : ℕ)) ε
        ∃ T : (j : P L) → DistributedOperatorContraction.GateLabelsAt
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val)
            (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) j →
            (DistributedOperatorContraction.SampleAt
              (Finset.univ : Finset R.nonemptyGateLocations)
              (fun g ↦ R.participants g.val) j → Fin k) →
            Matrix (Fin (physicalDim L j)) (Fin (physicalDim L j)) ℂ,
          Matrix.traceNorm
            (DistributedOperatorContraction.contractedOperator
                (Finset.univ : Finset R.nonemptyGateLocations)
                (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R)
                (fun g _ ↦ SourceCircuit.sourceGateRoot_mem R g)
                (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) k
                (DistributedOperatorContraction.densityPairCoefficient
                  (Gate := R.nonemptyGateLocations)
                  (fun g ↦ R.branchLabels g.val) (fun g ↦ R.branchLabels g.val)
                  (fun g ↦ R.branchCoefficient g.val) (fun g ↦ R.branchCoefficient g.val)
                  (fun g ↦ (k : ℂ)⁻¹ ^ (pairSampleLabels (R.participants g.val)).card)) T -
              C.physicalDensity) ≤ (size L) ^ (-p) ∧
          (∀ e : DistributedOperatorContraction.Link
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R),
            (Fintype.card (DistributedOperatorContraction.alphabet
              (Finset.univ : Finset R.nonemptyGateLocations)
              (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R)
              (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) k e) : ℝ) ≤
                C_p * (size L) ^ α) ∧
          (∀ j, (incidentDistributedLinks (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R) j).card ≤
              2 * b * (b - 1)) ∧
          (∀ e : DistributedOperatorContraction.Link
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R),
            ∀ j l, j ∈ distributedLinkParties (SourceCircuit.sourceGateRoot R) e.val →
              l ∈ distributedLinkParties (SourceCircuit.sourceGateRoot R) e.val →
              ∃ g : ref.gateLocations, j ∈ ref.participants g ∧ l ∈ ref.participants g) := by
  classical
  have hExpandedAvailability : ∀ q : ℕ, ∃ (r : ℕ) (C_K C_C : ℝ) (u v : ℕ), ∀ L,
        ∃ (lists : (C₀ L).circuit.GateLists) (K : ℕ),
          ((C₀ L).circuit.reexpand lists).IsTermwiseBounded r (C_C * (size L) ^ v) ∧
          (∀ g, ((C₀ L).circuit.reexpand lists).monomialCount g ≤ K) ∧
          (K : ℝ) ≤ C_K * (size L) ^ u ∧
          ((C₀ L).circuit.reexpand lists).IsGateApproximation ((size L) ^ q)⁻¹
            ((C₀ L).circuit.reexpandGateMaps lists (C₀ L).gateMaps) := by
    intro q
    obtain ⟨r, m, C_K₀, C_C₀, C_M₀, u, v, z, hLists⟩ := hMessageAvailability q
    let C_K := max C_K₀ 0
    let C_C := max C_C₀ 0
    let C_M := max C_M₀ 0
    have hCC : 0 ≤ C_C := le_max_right _ _
    have hCM : 0 ≤ C_M := le_max_right _ _
    let A := C_K * (1 + C_M) ^ m
    let Ccoeff := C_K * C_C * (1 + C_M) ^ m
    refine ⟨r, 1 + A, Ccoeff, u + z * m, u + v + z * m, ?_⟩
    intro L
    obtain ⟨lists, K, hresources₀, hK₀, happrox⟩ := hLists L
    have hL0 : 0 ≤ size L := (by norm_num : (0 : ℝ) ≤ 2).trans (hsize L)
    have hresources :=
      (hresources₀.mono_dimension (mul_pow_le_max_zero_mul_pow C_M₀ hL0 z)).mono_coefficient
        (mul_pow_le_max_zero_mul_pow C_C₀ hL0 v)
    have hK : (K : ℝ) ≤ C_K * (size L) ^ u :=
      hK₀.trans (mul_pow_le_max_zero_mul_pow C_K₀ hL0 u)
    let w := (C₀ L).circuit
    let D := (1 + C_M) * (size L) ^ z
    let C := C_C * (size L) ^ v
    let expanded := w.expandMessageGateLists lists
    let K' := ⌈(K : ℝ) * D ^ m⌉₊
    have hLone : 1 ≤ (size L) := le_trans (by norm_num) (hsize L)
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right hCM) (one_le_pow₀ hLone)
    have hC : 0 ≤ C := mul_nonneg hCC (pow_nonneg (zero_le_one.trans hLone) _)
    have hresources' : w.IsMessageResourceBounded r m K D C lists :=
      hresources.mono_dimension (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity))
    have hcount := w.monomialCount_expandMessageGateLists_le hD lists hresources'
    have hterm := w.isTermwiseBounded_expandMessageGateLists hD hC lists (C₀ L).gateMaps
      happrox hresources'
    have hcountPower : (K : ℝ) * D ^ m ≤ A * (size L) ^ (u + z * m) := by
      calc
        _ ≤ (C_K * (size L) ^ u) * D ^ m :=
          mul_le_mul_of_nonneg_right hK (by positivity)
        _ = _ := by dsimp [D, A]; rw [mul_pow, pow_add, pow_mul]; ring
    have hceilPower : (K' : ℝ) ≤ (1 + A) * (size L) ^ (u + z * m) := by
      simpa only [add_comm A 1] using Nat.ceil_le_add_one_mul_of_le_mul
        (by positivity : 0 ≤ (K : ℝ) * D ^ m) hcountPower (one_le_pow₀ hLone)
    have hcoeffPower : (K : ℝ) * C * D ^ m ≤
        Ccoeff * (size L) ^ (u + v + z * m) := by
      calc
        _ ≤ ((C_K * (size L) ^ u) * C) * D ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hC) (by positivity)
        _ = _ := by dsimp [C, D, Ccoeff]; rw [mul_pow, pow_add, pow_add, pow_mul]; ring
    exact ⟨expanded, K', hterm.mono_coefficient hcoeffPower, hcount,
      hceilPower, w.isGateApproximation_expandMessageGateLists lists (C₀ L).gateMaps happrox⟩
  exact exists_uniform_approximate_sampled_network size hsize P X physicalDim V C₀ b n d C_N C_D
    hN₀ hphysical₀ harity₀ hlifetime₀ hExpandedAvailability p hp


/-- Exact original message-containing expansions yield uniform literal operator
networks for the original physical density. The resource constants and the
original exact expansions are fixed independently of the requested accuracy.
Source: polynomial-PEPS Theorem 5.2, `04-compression.tex`, lines 32–43,
137–175 and 565–588. -/
theorem exists_uniform_exact_message_sampled_network
    {ι : Type*} (size : ι → ℝ) (hsize : ∀ i, 2 ≤ size i)
    (P : ι → Type) [∀ L, Fintype (P L)] [∀ L, DecidableEq (P L)]
    (X : ∀ L, P L → Type) [∀ L j, Fintype (X L j)] [∀ L j, DecidableEq (X L j)]
    (physicalDim : ∀ L, P L → ℕ)
    (V : ∀ L, P L → Type) [∀ L j, Fintype (V L j)] [∀ L j, DecidableEq (V L j)]
    (C₀ : ∀ L, GateMapConstruction (P L) (X L) (physicalDim L) (V L))
    (b n d : ℕ) (C_N C_D : ℝ)
    (hN₀ : ∀ L, ((C₀ L).circuit.numGates : ℝ) ≤ C_N * (size L) ^ n)
    (hphysical₀ : ∀ L j, (physicalDim L j : ℝ) ≤ C_D * (size L) ^ d)
    (harity₀ : ∀ L g, ((C₀ L).circuit.participants g).card ≤ b)
    (hlifetime₀ : ∀ L j, (C₀ L).circuit.participationCount j ≤ b)
    (r₀ m₀ : ℕ) (C_K C_C C_M : ℝ) (u v z : ℕ)
    (hExactMessageExpansion : ∀ L,
      ∃ (lists : (C₀ L).circuit.MessageGateLists) (K : ℕ),
        (C₀ L).circuit.IsMessageResourceBounded r₀ m₀ K
          (C_M * (size L) ^ z) (C_C * (size L) ^ v) lists ∧
        (K : ℝ) ≤ C_K * (size L) ^ u ∧
        (C₀ L).circuit.IsMessageGateApproximation 0 lists (C₀ L).gateMaps)
    (p : ℝ) (hp : 0 < p) :
    let countC := 1 + max C_N 0
    let t := ⌈p⌉₊
    let q := n + t + ⌈16 * countC⌉₊
    ∃ (r : ℕ) (C_p : ℝ) (α : ℕ), 0 ≤ C_p ∧ 0 < α ∧ ∀ L,
      let C := C₀ L
      let ref := C.circuit
      let Goriginal := C.gateMaps
      let hL : 2 ≤ (size L) := hsize L
      let D : ℝ≥0 := ⟨(1 + max C_D 0) * (size L) ^ d, by positivity⟩
      ∃ lists : ref.GateLists,
        let w := ref.reexpand lists
        let G := ref.reexpandGateMaps lists Goriginal
        let hNre : (w.numGates : ℝ) ≤ countC * (size L) ^ n := by
          rw [ref.numGates_reexpand lists]
          exact (hN₀ L).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
        ∃ (B : ℝ≥0) (_ : 1 ≤ B)
          (hb : w.IsExpansionBounded r (B : ℝ))
          (happrox : w.IsGateApproximation ((size L) ^ q)⁻¹ G),
        let ε := ((size L) ^ t)⁻¹
        let hε : 0 < ε := by positivity
        let hbudget : w.IsGateApproximation (sourceGateBudget (ε / 2) w.numGates) G := by
          have hprecision : w.IsGateApproximation
              ((size L) ^ (n + ⌈(t : ℝ)⌉₊ + ⌈16 * countC⌉₊))⁻¹ G := by
            simpa only [Nat.ceil_natCast] using happrox
          simpa only [Real.rpow_neg (by linarith [hsize L] : 0 ≤ (size L)),
            Real.rpow_natCast] using
            w.isGateApproximation_budget_of_power_bound G (size L) countC (t : ℝ)
              w.numGates n (hsize L) (by dsimp [countC]; linarith [le_max_right C_N 0])
              hNre hprecision
        let W := w.rescaledOriginal (sourceGateBudget_pos (half_pos hε) _).le G hbudget
        let hbW := w.isExpansionBounded_rescaledOriginal
          (sourceGateBudget_pos (half_pos hε) _).le G hbudget hb
        let R := W.replacement (sourceGateBudget_pos hε w.numGates) hbW
        let k := binomialSampleCount (max 1 (Fintype.card R.sourceLocations))
          ((B : ℝ) ^ (4 * b) * (D : ℝ) ^ (4 : ℕ)) ε
        ∃ T : (j : P L) → DistributedOperatorContraction.GateLabelsAt
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val)
            (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) j →
            (DistributedOperatorContraction.SampleAt
              (Finset.univ : Finset R.nonemptyGateLocations)
              (fun g ↦ R.participants g.val) j → Fin k) →
            Matrix (Fin (physicalDim L j)) (Fin (physicalDim L j)) ℂ,
          Matrix.traceNorm
            (DistributedOperatorContraction.contractedOperator
                (Finset.univ : Finset R.nonemptyGateLocations)
                (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R)
                (fun g _ ↦ SourceCircuit.sourceGateRoot_mem R g)
                (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) k
                (DistributedOperatorContraction.densityPairCoefficient
                  (Gate := R.nonemptyGateLocations)
                  (fun g ↦ R.branchLabels g.val) (fun g ↦ R.branchLabels g.val)
                  (fun g ↦ R.branchCoefficient g.val) (fun g ↦ R.branchCoefficient g.val)
                  (fun g ↦ (k : ℂ)⁻¹ ^ (pairSampleLabels (R.participants g.val)).card)) T -
              C.physicalDensity) ≤ (size L) ^ (-p) ∧
          (∀ e : DistributedOperatorContraction.Link
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R),
            (Fintype.card (DistributedOperatorContraction.alphabet
              (Finset.univ : Finset R.nonemptyGateLocations)
              (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R)
              (fun g ↦ R.branchLabels g.val × R.branchLabels g.val) k e) : ℝ) ≤
                C_p * (size L) ^ α) ∧
          (∀ j, (incidentDistributedLinks (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R) j).card ≤
              2 * b * (b - 1)) ∧
          (∀ e : DistributedOperatorContraction.Link
            (Finset.univ : Finset R.nonemptyGateLocations)
            (fun g ↦ R.participants g.val) (SourceCircuit.sourceGateRoot R),
            ∀ j l, j ∈ distributedLinkParties (SourceCircuit.sourceGateRoot R) e.val →
              l ∈ distributedLinkParties (SourceCircuit.sourceGateRoot R) e.val →
              ∃ g : ref.gateLocations, j ∈ ref.participants g ∧ l ∈ ref.participants g) := by
  classical
  have hAvailability : ∀ q : ℕ,
      ∃ (r m : ℕ) (C_K C_C C_M : ℝ) (u v z : ℕ), ∀ L,
          ∃ (lists : (C₀ L).circuit.MessageGateLists) (K : ℕ),
            (C₀ L).circuit.IsMessageResourceBounded r m K
              (C_M * (size L) ^ z) (C_C * (size L) ^ v) lists ∧
            (K : ℝ) ≤ C_K * (size L) ^ u ∧
            (C₀ L).circuit.IsMessageGateApproximation ((size L) ^ q)⁻¹
              lists (C₀ L).gateMaps := by
    intro q
    refine ⟨r₀, m₀, C_K, C_C, C_M, u, v, z, ?_⟩
    intro L
    obtain ⟨lists, K, hresources, hK, hExact⟩ := hExactMessageExpansion L
    have hL0 : 0 ≤ (size L) := (by norm_num : (0 : ℝ) ≤ 2).trans (hsize L)
    exact ⟨lists, K, hresources, hK,
      hExact.mono (inv_nonneg.mpr (pow_nonneg hL0 q))⟩
  exact exists_uniform_message_sampled_network size hsize P X physicalDim V C₀ b n d C_N C_D
    hN₀ hphysical₀ harity₀ hlifetime₀ hAvailability p hp

end QuantumCircuit.Party.GateMapConstruction

end UniformMessageGateCompression
