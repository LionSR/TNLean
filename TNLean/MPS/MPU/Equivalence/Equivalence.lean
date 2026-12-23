/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Topology.Connected.PathConnected
import TNLean.MPS.MPU.CanonicalForm.MPUCanonicalForm
import TNLean.MPS.MPU.CanonicalForm.PhysicalAncilla
import TNLean.MPS.MPU.CanonicalForm.BondPadding
import TNLean.MPS.Operator.Product.BlockOp

/-!
# Equivalence of matrix product unitary tensors

This file formalizes strict equivalence and equivalence after attaching physical
identity ancillas and then blocking, following arXiv:1703.09188, lines 706--724.
It also formalizes strict equivalence under symmetry and the coherent-family
variant of stabilized equivalence from lines 1340--1366.

Two tensors of bond dimensions `Da` and `Db` are compared after unused bond
directions are adjoined to each up to a common bond dimension `D'`
(`MPOTensor.padBond`); the path runs in bond dimension `D'`. **Local fix
(arXiv:1703.09188, lines 706--724):** the source does not say in which space a
path between tensors of different bond dimensions runs. Its canonical form
admits the adjoined directions; the library's canonical form does not, so the
definitions state the endpoints as the enlarged tensors and require canonical
form of the original tensors. See `docs/paper-gaps/mpu_equivalence_fixed_bond.tex`.
Strict paths remain inside the MPU locus; only the canonical-form condition from
the paper is omitted along the path. The case `D' = Da = Db` is the former
fixed-bond definition (`StrictlyEquivalent.of_fixedBond`).

The symmetry used after adjoining an identity ancilla is supplied as part of a
coherent dimension-indexed family. This avoids extending an action arbitrarily
from operators of the form \(X\otimes I\) to the full enlarged operator algebra.
Blocking, by contrast, canonically conjugates the action along the finite-chain
configuration equivalence.

## Main definitions

* `MPOTensor.StrictlyEquivalent`: path connectedness inside the MPU locus of a
  common enlarged bond dimension.
* `MPOTensor.Equivalent`: strict equivalence after positive identity-ancilla
  attachment and a common positive blocking length.
* `MPOTensor.FiniteChainOperatorSymmetry`: an operator action at specified chain lengths.
* `MPOTensor.FiniteChainOperatorSymmetryFamily`: coherent actions across physical dimensions.
* `MPOTensor.StrictlyEquivalentUnderSymmetry`: strict equivalence through invariant MPUs.
* `MPOTensor.EquivalentUnderSymmetry`: stabilized equivalence through invariant MPUs.
-/

open scoped Matrix Kronecker

namespace MPOTensor

variable {α β : Type*} {d da db D Da Db : ℕ}

/-- A finite-chain operator symmetry on local physical alphabet \(\alpha\) consists of an
action on every length-\(N\) operator space and a set of chain lengths on which
that action is imposed.

No continuity, linearity, or compatibility between different chain lengths is
assumed at this abstract level.

Source: arXiv:1703.09188, Definition `def:strictly-equivalent-symmetry`,
lines 1345--1354. -/
structure FiniteChainOperatorSymmetry (α : Type*) where
  applicable : Set ℕ
  action : {N : ℕ} →
    Matrix (Fin N → α) (Fin N → α) ℂ →
      Matrix (Fin N → α) (Fin N → α) ℂ

/-- A matrix product operator tensor is invariant under a finite-chain symmetry
when every applicable periodic operator satisfies
\(\mathcal S[W^{(N)}]=W^{(N)}\).

**Local fix (arXiv:1703.09188, line 1353):** the displayed source equation
repeats the transformed operator on both sides. The intended right-hand side is
the original operator. See `docs/paper-gaps/mpu_canonical_form_full_support.tex`.

Source: arXiv:1703.09188, Definition `def:strictly-equivalent-symmetry`,
lines 1345--1354. -/
def IsInvariantUnderSymmetry (S : FiniteChainOperatorSymmetry α)
    (W : MPTensor (α × α) (Fin D)) : Prop :=
  ∀ ⦃N : ℕ⦄, N ∈ S.applicable → S.action (mpo W N) = mpo W N

/-- Pointwise equivalent invariance equations at the same applicable chain
lengths give equivalent symmetry-invariance predicates.
This is the pointwise step in arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`. -/
theorem isInvariantUnderSymmetry_iff_of_pointwise
    (S T : FiniteChainOperatorSymmetry α) (U V : MPTensor (α × α) (Fin D))
    (happlicable : S.applicable = T.applicable)
    (hST : ∀ N : ℕ, S.action (mpo U N) = mpo U N ↔ T.action (mpo V N) = mpo V N) :
    IsInvariantUnderSymmetry S U ↔ IsInvariantUnderSymmetry T V := by
  unfold IsInvariantUnderSymmetry
  simp_rw [happlicable, hST]

/-- Adjunction on every positive-length periodic operator.
Source: arXiv:1703.09188, time reversal, lines 965--973. -/
def daggerSymmetry (α : Type*) : FiniteChainOperatorSymmetry α where
  applicable := {N | 0 < N}
  action := fun X ↦ Xᴴ

/-- Transposition on every positive-length periodic operator.
Source: arXiv:1703.09188, transposition, lines 1258--1264. -/
def transposeSymmetry (α : Type*) : FiniteChainOperatorSymmetry α where
  applicable := {N | 0 < N}
  action := fun X ↦ Xᵀ

/-- Entrywise conjugation on every positive-length periodic operator.
Source: arXiv:1703.09188, conjugation, lines 1005--1010. -/
def conjugationSymmetry (α : Type*) : FiniteChainOperatorSymmetry α where
  applicable := {N | 0 < N}
  action := fun X ↦ X.map (starRingEnd ℂ)

/-- Attach an identity ancilla of dimension \(x\) to a finite-chain operator.

This is the canonical embedding \(X\mapsto X\otimes I\), written in the
sitewise product coordinates used by `tensorPhysicalId`.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1364. -/
def tensorPhysicalIdOperator {d N : ℕ}
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (x : ℕ) :
    Matrix (Fin N → Fin (d * x)) (Fin N → Fin (d * x)) ℂ :=
  Matrix.reindex (finTupleProdEquiv N d x).symm
    (finTupleProdEquiv N d x).symm
    (X ⊗ₖ (1 : Matrix (Fin N → Fin x) (Fin N → Fin x) ℂ))

/-- A physical-dimension-indexed family of finite-chain symmetries whose actions
commute with adjoining the canonical identity ancilla.

The applicable lengths are common to every physical dimension. The semiconjugacy
law specifies the enlarged-dimension action on the image of \(X\mapsto X\otimes I\),
while the action on the rest of the enlarged operator algebra remains supplied
data rather than an arbitrary extension.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1364. -/
structure FiniteChainOperatorSymmetryFamily where
  applicable : Set ℕ
  action : {d N : ℕ} →
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ →
      Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ
  tensorPhysicalId_semiconj : ∀ (d x N : ℕ),
    Function.Semiconj (fun X ↦ tensorPhysicalIdOperator X x)
      (@action d N) (@action (d * x) N)

/-- The component of a coherent symmetry family at physical dimension \(d\). -/
def FiniteChainOperatorSymmetryFamily.at
    (S : FiniteChainOperatorSymmetryFamily) (d : ℕ) :
    FiniteChainOperatorSymmetry (Fin d) where
  applicable := S.applicable
  action := S.action

/-- Canonically transport a symmetry through blocking \(k\) consecutive sites.
Its applicable blocked lengths are exactly those \(N\) for which the original
length \(Nk\) is applicable.

Source: arXiv:1703.09188, line 1366. -/
noncomputable def FiniteChainOperatorSymmetry.block
    (S : FiniteChainOperatorSymmetry α) (k : ℕ) :
    FiniteChainOperatorSymmetry (Fin k → α) where
  applicable := {N | N * k ∈ S.applicable}
  action := fun {N} X ↦
    let e := Kraus.blockConfigEquiv α N k
    Matrix.reindex e.symm e.symm (S.action (Matrix.reindex e e X))

/-- The blocked action is conjugation along the canonical blocked-configuration
equivalence.

Source: arXiv:1703.09188, line 1366. -/
theorem FiniteChainOperatorSymmetry.block_action
    (S : FiniteChainOperatorSymmetry α) (k N : ℕ)
    (X : Matrix (Fin N → Fin k → α) (Fin N → Fin k → α) ℂ) :
    (S.block k).action X =
      Matrix.reindex (Kraus.blockConfigEquiv α N k).symm
        (Kraus.blockConfigEquiv α N k).symm
        (S.action (Matrix.reindex (Kraus.blockConfigEquiv α N k)
          (Kraus.blockConfigEquiv α N k) X)) := rfl

/-- Transport a finite-chain operator symmetry along a physical alphabet relabelling. -/
def FiniteChainOperatorSymmetry.reindex
    (S : FiniteChainOperatorSymmetry β) (e : α ≃ β) :
    FiniteChainOperatorSymmetry α where
  applicable := S.applicable
  action := fun {N} X ↦
    let eN := reindexPhysicalConfigEquiv N e
    Matrix.reindex eN.symm eN.symm (S.action (Matrix.reindex eN eN X))

/-- Invariance transports along a physical alphabet relabelling. -/
theorem IsInvariantUnderSymmetry.reindex
    {S : FiniteChainOperatorSymmetry β} {U : MPTensor (β × β) (Fin D)}
    (hU : IsInvariantUnderSymmetry S U) (e : α ≃ β) :
    IsInvariantUnderSymmetry (S.reindex e) (reindexPhysical e U) := by
  intro N hN
  rw [mpo_reindexPhysical]
  simp only [FiniteChainOperatorSymmetry.reindex]
  let eN := reindexPhysicalConfigEquiv N e
  have hreindex : Matrix.reindex eN eN
      (Matrix.reindex eN.symm eN.symm (mpo U N)) = mpo U N := by
    ext σ τ
    simp [Matrix.reindex_apply]
  rw [hreindex, hU hN]

/-- Invariance transports through the canonical identity-ancilla embedding for
a coherent family of symmetries.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1364. -/
theorem IsInvariantUnderSymmetry.tensorPhysicalId
    (S : FiniteChainOperatorSymmetryFamily) {U : MPOTensor d D}
    (hU : IsInvariantUnderSymmetry (S.at d) U) (x : ℕ) :
    IsInvariantUnderSymmetry (S.at (d * x)) (tensorPhysicalId U x) := by
  intro N hN
  rw [mpo_tensorPhysicalId]
  change S.action (tensorPhysicalIdOperator (mpo U N) x) =
    tensorPhysicalIdOperator (mpo U N) x
  calc
    S.action (tensorPhysicalIdOperator (mpo U N) x) =
        tensorPhysicalIdOperator (S.action (mpo U N)) x :=
      (S.tensorPhysicalId_semiconj d x N (mpo U N)).symm
    _ = tensorPhysicalIdOperator (mpo U N) x := congrArg (fun X ↦
      tensorPhysicalIdOperator X x) (hU hN)

/-- Invariance transports through blocking, with the blocked action and its
applicable lengths pulled back along \(N\mapsto Nk\).

Source: arXiv:1703.09188, line 1366. -/
theorem IsInvariantUnderSymmetry.blockOp
    {S : FiniteChainOperatorSymmetry α} {U : MPTensor (α × α) (Fin D)}
    (hU : IsInvariantUnderSymmetry S U) (k : ℕ) :
    IsInvariantUnderSymmetry (S.block k) (U.blockOp k) := by
  intro N hN
  rw [mpo_blockOp]
  simp only [FiniteChainOperatorSymmetry.block_action]
  let e := Kraus.blockConfigEquiv α N k
  have hreindex : Matrix.reindex e e
      (Matrix.reindex e.symm e.symm (mpo U (N * k))) = mpo U (N * k) := by
    ext σ τ
    simp [Matrix.reindex_apply]
  rw [hreindex, hU hN]

/-- Two MPU tensors in canonical form are strictly equivalent when, after
explicitly identifying their physical alphabets and adjoining unused bond
directions to each up to a common bond dimension `D'`, they are joined by a
continuous path of tensors of bond dimension `D'` all of whose points generate
MPUs.

Canonical form is required of the two tensors themselves, not along the path
and not of the enlarged endpoints; see the module docstring for the convention
on bond dimensions.

Source: arXiv:1703.09188, Definition `def:strictly-equivalent-tensors`,
lines 708--714. -/
def StrictlyEquivalent [Fintype α] [Fintype β] [DecidableEq β]
    (U : MPTensor (α × α) (Fin Da)) (V : MPTensor (β × β) (Fin Db))
    (e : α ≃ β) : Prop :=
  MPTensor.IsMPUCanonicalForm U ∧
    MPTensor.IsMPUCanonicalForm V ∧
      ∃ (D' : ℕ) (ha : Da ≤ D') (hb : Db ≤ D'),
        JoinedIn {W : MPTensor (β × β) (Fin D') | IsMPU W}
          (reindexPhysical e.symm (padBond U D' ha)) (padBond V D' hb)

/-- Two tensors of one bond dimension `D` in canonical form, joined by a path of
MPU tensors of bond dimension `D`, are strictly equivalent: the case `D' = D` of
the definition, which was the former fixed-bond definition. -/
theorem StrictlyEquivalent.of_fixedBond [Fintype α] [Fintype β] [DecidableEq β]
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (β × β) (Fin D)}
    (e : α ≃ β)
    (hU : MPTensor.IsMPUCanonicalForm U)
    (hV : MPTensor.IsMPUCanonicalForm V)
    (hpath : JoinedIn {W : MPTensor (β × β) (Fin D) | IsMPU W}
      (reindexPhysical e.symm U) V) :
    StrictlyEquivalent U V e :=
  ⟨hU, hV, D, le_rfl, le_rfl, by simpa only [padBond_self] using hpath⟩

/-- Two canonical-form MPU tensors are strictly equivalent under `S` when, after
adjoining unused bond directions up to a common bond dimension, they are joined
by a continuous path of MPUs invariant under `S` at every applicable chain
length.

Lines 1340--1343 introduce this definition in full analogy with
`def:strictly-equivalent-tensors`, whose endpoints are in canonical form.
Canonical form is required of the two tensors; the physical alphabet is
identified explicitly, and bond dimensions are compared as in
`StrictlyEquivalent`. The invariance condition constrains the ring operators,
which the adjoined directions do not change at positive lengths (`mpo_padBond`);
at length zero the ring operator is the bond dimension itself.

Source: arXiv:1703.09188, Definition `def:strictly-equivalent-symmetry`,
lines 1345--1354. -/
def StrictlyEquivalentUnderSymmetry [Fintype α] [Fintype β] [DecidableEq β]
    (S : FiniteChainOperatorSymmetry β)
    (U : MPTensor (α × α) (Fin Da)) (V : MPTensor (β × β) (Fin Db))
    (e : α ≃ β) : Prop :=
  MPTensor.IsMPUCanonicalForm U ∧
    MPTensor.IsMPUCanonicalForm V ∧
      ∃ (D' : ℕ) (ha : Da ≤ D') (hb : Db ≤ D'),
        JoinedIn {W : MPTensor (β × β) (Fin D') | IsMPU W ∧ IsInvariantUnderSymmetry S W}
          (reindexPhysical e.symm (padBond U D' ha)) (padBond V D' hb)

/-- Forgetting symmetry invariance from a strict symmetry-preserving path gives
ordinary strict equivalence.

Source: arXiv:1703.09188, Definitions `def:strictly-equivalent-tensors` and
`def:strictly-equivalent-symmetry`, lines 708--714 and 1345--1354. -/
theorem StrictlyEquivalentUnderSymmetry.toStrictlyEquivalent
    [Fintype α] [Fintype β] [DecidableEq β]
    {S : FiniteChainOperatorSymmetry β}
    {U : MPTensor (α × α) (Fin Da)} {V : MPTensor (β × β) (Fin Db)}
    {e : α ≃ β} (h : StrictlyEquivalentUnderSymmetry S U V e) :
    StrictlyEquivalent U V e := by
  obtain ⟨hU, hV, D', ha, hb, hpath⟩ := h
  exact ⟨hU, hV, D', ha, hb, hpath.mono fun _ hW ↦ hW.1⟩

/-- The case `D' = D` of strict equivalence under symmetry, the former
fixed-bond definition. -/
theorem StrictlyEquivalentUnderSymmetry.of_fixedBond
    [Fintype α] [Fintype β] [DecidableEq β]
    {S : FiniteChainOperatorSymmetry β}
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (β × β) (Fin D)} (e : α ≃ β)
    (hU : MPTensor.IsMPUCanonicalForm U)
    (hV : MPTensor.IsMPUCanonicalForm V)
    (hpath : JoinedIn {W : MPTensor (β × β) (Fin D) | IsMPU W ∧ IsInvariantUnderSymmetry S W}
      (reindexPhysical e.symm U) V) :
    StrictlyEquivalentUnderSymmetry S U V e :=
  ⟨hU, hV, D, le_rfl, le_rfl, by simpa only [padBond_self] using hpath⟩

/-- Relabelling both physical alphabets transports strict equivalence under symmetry. -/
theorem StrictlyEquivalentUnderSymmetry.reindexPhysical
    {α' β' : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype α'] [Fintype β'] [DecidableEq β']
    {S : FiniteChainOperatorSymmetry β}
    {U : MPTensor (α × α) (Fin Da)} {V : MPTensor (β × β) (Fin Db)}
    {e : α ≃ β} (σ : α' ≃ α) (τ : β' ≃ β)
    (h : StrictlyEquivalentUnderSymmetry S U V e) :
    StrictlyEquivalentUnderSymmetry (S.reindex τ)
      (MPOTensor.reindexPhysical σ U) (MPOTensor.reindexPhysical τ V)
      ((σ.trans e).trans τ.symm) := by
  obtain ⟨hU, hV, D', ha, hb, ⟨γ, hγ⟩⟩ := h
  refine ⟨(MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr σ σ)).2 hU,
    (MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr τ τ)).2 hV,
    D', ha, hb, ?_⟩
  have hc : Continuous fun W : MPTensor (β × β) (Fin D') ↦ MPOTensor.reindexPhysical τ W :=
    continuous_pi fun ij ↦ continuous_apply (τ ij.1, τ ij.2)
  have hstart : MPOTensor.reindexPhysical ((σ.trans e).trans τ.symm).symm
        (padBond (MPOTensor.reindexPhysical σ U) D' ha) =
      MPOTensor.reindexPhysical τ (MPOTensor.reindexPhysical e.symm (padBond U D' ha)) := by
    funext ⟨i, j⟩
    simp [MPOTensor.reindexPhysical, padBond]
  exact ⟨(γ.map hc).cast hstart rfl, fun t ↦ ⟨(hγ t).1.reindexPhysical τ, (hγ t).2.reindex τ⟩⟩

/-- Physical-alphabet equivalence between `k`-site blocks after adjoining identity ancillas
satisfying `pa * da = pb * db`. -/
def blockedAncillaEquiv (k : ℕ) {da db pa pb : ℕ}
    (hphys : pa * da = pb * db) :
    (Fin k → Fin (da * pa)) ≃ (Fin k → Fin (db * pb)) :=
  Equiv.arrowCongr (Equiv.refl (Fin k))
    (finCongr (by rw [Nat.mul_comm da pa, Nat.mul_comm db pb, hphys]))

/-- Two MPU tensors are equivalent when positive coprime ancilla sizes \(p_a\)
and \(p_b\) make their enlarged physical dimensions equal and, after attaching
those ancillas, a common positive blocking length makes the resulting tensors
strictly equivalent (bond dimensions compared as `StrictlyEquivalent`
prescribes).

Ancillas are attached before blocking. The physical-size condition is the source
equation \(p_a d_a = p_b d_b\); it supplies the explicit reindexing witness
needed by `StrictlyEquivalent` after blocking. As in the source, canonical form
of the blocked tensors with ancilla is a condition imposed by
`StrictlyEquivalent`, not a claim.

Source: arXiv:1703.09188, Definition `def:equivalent-tensors`, lines 716--724. -/
def Equivalent (U : MPOTensor da Da) (V : MPOTensor db Db) : Prop :=
  IsMPU U ∧ IsMPU V ∧
    ∃ k pa pb : ℕ,
      0 < k ∧ 0 < pa ∧ 0 < pb ∧ Nat.Coprime pa pb ∧
        ∃ hphys : pa * da = pb * db,
          StrictlyEquivalent
            ((tensorPhysicalId U pa).blockOp k)
            ((tensorPhysicalId V pb).blockOp k)
            (blockedAncillaEquiv k hphys)

/-- The case `D' = D` of equivalence: blocked tensors with ancilla of one bond
dimension `D` in canonical form, joined by a path of MPU tensors of bond
dimension `D`. -/
theorem Equivalent.of_fixedBond {U : MPOTensor da D} {V : MPOTensor db D}
    (hU : IsMPU U) (hV : IsMPU V) {k pa pb : ℕ}
    (hk : 0 < k) (hpa : 0 < pa) (hpb : 0 < pb) (hcoprime : Nat.Coprime pa pb)
    (hphys : pa * da = pb * db)
    (hUcf : MPTensor.IsMPUCanonicalForm ((tensorPhysicalId U pa).blockOp k))
    (hVcf : MPTensor.IsMPUCanonicalForm ((tensorPhysicalId V pb).blockOp k))
    (hpath : JoinedIn {W : MPTensor ((Fin k → Fin (db * pb)) × (Fin k → Fin (db * pb))) (Fin D) |
        IsMPU W}
      (reindexPhysical (blockedAncillaEquiv k hphys).symm
        ((tensorPhysicalId U pa).blockOp k))
      ((tensorPhysicalId V pb).blockOp k)) :
    Equivalent U V :=
  ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hcoprime, hphys,
    StrictlyEquivalent.of_fixedBond _ hUcf hVcf hpath⟩

/-- Two MPU tensors are equivalent under a coherent symmetry family when, after
adjoining positive coprime identity ancillas and then applying a common positive
blocking length, they are strictly equivalent under the canonically blocked
enlarged-dimension symmetry (bond dimensions compared as
`StrictlyEquivalentUnderSymmetry` prescribes).

The order is ancilla attachment followed by blocking. The component at the full
enlarged physical dimension is supplied by the coherent family; it is not an
extension chosen from the original-dimension action. The blocked applicable
lengths are exactly \(\{N\mid Nk\in A\}\).

**Scope restriction (arXiv:1703.09188, lines 1356--1366):** the symmetry is
supplied as a family indexed by physical dimension that semiconjugates every
canonical identity-ancilla embedding. The standard-form path criterion belongs
to a separate result. See `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex`.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
def EquivalentUnderSymmetry (S : FiniteChainOperatorSymmetryFamily)
    (U : MPOTensor da Da) (V : MPOTensor db Db) : Prop :=
  IsMPU U ∧ IsMPU V ∧
    ∃ k pa pb : ℕ,
      0 < k ∧ 0 < pa ∧ 0 < pb ∧ Nat.Coprime pa pb ∧
        ∃ hphys : pa * da = pb * db,
          StrictlyEquivalentUnderSymmetry
            ((S.at (db * pb)).block k)
            ((tensorPhysicalId U pa).blockOp k)
            ((tensorPhysicalId V pb).blockOp k)
            (blockedAncillaEquiv k hphys)

/-- The case `D' = D` of equivalence under a coherent symmetry family. -/
theorem EquivalentUnderSymmetry.of_fixedBond {S : FiniteChainOperatorSymmetryFamily}
    {U : MPOTensor da D} {V : MPOTensor db D}
    (hU : IsMPU U) (hV : IsMPU V) {k pa pb : ℕ}
    (hk : 0 < k) (hpa : 0 < pa) (hpb : 0 < pb) (hcoprime : Nat.Coprime pa pb)
    (hphys : pa * da = pb * db)
    (hUcf : MPTensor.IsMPUCanonicalForm ((tensorPhysicalId U pa).blockOp k))
    (hVcf : MPTensor.IsMPUCanonicalForm ((tensorPhysicalId V pb).blockOp k))
    (hpath : JoinedIn {W : MPTensor ((Fin k → Fin (db * pb)) × (Fin k → Fin (db * pb))) (Fin D) |
        IsMPU W ∧ IsInvariantUnderSymmetry ((S.at (db * pb)).block k) W}
      (reindexPhysical (blockedAncillaEquiv k hphys).symm
        ((tensorPhysicalId U pa).blockOp k))
      ((tensorPhysicalId V pb).blockOp k)) :
    EquivalentUnderSymmetry S U V :=
  ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hcoprime, hphys,
    StrictlyEquivalentUnderSymmetry.of_fixedBond _ hUcf hVcf hpath⟩

/-- Forgetting the symmetry from stabilized symmetry-preserving equivalence gives
ordinary stabilized equivalence.

Source: arXiv:1703.09188, Definitions `def:equivalent-tensors` and
`def:equivalent-symmetry`, lines 716--724 and 1356--1366. -/
theorem EquivalentUnderSymmetry.toEquivalent
    {S : FiniteChainOperatorSymmetryFamily}
    {U : MPOTensor da Da} {V : MPOTensor db Db}
    (h : EquivalentUnderSymmetry S U V) : Equivalent U V := by
  rcases h with ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hcoprime, hphys, hstrict⟩
  exact ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hcoprime, hphys,
    hstrict.toStrictlyEquivalent⟩

end MPOTensor
