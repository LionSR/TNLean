/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Equivalence.Equivalence
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalBlockingParity
import TNLean.MPS.MPU.Symmetry.Phases.TimeReversalSignInvariance
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.Symmetry.TimeReversal.CanonicalTwistedTransfer
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# The time-reversal signs are invariants of strict equivalence

Two time-reversal-invariant MPUs in standard form that are strictly equivalent under time
reversal have the same signs `σ⁽¹⁾` and `σ⁽²⁾`. This is the first sentence of the corollary
following Proposition `prop:sigma1-and-sigma2-equal` of arXiv:1703.09188 (lines 1735--1743).

The tensors are read as in `PropChiral` and in `TimeReversalBlockingParity.lean`: `σ⁽¹⁾` is the
sign of a standard form of the two-site block `𝒰₂`, and `σ⁽²⁾` that of a standard form of the
two-site block of `𝒰₂`'s blocking by two sites of the original chain, i.e. of the blocking of
`𝒰` by two. Time reversal is self-adjointness of the operators of `𝒰` on rings whose length is
a multiple of four, which are the rings of an even number of standard-form sites
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). The symmetry of strict equivalence is
any finite-chain symmetry that imposes this, such as `daggerSymmetry`.

The second sentence of the corollary, for equivalence after blocking and identity ancillas, is
`EquivalentUnderSymmetry.timeReversalSign_eq` in `TimeReversalEquivalence.lean`.

## Main results

* `MPOTensor.IsMPU.intrinsicTimeReversalSign_eq_one_or_neg_one`: for every MPU whose operators
  are self-adjoint on rings of even length, the intrinsic trace sign is `±1`. No simplicity or
  canonical form is assumed.
* `MPOTensor.intrinsicTimeReversalSign_eq_of_joinedIn`: the intrinsic sign is constant along a
  path of such MPUs.
* `MPOTensor.StrictlyEquivalentUnderSymmetry.intrinsicTimeReversalSign_eq`: strict equivalence
  fixes both intrinsic signs, between tensors of equal physical dimension.
* `MPOTensor.StrictlyEquivalentUnderSymmetry.timeReversalSign_eq`: the corollary for strict
  equivalence, for the gates of supplied standard forms.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {α β : Type*} {D : ℕ}

/-- Self-adjointness of the periodic operators at every positive length divisible by `k`
passes to the blocking by `k` sites.

Source: arXiv:1703.09188, physical blocking, lines 297--304. -/
theorem mpo_blockOp_selfAdjoint {X : MPTensor (α × α) (Fin D)} {k N : ℕ}
    (h : mpo X (N * k) = (mpo X (N * k))ᴴ) :
    mpo (X.blockOp k) N = (mpo (X.blockOp k) N)ᴴ := by
  rw [mpo_blockOp, Matrix.conjTranspose_reindex, ← h]

/-- **The intrinsic time-reversal sign is `±1`.** For every MPU of positive dimensions whose
periodic operators are self-adjoint on every ring of even length, the normalized trace of the
exchange of two sites against the operator on a ring of two sites is `1` or `-1`. No
simplicity, canonical form or standard form is assumed.

The proof writes the blocked traces of a canonical representative as `η^k C` with `η = ±1`;
at the even blocking length `2 D⁴` the tensor is simple and its trace is a standard-form sign,
hence `C = ±1`.

Source: arXiv:1703.09188, `UUdaggertrick-2` and Proposition `prop:sigma-well-defined`,
lines 1585--1631, with `prop:sigma1-and-sigma2-equal`, lines 1643--1733. -/
theorem IsMPU.intrinsicTimeReversalSign_eq_one_or_neg_one
    [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    {X : MPTensor (α × α) (Fin D)} (hX : IsMPU X)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo X N = (mpo X N)ᴴ) :
    intrinsicTimeReversalSign X = 1 ∨ intrinsicTimeReversalSign X = -1 := by
  obtain ⟨E, _, R, hR, _, hMpo⟩ := hX.exists_reduced_cfii_representative
  have hEq : ∀ N : ℕ, 0 < N → mpo X N = mpo R N := fun N hN ↦ (hMpo N hN).symm
  have hTRR : ∀ N : ℕ, 1 < N → Even N → mpo R N = (mpo R N)ᴴ := by
    intro N hN heven
    rw [← hEq N (by omega)]
    exact hTR N hN heven
  obtain ⟨η, C, hη, hfirst, hblock⟩ := hR.exists_intrinsic_blocking_phase_formula hTRR
  -- The blocking by `D⁴` sites is simple, so the trace at blocking `2 D⁴` is a sign.
  have hk : 0 < D ^ 4 := pow_pos (NeZero.pos D) 4
  have hS : IsMPUSimple (X.blockOp (D ^ 4)) := hX.blockOp_pow_four_isMPUSimple
  have hTRb : ∀ N : ℕ, 1 < N → Even N →
      mpo ((X.blockOp (D ^ 4)).blockOp 2) N =
        (mpo ((X.blockOp (D ^ 4)).blockOp 2) N)ᴴ := by
    intro N hN _
    refine mpo_blockOp_selfAdjoint (mpo_blockOp_selfAdjoint (hTR _ ?_ ?_))
    · nlinarith
    · exact ⟨N * D ^ 4, by ring⟩
  have hsign := hS.intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one hTRb
  rw [← intrinsicTimeReversalSign_reindexPhysical (twoSiteDirectBlockEquiv α (D ^ 4)),
    reindexPhysical_blockOp_two_blockOp_two_mul,
    intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq hEq _ (by omega),
    hblock _ (by omega), pow_mul] at hsign
  have hη2 : η ^ 2 = 1 := by rcases hη with h | h <;> simp [h]
  rw [hη2, one_pow, one_mul] at hsign
  rw [intrinsicTimeReversalSign_eq_of_mpo_two_eq (hEq 2 (by omega)), hfirst]
  rcases hη with h | h <;> rcases hsign with h' | h' <;> simp [h, h']

/-- **Constancy of the intrinsic sign along a path.** Along a path of MPUs whose periodic
operators are self-adjoint on every ring of even length, the intrinsic time-reversal sign is
constant. The path tensors need not be simple or canonical.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines 1616--1631. -/
theorem intrinsicTimeReversalSign_eq_of_joinedIn
    [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    {s : Set (MPTensor (α × α) (Fin D))}
    (hs : ∀ W ∈ s, IsMPU W ∧ ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ)
    {X Y : MPTensor (α × α) (Fin D)} (h : JoinedIn s X Y) :
    intrinsicTimeReversalSign X = intrinsicTimeReversalSign Y := by
  have hmem := h.somePath_mem
  have hcont : Continuous fun t ↦ intrinsicTimeReversalSign (h.somePath t) :=
    continuous_intrinsicTimeReversalSign.comp h.somePath.continuous
  have hsq : Set.EqOn ((fun t ↦ intrinsicTimeReversalSign (h.somePath t)) ^ 2) 1
      Set.univ := by
    intro t _
    obtain ⟨hW, hTR⟩ := hs _ (hmem t)
    rcases hW.intrinsicTimeReversalSign_eq_one_or_neg_one hTR with h' | h' <;>
      simp [h']
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hcont.continuousOn hsq with h' | h'
  · simpa using (h' (Set.mem_univ 0)).trans (h' (Set.mem_univ 1)).symm
  · simpa using (h' (Set.mem_univ 0)).trans (h' (Set.mem_univ 1)).symm

/-- **Strict equivalence under time reversal fixes both intrinsic signs.** If `U` and `V` are
strictly equivalent under a symmetry that imposes self-adjointness on every ring whose length is a
positive multiple of four, the intrinsic signs of their two-site blocks agree, and so do those of
the two-site blocks of their blockings by two. The physical alphabets are equivalent but need not be
equal by definition.

Source: arXiv:1703.09188, corollary after Proposition `prop:sigma1-and-sigma2-equal`, lines
1735--1740, with Definition `def:strictly-equivalent-symmetry`, lines 1345--1354. -/
theorem StrictlyEquivalentUnderSymmetry.intrinsicTimeReversalSign_eq
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β]
    {Da Db : ℕ} [NeZero Da] {S : FiniteChainOperatorSymmetry β}
    (hS : ∀ N : ℕ, 0 < N → 4 ∣ N → N ∈ S.applicable ∧
      ∀ X : Matrix (Fin N → β) (Fin N → β) ℂ, S.action X = X → X = Xᴴ)
    {U : MPTensor (α × α) (Fin Da)} {V : MPTensor (β × β) (Fin Db)} {e : α ≃ β}
    (h : StrictlyEquivalentUnderSymmetry S U V e) :
    intrinsicTimeReversalSign (U.blockOp 2) =
        intrinsicTimeReversalSign (V.blockOp 2) ∧
      intrinsicTimeReversalSign ((U.blockOp 2).blockOp 2) =
        intrinsicTimeReversalSign ((V.blockOp 2).blockOp 2) := by
  obtain ⟨-, -, D', ha, hb, hpath⟩ := h
  have : NeZero D' := ⟨by have := NeZero.pos Da; omega⟩
  set s := {W : MPTensor (β × β) (Fin D') | IsMPU W ∧ IsInvariantUnderSymmetry S W}
  have hTRs : ∀ W ∈ s, ∀ N : ℕ, 0 < N → 4 ∣ N → mpo W N = (mpo W N)ᴴ := by
    intro W hW N hN h4
    obtain ⟨happ, hsa⟩ := hS N hN h4
    exact hsa _ (hW.2 happ)
  have hpadA : ∀ {E : ℕ} (W : MPTensor (α × α) (Fin E)) (hE : E ≤ D') (N : ℕ), 0 < N →
      mpo (padBond W D' hE) N = mpo W N := by
    intro E W hE N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact mpo_padBond W hE N
  have hpadB : ∀ {E : ℕ} (W : MPTensor (β × β) (Fin E)) (hE : E ≤ D') (N : ℕ), 0 < N →
      mpo (padBond W D' hE) N = mpo W N := by
    intro E W hE N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact mpo_padBond W hE N
  let e₂ : (Fin 2 → β) ≃ (Fin 2 → α) := Equiv.arrowCongr (Equiv.refl (Fin 2)) e.symm
  let e₄ : (Fin 2 → Fin 2 → β) ≃ (Fin 2 → Fin 2 → α) :=
    Equiv.arrowCongr (Equiv.refl (Fin 2)) e₂
  have hbt_reindex : ∀ {E : ℕ} (W : MPTensor (α × α) (Fin E)),
      (MPOTensor.reindexPhysical e.symm W).blockOp 2 =
        MPOTensor.reindexPhysical e₂ (W.blockOp 2) := fun W ↦ by
    funext ⟨I, J⟩
    simp [MPOTensor.reindexPhysical, e₂]
  have hbt2_reindex : ∀ {E : ℕ} (W : MPTensor (α × α) (Fin E)),
      ((MPOTensor.reindexPhysical e.symm W).blockOp 2).blockOp 2 =
        MPOTensor.reindexPhysical e₄ ((W.blockOp 2).blockOp 2) := fun W ↦ by
    funext ⟨I, J⟩
    simp [MPOTensor.reindexPhysical, e₄, e₂]
  constructor
  · have hj :=
      hpath.map (MPTensor.continuous_blockOp (α := β) (α' := β) (β := Fin D') 2).continuousOn
    have hconst := intrinsicTimeReversalSign_eq_of_joinedIn ?_ hj
    · rw [hbt_reindex, intrinsicTimeReversalSign_reindexPhysical] at hconst
      rw [← intrinsicTimeReversalSign_eq_of_mpo_two_eq
          (mpo_blockOp_eq_of_mpo_eq (hpadA U ha) 2 (by norm_num) 2 (by norm_num)), hconst,
        intrinsicTimeReversalSign_eq_of_mpo_two_eq
          (mpo_blockOp_eq_of_mpo_eq (hpadB V hb) 2 (by norm_num) 2 (by norm_num))]
    · rintro _ ⟨W, hW, rfl⟩
      refine ⟨hW.1.blockOp 2 (by norm_num),
        fun N hN heven ↦ mpo_blockOp_selfAdjoint (hTRs W hW _ ?_ ?_)⟩
      · omega
      · obtain ⟨m, rfl⟩ := heven
        exact ⟨m, by ring⟩
  · have hj := hpath.map
      ((MPTensor.continuous_blockOp (α := Fin 2 → β) (α' := Fin 2 → β) (β := Fin D') 2).comp
        (MPTensor.continuous_blockOp (α := β) (α' := β) (β := Fin D') 2)).continuousOn
    have hconst := intrinsicTimeReversalSign_eq_of_joinedIn ?_ hj
    · simp only [Function.comp_apply] at hconst
      rw [hbt2_reindex, intrinsicTimeReversalSign_reindexPhysical] at hconst
      have hpad₂A : ∀ N : ℕ, 0 < N →
          mpo ((padBond U D' ha).blockOp 2) N = mpo (U.blockOp 2) N :=
        fun N hN ↦ mpo_blockOp_eq_of_mpo_eq (hpadA U ha) 2 (by norm_num) N hN
      have hpad₂B : ∀ N : ℕ, 0 < N →
          mpo ((padBond V D' hb).blockOp 2) N = mpo (V.blockOp 2) N :=
        fun N hN ↦ mpo_blockOp_eq_of_mpo_eq (hpadB V hb) 2 (by norm_num) N hN
      rw [← intrinsicTimeReversalSign_eq_of_mpo_two_eq
          (mpo_blockOp_eq_of_mpo_eq hpad₂A 2 (by norm_num) 2 (by norm_num))]
      exact hconst.trans (intrinsicTimeReversalSign_eq_of_mpo_two_eq
        (mpo_blockOp_eq_of_mpo_eq hpad₂B 2 (by norm_num) 2 (by norm_num)))
    · rintro _ ⟨W, hW, rfl⟩
      refine ⟨(hW.1.blockOp 2 (by norm_num)).blockOp 2 (by norm_num),
        fun N hN heven ↦ mpo_blockOp_selfAdjoint (mpo_blockOp_selfAdjoint (hTRs W hW _ ?_ ?_))⟩
      · omega
      · exact ⟨N, by ring⟩

/-- **The time-reversal signs are invariants of strict equivalence.** Let `𝒰₁ = V₁` and
`𝒰₂ = V₂` be MPUs in standard form, with standard-form gates `u₁, v₁` and `u₂, v₂` of their
two-site blocks and `a₁, b₁` and `a₂, b₂` of the two-site blocks of their blockings by two
sites, so that `σ⁽¹⁾(𝒰ᵢ) = s(uᵢ, vᵢ)` and `σ⁽²⁾(𝒰ᵢ) = s(aᵢ, bᵢ)`. If `𝒰₁` and `𝒰₂` are
strictly equivalent under a symmetry `S` that imposes time reversal, then
`σ⁽¹⁾(𝒰₁) = σ⁽¹⁾(𝒰₂)` and `σ⁽²⁾(𝒰₁) = σ⁽²⁾(𝒰₂)`.

The hypothesis `hS` says that `S` acts on rings whose length is a positive multiple of four and
that its invariant operators there are self-adjoint: the time reversal of `PropChiral` on rings of
an even number of standard-form sites (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`).
`daggerSymmetry` satisfies it. The connecting path consists of MPUs that need not be simple or
canonical, as in Definition `def:strictly-equivalent-symmetry`.

Source: arXiv:1703.09188, corollary after Proposition `prop:sigma1-and-sigma2-equal`,
lines 1735--1740 (first sentence), with Definition `def:strictly-equivalent-symmetry`,
lines 1345--1354. -/
theorem StrictlyEquivalentUnderSymmetry.timeReversalSign_eq
    [Fintype α] [DecidableEq α] {D₁ D₂ ℓ₁ r₁ ℓ₂ r₂ ℓ₁' r₁' ℓ₂' r₂' : ℕ}
    {S : FiniteChainOperatorSymmetry α}
    (hS : ∀ N : ℕ, 0 < N → 4 ∣ N → N ∈ S.applicable ∧
      ∀ X : Matrix (Fin N → α) (Fin N → α) ℂ, S.action X = X → X = Xᴴ)
    {V₁ : MPTensor (α × α) (Fin D₁)} {V₂ : MPTensor (α × α) (Fin D₂)}
    (h : StrictlyEquivalentUnderSymmetry S V₁ V₂ (Equiv.refl _))
    {u₁ : Matrix (Fin ℓ₁ × Fin r₁) (α × α) ℂ} {v₁ : Matrix (α × α) (Fin r₁ × Fin ℓ₁) ℂ}
    {u₂ : Matrix (Fin ℓ₂ × Fin r₂) (α × α) ℂ} {v₂ : Matrix (α × α) (Fin r₂ × Fin ℓ₂) ℂ}
    (S₁ : TwoSiteStandardFormData (V₁.blockOp 2) u₁ v₁)
    (S₂ : TwoSiteStandardFormData (V₂.blockOp 2) u₂ v₂)
    {a₁ : Matrix (Fin ℓ₁' × Fin r₁') ((Fin 2 → α) × (Fin 2 → α)) ℂ}
    {b₁ : Matrix ((Fin 2 → α) × (Fin 2 → α)) (Fin r₁' × Fin ℓ₁') ℂ}
    {a₂ : Matrix (Fin ℓ₂' × Fin r₂') ((Fin 2 → α) × (Fin 2 → α)) ℂ}
    {b₂ : Matrix ((Fin 2 → α) × (Fin 2 → α)) (Fin r₂' × Fin ℓ₂') ℂ}
    (T₁ : TwoSiteStandardFormData ((V₁.blockOp 2).blockOp 2) a₁ b₁)
    (T₂ : TwoSiteStandardFormData ((V₂.blockOp 2).blockOp 2) a₂ b₂) :
    timeReversalSign u₁ v₁ = timeReversalSign u₂ v₂ ∧
      timeReversalSign a₁ b₁ = timeReversalSign a₂ b₂ := by
  have : Nonempty α := S₁.phys_nonempty
  have : NeZero D₁ := ⟨S₁.bond_pos.ne'⟩
  obtain ⟨h₁, h₂⟩ := h.intrinsicTimeReversalSign_eq hS
  exact ⟨by rw [S₁.timeReversalSign_eq_intrinsic, S₂.timeReversalSign_eq_intrinsic, h₁],
    by rw [T₁.timeReversalSign_eq_intrinsic, T₂.timeReversalSign_eq_intrinsic, h₂]⟩

end MPOTensor
