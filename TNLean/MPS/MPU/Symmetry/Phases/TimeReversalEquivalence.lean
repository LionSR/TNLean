/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Equivalence.Equivalence
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
import TNLean.MPS.MPU.Symmetry.Phases.TimeReversalStrictEquivalence
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignTensorProduct
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalBlockingParity

/-!
# The second time-reversal sign is an invariant of equivalence

Two time-reversal-invariant MPUs in standard form that are equivalent under time reversal, after
blocking and adjoining identity ancillas, have the same sign `σ⁽²⁾`. This is the second sentence
of the corollary following Proposition `prop:sigma1-and-sigma2-equal` of arXiv:1703.09188
(lines 1735--1743).

Time reversal is the family `timeReversalSymmetryFamily`: the adjoint, on rings whose length is a
positive multiple of four, at every physical dimension. These are the rings of an even number of
standard-form sites, as in `PropChiral` (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). The
adjoint is defined on the whole operator algebra at every physical dimension, and it commutes with
adjoining an identity ancilla, `(X ⊗ I)† = X† ⊗ I`. So the coherence law that
`EquivalentUnderSymmetry` requires of a symmetry family is a theorem here, not a hypothesis, and
the scope restriction of `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex` is discharged for this
family: equivalence under it is Definition `def:equivalent-symmetry` (lines 1356--1366) for time
reversal.

The proof compares intrinsic traces. Strict equivalence of the blocked ancilla tensors fixes the
second sign of the `k`-site blocking. An identity ancilla does not change any sign
(`intrinsicTimeReversalSign_blockOp_tensorPhysicalId`), and by the blocking parity of the sign
the second sign of the `k`-site blocking is that of the original MPU.

## Main results

* `MPOTensor.timeReversalSymmetryFamily`: time reversal as a coherent symmetry family.
* `MPOTensor.timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent`: the corollary for
  equivalence, with the ancilla dimensions of the source definition, not necessarily coprime.
* `MPOTensor.EquivalentUnderSymmetry.timeReversalSign_eq`: the coprime special case.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

/-- Adjoining an identity ancilla commutes with the adjoint, `(X ⊗ I)† = X† ⊗ I`.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366, for time
reversal, lines 965--973. -/
theorem conjTranspose_tensorPhysicalIdOperator {N : ℕ}
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (x : ℕ) :
    (tensorPhysicalIdOperator X x)ᴴ = tensorPhysicalIdOperator Xᴴ x := by
  rw [tensorPhysicalIdOperator, tensorPhysicalIdOperator, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- **Time reversal as a coherent symmetry family.** At every physical dimension the action is the
adjoint of the operator, on rings whose length is a positive multiple of four: the rings of an
even number of standard-form sites, on which `PropChiral` imposes time reversal. The adjoint
commutes with adjoining an identity ancilla, so the coherence law holds as a theorem, and
equivalence under this family is Definition `def:equivalent-symmetry` for time reversal.

Source: arXiv:1703.09188, time reversal, lines 965--973, with `PropChiral`, lines 1201--1252, and
Definition `def:equivalent-symmetry`, lines 1356--1366. -/
def timeReversalSymmetryFamily : FiniteChainOperatorSymmetryFamily where
  applicable := {N | 0 < N ∧ 4 ∣ N}
  action := fun X ↦ Xᴴ
  tensorPhysicalId_semiconj _ x _ := fun X ↦ (conjTranspose_tensorPhysicalIdOperator X x).symm

/-- The blocked components of the time-reversal family impose self-adjointness on every ring whose
length is a positive multiple of four.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem timeReversalSymmetryFamily_block_selfAdjoint (m k : ℕ) (hk : 0 < k) (N : ℕ) (hN : 0 < N)
    (h4 : 4 ∣ N) :
    N ∈ ((timeReversalSymmetryFamily.at m).block k).applicable ∧
      ∀ X : Matrix (Fin N → Fin k → Fin m) (Fin N → Fin k → Fin m) ℂ,
        ((timeReversalSymmetryFamily.at m).block k).action X = X → X = Xᴴ := by
  refine ⟨⟨Nat.mul_pos hN hk, Dvd.dvd.mul_right h4 k⟩, fun X hX ↦ ?_⟩
  rw [FiniteChainOperatorSymmetry.block_action] at hX
  change Matrix.reindex _ _ (Matrix.reindex _ _ X)ᴴ = X at hX
  rw [Matrix.conjTranspose_reindex] at hX
  simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, Matrix.submatrix_id_id] at hX
  exact hX.symm

/-- Under time reversal, the intrinsic sign of the blocking by `4 k` sites is that of the blocking
by four sites: the even case of the blocking parity, for the two-site block.

Source: arXiv:1703.09188, Proposition `prop:sigma1-and-sigma2-equal`, lines 1643--1655. -/
theorem IsMPU.intrinsicTimeReversalSign_blockOp_four_mul
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    {V : MPTensor (α × α) (Fin D)} (hV : IsMPU V)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ)
    (k : ℕ) (hk : 0 < k) :
    intrinsicTimeReversalSign (V.blockOp (2 * (2 * k))) =
      intrinsicTimeReversalSign (V.blockOp (2 * 2)) := by
  have hblock : ∀ n : ℕ, intrinsicTimeReversalSign ((V.blockOp 2).blockOp n) =
      intrinsicTimeReversalSign (V.blockOp (2 * n)) := fun n ↦ by
    rw [← reindexPhysical_nestedBlockEquiv_blockOp_blockOp V (rfl : 2 * n = 2 * n),
      intrinsicTimeReversalSign_reindexPhysical]
  have hV₂ : IsMPU (V.blockOp 2) := hV.blockOp 2 (by norm_num)
  have heven := (hV₂.intrinsic_blocking_trace_parity hTR (2 * k)
    (by omega)).2 (even_two_mul k)
  rw [← hblock, ← hblock, heven]

/-- The second sign of the `k`-site blocking of `V` with an identity ancilla is the intrinsic sign
of the blocking of `V` by `4 k` sites.

Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
private theorem intrinsicTimeReversalSign_blockOp_two_blockOp_ancilla {D : ℕ}
    (V : MPOTensor d D) {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    intrinsicTimeReversalSign ((((tensorPhysicalId V p).blockOp k).blockOp 2).blockOp 2) =
      intrinsicTimeReversalSign (V.blockOp (2 * (2 * k))) := by
  have hmul : 2 * (2 * k) = k * (2 * 2) := by ring
  rw [← intrinsicTimeReversalSign_reindexPhysical (twoSiteDirectBlockEquiv _ 2),
    reindexPhysical_blockOp_two_blockOp_two_mul,
    ← intrinsicTimeReversalSign_reindexPhysical
      (MPSTensor.nestedBlockEquiv (Fin (d * p)) hmul),
    reindexPhysical_nestedBlockEquiv_blockOp_blockOp,
    intrinsicTimeReversalSign_blockOp_tensorPhysicalId V hp (by positivity)]

/-- **The second time-reversal sign is an invariant of equivalence.** Let `𝒰₁ = V₁` and
`𝒰₂ = V₂` be time-reversal-invariant MPUs, with standard-form gates `a₁, b₁` and `a₂, b₂` of the
two-site blocks of their blockings by two sites, so that `σ⁽²⁾(𝒰ᵢ) = s(aᵢ, bᵢ)`. Suppose that
for some `k > 0` and ancilla dimensions `pa, pb > 0` the tensors `(𝒰₁^{(pa)})_k` and
`(𝒰₂^{(pb)})_k`, obtained by adjoining identity ancillas and blocking `k` sites, are strictly
equivalent under time reversal. Then `σ⁽²⁾(𝒰₁) = σ⁽²⁾(𝒰₂)`. The physical dimensions of `𝒰₁` and
`𝒰₂` need not agree.

The hypothesis is the condition of Definition `def:equivalent-symmetry` for time reversal, with
the action `timeReversalSymmetryFamily` at the enlarged dimension. As in the source, no
coprimality of `pa` and `pb` is assumed. The hypotheses `hTR₁`, `hTR₂` are the time-reversal
invariance of `PropChiral`.

Source: arXiv:1703.09188, corollary after Proposition `prop:sigma1-and-sigma2-equal`, lines
1740--1743 (second sentence), with Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent
    {da db Da Db ℓ₁ r₁ ℓ₂ r₂ : ℕ}
    {V₁ : MPOTensor da Da} {V₂ : MPOTensor db Db}
    (hV₁ : IsMPU V₁) (hV₂ : IsMPU V₂) {k pa pb : ℕ} (hk : 0 < k) (hpa : 0 < pa) (hpb : 0 < pb)
    {e : (Fin k → Fin (da * pa)) ≃ (Fin k → Fin (db * pb))}
    (hstrict : StrictlyEquivalentUnderSymmetry ((timeReversalSymmetryFamily.at (db * pb)).block k)
      ((tensorPhysicalId V₁ pa).blockOp k)
      ((tensorPhysicalId V₂ pb).blockOp k) e)
    (hTR₁ : ∀ N : ℕ, 1 < N → Even N →
      mpo (V₁.blockOp 2) N = (mpo (V₁.blockOp 2) N)ᴴ)
    (hTR₂ : ∀ N : ℕ, 1 < N → Even N →
      mpo (V₂.blockOp 2) N = (mpo (V₂.blockOp 2) N)ᴴ)
    {a₁ : Matrix (Fin ℓ₁ × Fin r₁) ((Fin 2 → Fin da) × (Fin 2 → Fin da)) ℂ}
    {b₁ : Matrix ((Fin 2 → Fin da) × (Fin 2 → Fin da)) (Fin r₁ × Fin ℓ₁) ℂ}
    {a₂ : Matrix (Fin ℓ₂ × Fin r₂) ((Fin 2 → Fin db) × (Fin 2 → Fin db)) ℂ}
    {b₂ : Matrix ((Fin 2 → Fin db) × (Fin 2 → Fin db)) (Fin r₂ × Fin ℓ₂) ℂ}
    (T₁ : TwoSiteStandardFormData ((V₁.blockOp 2).blockOp 2) a₁ b₁)
    (T₂ : TwoSiteStandardFormData ((V₂.blockOp 2).blockOp 2) a₂ b₂) :
    timeReversalSign a₁ b₁ = timeReversalSign a₂ b₂ := by
  have hd : ∀ {m : ℕ}, Nonempty (Fin 2 → Fin m) → Nonempty (Fin m) := fun hm ↦
    ⟨Classical.choice hm 0⟩
  have : Nonempty (Fin da) := hd T₁.phys_nonempty
  have : Nonempty (Fin db) := hd T₂.phys_nonempty
  have : Nonempty (Fin (db * pb)) :=
    ⟨⟨0, Nat.mul_pos (by simpa using Fintype.card_pos_iff.mpr this) hpb⟩⟩
  have : NeZero Da := ⟨T₁.bond_pos.ne'⟩
  have : NeZero Db := ⟨T₂.bond_pos.ne'⟩
  have hcore :=
    (hstrict.intrinsicTimeReversalSign_eq
      (timeReversalSymmetryFamily_block_selfAdjoint (db * pb) k hk)).2
  rw [intrinsicTimeReversalSign_blockOp_two_blockOp_ancilla V₁ hpa hk,
    intrinsicTimeReversalSign_blockOp_two_blockOp_ancilla V₂ hpb hk,
    hV₁.intrinsicTimeReversalSign_blockOp_four_mul hTR₁ k hk,
    hV₂.intrinsicTimeReversalSign_blockOp_four_mul hTR₂ k hk] at hcore
  rw [T₁.timeReversalSign_eq_intrinsic, T₂.timeReversalSign_eq_intrinsic,
    ← intrinsicTimeReversalSign_reindexPhysical (twoSiteDirectBlockEquiv (Fin da) 2),
    reindexPhysical_blockOp_two_blockOp_two_mul,
    ← intrinsicTimeReversalSign_reindexPhysical (twoSiteDirectBlockEquiv (Fin db) 2),
    reindexPhysical_blockOp_two_blockOp_two_mul]
  exact hcore

/-- The second time-reversal sign is an invariant of coherent-family equivalence under time
reversal, the special case of `timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent` with
coprime ancilla dimensions.

Source: arXiv:1703.09188, corollary after Proposition `prop:sigma1-and-sigma2-equal`, lines
1740--1743, with Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem EquivalentUnderSymmetry.timeReversalSign_eq
    {da db Da Db ℓ₁ r₁ ℓ₂ r₂ : ℕ}
    {V₁ : MPOTensor da Da} {V₂ : MPOTensor db Db}
    (h : EquivalentUnderSymmetry timeReversalSymmetryFamily V₁ V₂)
    (hTR₁ : ∀ N : ℕ, 1 < N → Even N →
      mpo (V₁.blockOp 2) N = (mpo (V₁.blockOp 2) N)ᴴ)
    (hTR₂ : ∀ N : ℕ, 1 < N → Even N →
      mpo (V₂.blockOp 2) N = (mpo (V₂.blockOp 2) N)ᴴ)
    {a₁ : Matrix (Fin ℓ₁ × Fin r₁) ((Fin 2 → Fin da) × (Fin 2 → Fin da)) ℂ}
    {b₁ : Matrix ((Fin 2 → Fin da) × (Fin 2 → Fin da)) (Fin r₁ × Fin ℓ₁) ℂ}
    {a₂ : Matrix (Fin ℓ₂ × Fin r₂) ((Fin 2 → Fin db) × (Fin 2 → Fin db)) ℂ}
    {b₂ : Matrix ((Fin 2 → Fin db) × (Fin 2 → Fin db)) (Fin r₂ × Fin ℓ₂) ℂ}
    (T₁ : TwoSiteStandardFormData ((V₁.blockOp 2).blockOp 2) a₁ b₁)
    (T₂ : TwoSiteStandardFormData ((V₂.blockOp 2).blockOp 2) a₂ b₂) :
    timeReversalSign a₁ b₁ = timeReversalSign a₂ b₂ := by
  obtain ⟨hV₁, hV₂, k, pa, pb, hk, hpa, hpb, -, _hphys, hstrict⟩ := h
  exact timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent hV₁ hV₂ hk hpa hpb hstrict
    hTR₁ hTR₂ T₁ T₂

end MPOTensor
