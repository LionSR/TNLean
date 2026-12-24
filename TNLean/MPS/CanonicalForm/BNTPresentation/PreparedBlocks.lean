/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.PhaseClassSectorData
public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
public import QICLean.Kraus.Blocking
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CommonBlockedCyclicSectorConstruction
import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.PhysicalReindex

/-!
# Bases of normal tensors from prepared blocks

For a nonempty finite family of left-canonical normal tensors with nonzero weights, the quotient
of the block indices by phase equivalence of the matrix product vectors
(`TNLean.MPS.CanonicalForm.BNT.PhaseClassSectorData`) is a presentation of the direct sum by a
left-canonical basis of normal tensors
(`isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp`).  No normalization of the weights
(arXiv:1606.00608, line 246) is needed.  The letterwise reconstruction of the direct sum from this
basis is in `TNLean.MPS.CanonicalForm.BNTPresentation.PreparedReconstruction`.

Every tensor becomes such a direct sum, up to its matrix product vectors at positive lengths,
after blocking (`exists_prepared_BNT_blocks_afterBlocking_pos`).

## Paper anchor

* `Papers/1606.00608/MPDO-22-12-17-2.tex`, lines 237-246 — the canonical-form
  display labelled eq:II_CF1 and the subsequent weight normalization.
* `Papers/1606.00608/MPDO-22-12-17-2.tex`, lines 271-279 and 1135-1148 —
  the BNT characterization labelled prop:char-BNT, its appendix construction,
  and the same-CF uniqueness note.
* `Papers/1606.00608/MPDO-22-12-17-2.tex`, lines 283-301 — the two-layer
  expansion in terms of BNT sectors and copy weights.
* `Papers/2011.12127/TN-Review-main.tex`, lines 1827-1839, 1846-1859, and
  1864-1884 — the review-paper canonical-form, BNT, and two-layer display.

## Gap record

* `docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex` —
  records the canonical-form normalization and proportional-comparison analysis.

## Layering

This module consumes both canonical-form data
(`CanonicalForm.BNT.PhaseClassSectorData`) and the presentation in left-canonical
gauge (`CanonicalForm.BNTPresentation.LeftCanonical`).
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

variable {α : Type*} [Fintype α]

/--
**Unit modulus of the phase scalar between normal tensors.** If the matrix product vectors of two
normal tensors satisfy `V^{(N)}(Y) = ζ ^ N • V^{(N)}(X)` at every positive length, then `‖ζ‖ = 1`,
since both self-overlaps tend to one.

Source: arXiv:1606.00608, lines 1080--1097. -/
lemma norm_choose_MPVBlockPhaseEquiv_eq_one
    {DX DY : ℕ} {X : MPTensor α (Fin DX)} {Y : MPTensor α (Fin DY)}
    (hX : IsNormalTensor X) (hY : IsNormalTensor Y) (h : MPVBlockPhaseEquiv X Y) :
    ‖h.choose‖ = 1 :=
  norm_eq_one_of_selfOverlap_scale_pos (by simpa using hX.selfOverlap_tendsto_one.norm)
    (by simpa using hY.selfOverlap_tendsto_one.norm)
    (mpvOverlap_self_scale_of_mpv_eq_pow_mul_pos h.choose_spec.2)

/-! ### Constructor from left-canonical normal blocks -/

/--
**Basis of normal tensors from left-canonical normal blocks.**

Given a nonempty finite family of left-canonical normal tensors with nonzero
weights, the phase-class-collapsed sector decomposition is a presentation of its
assembled tensor in left-canonical gauge.  No normalization of the weights is
needed.

Paper anchor: `Papers/1606.00608/MPDO-22-12-17-2.tex`, lines 271-279 and
1135-1148 for prop:char-BNT, and lines 283-301 for the two-layer BNT/copy
expansion.
-/
theorem isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp
    {r : ℕ} {dim : Fin r → ℕ} (μ : Fin r → ℂ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hNormal : ∀ k, IsNormalTensor (blocks k)) (hLeft : ∀ k, IsLeftCanonical (blocks k))
    (hμne : ∀ k, μ k ≠ 0) (hr : 0 < r) :
    IsLeftCanonicalBNTPresentation (collapsedBntSectorDecomp μ blocks hμne) :=
  have : ∀ k, NeZero (dim k) := fun k => ⟨(hNormal k).bondDim_ne_zero⟩
  { basisCount_pos := (mpvPhaseClassData blocks).g_pos_of_r_pos hr
    sameMPV₂Pos := fun _ _ _ => rfl
    basis_normal := fun j => hNormal ((mpvPhaseClassData blocks).repr j)
    eventually_li := exists_eventually_linearIndependent_of_isNormal
      (fun j => blocks ((mpvPhaseClassData blocks).repr j)) (fun _ => (hNormal _).isNormal)
      (mpvPhaseClassData blocks).blocks_not_equiv
    basis_left_canonical := fun j => hLeft ((mpvPhaseClassData blocks).repr j) }

/-! ### Prepared blocks of an arbitrary tensor

Starting
from any MPS tensor `A`, after a single positive blocking length `p` we
produce a finite family of left-canonical normal tensors that are one-site injective, with nonzero
weights, and matching the blocked input in positive-length MPVs.  If the family is nonempty,
`isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp` presents it by a basis of normal tensors.

Paper anchor: Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608,
lines 237-246 for eq:II_CF1 and the weight normalization, lines 249-251 for
after-blocking canonical-form existence, and lines 271-279 for the BNT
definition and prop:char-BNT statement.
-/

/-- **Prepared blocks of an arbitrary tensor, at positive lengths.**

Given an arbitrary MPS tensor `A` of bond dimension `D`, there is a single
positive blocking length `p` and a finite family of left-canonical, one-site injective normal
tensors with nonzero weights whose direct-sum tensor matches the
`p`-blocked input `Kraus.block A p` at every positive length.

Construction steps:

1. `unconditional_commonPrimitiveIrreducibleBlocks A A (fun _ _ _ => rfl)` —
   apply the two-sided arbitrary-input reduction at `B = A` to obtain a
   positive blocking length `p₀`, a left-canonical / primitive / irreducible
   nonzero-weight block family `blocksA`, and the positive-length identity
   `SameMPV₂Pos (Kraus.block A p₀) (toTensorFromBlocks μA blocksA)`.
2. `exists_common_injective_blocking_of_tp_primitive_irr_family` produces a
   common positive extra blocking length `L` at which each block becomes
   one-site injective and preserves left-canonical, primitive, and
   irreducible properties.
3. Flattening the iterated blocking back to the direct `p₀ * L` alphabet
   transports each block and the positive-length MPV identity to the direct
   `Fin (p₀ * L) → α` alphabet without changing the relevant
   block-level properties (all of them are invariant under physical
   reindexing by an alphabet equivalence).
-/
theorem exists_prepared_BNT_blocks_afterBlocking_pos
    {D : ℕ} (A : MPTensor α (Fin D)) :
    ∃ p : ℕ, 0 < p ∧
    ∃ r : ℕ, ∃ dim : Fin r → ℕ, ∃ μ : Fin r → ℂ,
    ∃ blocks : (k : Fin r) → MPTensor (Fin p → α) (Fin (dim k)),
      (∀ k, IsNormalTensor (blocks k)) ∧
      (∀ k, IsLeftCanonical (blocks k)) ∧
      (∀ k, Kraus.IsInjective (blocks k)) ∧
      (∀ k, μ k ≠ 0) ∧
      SameMPV₂Pos (Kraus.block A p) (toTensorFromBlocks (μ := μ) blocks) := by
  classical
  -- Step 1: arbitrary-input two-sided reduction at `B = A`.
  obtain ⟨p₀, hp₀,
      rA, dimA, μA, blocksA,
      _rB, _dimB, _μB, _blocksB,
      hAPos, _hBPos, _hNonzeroPos,
      hμA, _hμB, hTPA, _hTPB, hPrimA, _hPrimB,
      hIrrA, _hIrrB, hDimA, _hDimB⟩ :=
    unconditional_commonPrimitiveIrreducibleBlocks A A (fun _ _ _ => rfl)
  -- Step 2: common positive extra blocking that makes each block injective and
  -- preserves trace-preservation, transfer-map primitivity, and tensor
  -- irreducibility.
  obtain ⟨L, hL, hBlocked⟩ :=
    exists_common_injective_blocking_of_tp_primitive_irr_family
      blocksA hDimA hTPA hPrimA hIrrA
  -- Step 3: read the iterated blocking on the direct `p₀ * L` alphabet.
  let e := nestedBlockEquiv α (rfl : p₀ * L = p₀ * L)
  refine ⟨p₀ * L, Nat.mul_pos hp₀ hL, rA, dimA, fun k => (μA k) ^ L,
    fun k => Kraus.reindexPhysical e (Kraus.block (blocksA k) L), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have : NeZero (dimA k) := ⟨(hDimA k).ne'⟩
    exact (isNormalTensor_of_isIrreducibleFamily_leftCanonical _ (hBlocked k).2.2.2
      (hBlocked k).2.2.1 (hBlocked k).2.1).reindexPhysical e
  · intro k
    exact (Kraus.isTP_reindexPhysical_iff e (Kraus.block (blocksA k) L)).mpr (hBlocked k).2.1
  · intro k
    exact (isInjective_reindexPhysical_equiv e (Kraus.block (blocksA k) L)).mpr (hBlocked k).1
  · intro k; exact pow_ne_zero L (hμA k)
  · -- Block the positive-length identity, distribute the blocking over the direct sum,
    -- and reindex both sides to the direct alphabet.
    have hIter : SameMPV₂Pos (Kraus.block (Kraus.block A p₀) L)
        (toTensorFromBlocks (fun k => (μA k) ^ L) (fun k => Kraus.block (blocksA k) L)) :=
      fun N hN σ => (sameMPV₂Pos_block _ _ hAPos L hL N hN σ).trans
        (sameMPV_block_toTensorFromBlocks μA blocksA L N σ)
    intro N hN σ
    rw [← reindexPhysical_nestedBlockEquiv_block_block A (rfl : p₀ * L = p₀ * L)]
    change mpv (Kraus.reindexPhysical e _) σ =
      mpv (Kraus.reindexPhysical e (toTensorFromBlocks (fun k => (μA k) ^ L)
        (fun k => Kraus.block (blocksA k) L))) σ
    rw [mpv_reindexPhysical, mpv_reindexPhysical]
    exact hIter N hN _

end MPSTensor
