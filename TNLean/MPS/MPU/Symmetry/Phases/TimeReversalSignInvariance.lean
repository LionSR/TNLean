/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
import TNLean.MPS.MPU.Symmetry.Phases.StandardFormSymmetryCriteria
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalBlockingParity
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Well-definedness of the time-reversal sign

The sign `σ` of Proposition `PropChiral` is read from the normalized trace of
the length-two periodic operator of the standard-form tensor. That operator is
determined by the MPU, so the sign does not depend on the gauge or on the
standard-form representative. For every simple MPU whose standard form is
time-reversal invariant, the sign is `±1`: the local relation, and hence the
sign, comes from Proposition `PropChiral` applied to the simple canonical
representative. The trace depends continuously on the tensor, so along any
continuous path of MPUs that stay in standard form and time-reversal invariant
the sign is constant. No standard forms, gates or local relations are required along the
path; they are constructed at each point. Time-reversal invariance is required
at even lengths of the two-spin standard-form chain, that is, at original
lengths divisible by four; see `docs/paper-gaps/mpu_standard_form_parity_gap.tex`.
The path need not be in canonical form, as in Definition
`def:strictly-equivalent-symmetry` (line 1349); at each point the sign is read
from the standard form of the canonical representative, as in Corollary
`coruvSF` (lines 870--884). See
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`.

## Main results

* `MPOTensor.IsMPUSimple.intrinsicTimeReversalSign_blockOp_two_eq_standardForm_sign`:
  every standard form of the canonical representative has the same sign.
* `MPOTensor.intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one_of_representative`
  and `MPOTensor.IsMPUSimple.intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one`:
  the sign is `±1`.
* `MPOTensor.intrinsicTimeReversalSign_blockOp_two_eq_on_path`: constancy under
  continuous deformations preserving time-reversal symmetry.

## References

* arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines 1616--1622,
  with proof at lines 1624--1631.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

/-- Equal periodic operators at every positive length give equal periodic
operators of the `k`-site blocks. Source: arXiv:1703.09188, definition
`blocking`, lines 297--305. -/
theorem mpo_blockOp_eq_of_mpo_eq {α : Type*} {D D' : ℕ} {U : MPTensor (α × α) (Fin D)}
    {V : MPTensor (α × α) (Fin D')} (hsame : ∀ N : ℕ, 0 < N → mpo V N = mpo U N)
    (k : ℕ) (hk : 0 < k) (N : ℕ) (hN : 0 < N) :
    mpo (V.blockOp k) N = mpo (U.blockOp k) N := by
  rw [mpo_blockOp, mpo_blockOp, hsame (N * k) (Nat.mul_pos hN hk)]

/-- The time-reversal sign of an MPU in standard form is `±1`: the MPU has a
simple canonical representative `V` with the same periodic operators at every
positive length, and the standard form is that of `V₂`. The ambient tensor
itself need not be simple or canonical.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines
1616--1622, and `UUdaggertrick-2`, lines 1585--1593. -/
theorem intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one_of_representative
    {α : Type*} [Fintype α] [DecidableEq α] {E : ℕ} {U : MPTensor (α × α) (Fin D)}
    {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hsV : IsMPUSimple V) (hsame : ∀ N : ℕ, 0 < N → mpo V N = mpo U N)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    intrinsicTimeReversalSign (U.blockOp 2) = 1 ∨
      intrinsicTimeReversalSign (U.blockOp 2) = -1 := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let e₂ : (Fin 2 → Fin (Fintype.card α)) ≃ (Fin 2 → α) :=
    Equiv.arrowCongr (Equiv.refl (Fin 2)) e.symm
  let V' : MPOTensor (Fintype.card α) E := reindexPhysical e.symm V
  have hV' : IsMPUCanonicalFormII V' := hV.reindexPhysical e.symm
  have hsV' : IsMPUSimple V' := hsV.reindexPhysical e.symm
  have hblockV' : V'.blockOp 2 = reindexPhysical e₂ (V.blockOp 2) := by
    funext ⟨i, j⟩
    simp [V', e₂, reindexPhysical]
  have hblock := mpo_blockOp_eq_of_mpo_eq hsame 2 (by norm_num)
  have hTRV' : ∀ N : ℕ, 1 < N → Even N →
      mpo (V'.blockOp 2) N = (mpo (V'.blockOp 2) N)ᴴ := by
    intro N hN heven
    rw [hblockV', mpo_reindexPhysical, Matrix.conjTranspose_reindex, hblock N (by omega),
      ← hTR N hN heven]
  let S := hV'.twoSiteStandardFormData hsV'
  obtain ⟨hr, hl, -, hsign, -⟩ := hV'.standardForm_timeReversalSign S hTRV'
  rw [← intrinsicTimeReversalSign_eq_of_mpo_two_eq (hblock 2 (by norm_num)),
    ← intrinsicTimeReversalSign_reindexPhysical e₂, ← hblockV',
    ← (S.reindexRanks (finCongr hl) (finCongr hr)).timeReversalSign_eq_intrinsic]
  exact hsign

namespace IsMPUSimple

/-- For a simple MPU whose standard form is time-reversal invariant at every
even length, the intrinsic sign of its two-site block is the sign `σ` of
Proposition `PropChiral` for the canonical representative, with any choice of
standard-form gates of that representative.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines
1616--1622, gauge independence, proof at lines 1624--1627. -/
theorem intrinsicTimeReversalSign_blockOp_two_eq_standardForm_sign
    [NeZero d] [NeZero D] {U : MPOTensor d D}
    (hU : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ (E : ℕ) (V : MPOTensor d E) (hV : IsMPUCanonicalFormII V),
      IsMPUSimple V ∧ (∀ N : ℕ, 0 < N → mpo V N = mpo U N) ∧
      ∃ (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
        (hr : r[V] = d) (hl : ℓ[V] = d),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) (sourceU V hV.ρ hV.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) (sourceV V hV.ρ hV.ρ_posDef)
        timeReversalSign u₀ v₀ = intrinsicTimeReversalSign (U.blockOp 2) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          intrinsicTimeReversalSign (U.blockOp 2) •
            ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  obtain ⟨E, _hE, V, hV, hsV, _hdim, hsame, ⟨S⟩⟩ := hU.exists_reduced_twoSiteStandardFormData
  have hblock := mpo_blockOp_eq_of_mpo_eq hsame 2 (by norm_num)
  have hTRV : ∀ N : ℕ, 1 < N → Even N →
      mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ := by
    intro N hN heven
    rw [hblock N (by omega)]
    exact hTR N hN heven
  obtain ⟨hr, hl, x, -, hlocal⟩ := hV.standardForm_timeReversalSign S hTRV
  have hint : timeReversalSign
      (Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) (sourceU V hV.ρ hV.ρ_posDef))
      (Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) (sourceV V hV.ρ hV.ρ_posDef)) =
      intrinsicTimeReversalSign (U.blockOp 2) :=
    (S.reindexRanks (finCongr hl) (finCongr hr)).timeReversalSign_eq_intrinsic.trans
      (intrinsicTimeReversalSign_eq_of_mpo_two_eq (hblock 2 (by norm_num)))
  refine ⟨E, V, hV, hsV, hsame, x, hr, hl, hint, ?_⟩
  rw [← hint]
  exact hlocal

/-- The time-reversal sign of a simple MPU whose standard form is
time-reversal invariant at every even length is `±1`.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines
1616--1622, and `UUdaggertrick-2`, lines 1585--1593. -/
theorem intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    intrinsicTimeReversalSign (U.blockOp 2) = 1 ∨
      intrinsicTimeReversalSign (U.blockOp 2) = -1 := by
  obtain ⟨E, _hE, V, hV, hsV, _hdim, hsame⟩ := hU.exists_reduced_cfii_representative
  exact intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one_of_representative hV hsV hsame hTR

end IsMPUSimple

/-- **Constancy of the time-reversal sign.** Along a continuous path of MPU
tensors that stay in standard form and time-reversal invariant at every even
standard-form length, the time-reversal sign is constant. Staying in standard
form means that each point has a simple canonical representative with the same
periodic operators at every positive length; the path tensors themselves need
not be simple or canonical, as the source allows (lines 733--736 and 1349).
This is the source's requirement that the deformed MPU stay in SF: Definition
`SF` applies only to simple tensors (lines 619--622), and the sign depends on
the blocking level (lines 1633--1641). Representatives, standard forms and
local relations are chosen at each point; none is assumed to vary continuously.
A path of simple tensors qualifies, by
`MPOTensor.IsMPUSimple.exists_reduced_cfii_representative`.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines
1616--1622, with proof at lines 1624--1631. -/
theorem intrinsicTimeReversalSign_blockOp_two_eq_on_path
    {α : Type*} [Fintype α] [DecidableEq α]
    (U : ℝ → MPTensor (α × α) (Fin D)) (hU : ContinuousOn U (Set.Icc (0 : ℝ) 1))
    (hSF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (E : ℕ) (V : MPTensor (α × α) (Fin E)),
      Nonempty (IsMPUCanonicalFormII V) ∧ IsMPUSimple V ∧
        ∀ N : ℕ, 0 < N → mpo V N = mpo (U t) N)
    (hTR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 1 < N → Even N →
      mpo ((U t).blockOp 2) N = (mpo ((U t).blockOp 2) N)ᴴ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      intrinsicTimeReversalSign ((U t).blockOp 2) =
        intrinsicTimeReversalSign ((U 0).blockOp 2) := by
  have hcont : ContinuousOn (fun t ↦ intrinsicTimeReversalSign ((U t).blockOp 2))
      (Set.Icc (0 : ℝ) 1) :=
    (continuous_intrinsicTimeReversalSign.comp (MPTensor.continuous_blockOp 2)).comp_continuousOn hU
  have hsq : Set.EqOn ((fun t ↦ intrinsicTimeReversalSign ((U t).blockOp 2)) ^ 2) 1
      (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨E, V, ⟨hV⟩, hsV, hsame⟩ := hSF t ht
    simpa only [Pi.pow_apply, Pi.one_apply] using sq_eq_one_iff.mpr
      (intrinsicTimeReversalSign_blockOp_two_eq_one_or_neg_one_of_representative
        hV hsV hsame (hTR t ht))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rcases isPreconnected_Icc.eq_one_or_eq_neg_one_of_sq_eq hcont hsq with h | h
  · exact fun t ht ↦ (h ht).trans (h h0).symm
  · exact fun t ht ↦ (h ht).trans (h h0).symm

end MPOTensor
