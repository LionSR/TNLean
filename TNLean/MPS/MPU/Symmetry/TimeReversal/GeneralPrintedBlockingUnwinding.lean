/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.TimeReversal.RectangularPrintedBlocking
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
import TNLean.MPS.MPU.Symmetry.TimeReversal.BlockingUnwinding
import TNLean.MPS.MPU.Symmetry.TimeReversal.SuppliedTimeReversalCriterion
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalLocalNecessity

/-!
# Unconditional time-reversal criteria, unwinding, and bare simple-MPU printed blocking

This module removes both the square-intermediate-rank (`ℓ = r = d`) and the
ambient canonical-form-II (`IsMPUCanonicalFormII`) restrictions from the local
time-reversal characterization, four-spin dagger-trick unwinding, and finite-spin
sequential unwinding of `arXiv:1703.09188`, `PropChiral`, `eq:sigma-from-trace`,
`prop:sigma1-and-sigma2-equal`, and `eq:unwind-dagger-trick`
(lines 1201--1252 and 1585--1733).

For any supplied rectangular two-site standard form `S : TwoSiteStandardFormData W u v`,
passing to the canonical-form-II realization `W'` of the same unitary gates `(u, v)`
(`MPOTensor.exists_isMPUCanonicalFormII_twoSiteStandardFormData`) preserves all
positive-length periodic operators (`TwoSiteStandardFormData.mpo_eq_of_same_gates`).
This yields without any ambient canonicality or square-rank hypothesis:

* the unconditional bidirectional local time-reversal characterization
  `TwoSiteStandardFormData.even_timeReversal_iff_exists_local_certificate` and its
  pure gate-level form `mpo_standardFormTensorOfGates_even_eq_adjoint_iff`;
* unconditional four-spin dagger-trick unwinding and all-length sequential unwinding
  (`TwoSiteStandardFormData.exists_unwind_dagger_trick_of_even_mpo_eq_adjoint` and
  `TwoSiteStandardFormData.exists_printed_sequential_unwinding_of_even_mpo_eq_adjoint`);
* the statements for a simple MPU
  (`IsMPUSimple.exists_printedBlocking_of_blockOp_two_even_mpo_eq_adjoint` and
  `IsMPUSimple.exists_printedBlocking_of_even_mpo_eq_adjoint`) that extract a reduced
  canonical-form-II representative directly from `IsMPUSimple U` and deliver square source
  ranks, local time-reversal certificates, printed `k`-blocked standard forms, odd/even
  trace parity, four-spin unwinding, and all-length sequential unwinding.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

section EvenRingSymmetry

/-- Self-adjointness on all even rings of length greater than one is equivalent to
self-adjointness at all positive even lengths `2 * N`.
Source: arXiv:1703.09188, `PropChiral`, lines 1201--1252. -/
theorem forall_even_gt_one_iff_forall_two_mul_pos {P : ℕ → Prop} :
    (∀ N : ℕ, 1 < N → Even N → P N) ↔ (∀ N : ℕ, 0 < N → P (2 * N)) := by
  constructor
  · intro h N hN
    exact h (2 * N) (by omega) ⟨N, by omega⟩
  · intro h N hN ⟨m, hm⟩
    rw [hm, ← two_mul]
    exact h m (by omega)

/-- Single-site self-adjointness on every positive even ring implies self-adjointness
of the two-site blocked tensor at every positive length.
Source: arXiv:1703.09188, `blocking` and `PropChiral`, lines 297--305 and 1201--1252. -/
theorem mpo_blockOp_two_eq_adjoint_of_even_mpo_eq_adjoint
    {α : Type*} {D : ℕ}
    {U : MPTensor (α × α) (Fin D)}
    (hTR : ∀ N : ℕ, 0 < N → mpo U (2 * N) = (mpo U (2 * N))ᴴ)
    (N : ℕ) (hN : 0 < N) :
    mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ := by
  rw [mpo_blockOp, Matrix.conjTranspose_reindex]
  have h : ∀ {M : ℕ}, M = 2 * N → mpo U M = (mpo U M)ᴴ := by
    rintro _ rfl
    exact hTR N hN
  exact congrArg (Matrix.reindex _ _) (h (Nat.mul_comm N 2))

/-- Every supplied rectangular two-site standard form with even-ring self-adjointness
has a canonical-form-II representative with the same gates `(u, v)`, identical
positive-length periodic operators, and the same even-ring self-adjointness. -/
private theorem exists_cfii_same_gates_of_even_adjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (K : ℕ) (W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)),
      Nonempty (IsMPUCanonicalFormII W') ∧
      Nonempty (TwoSiteStandardFormData W' u v) ∧
      (∀ N : ℕ, 0 < N → mpo W' N = mpo W N) ∧
      (∀ N : ℕ, 1 < N → Even N → mpo W' N = (mpo W' N)ᴴ) := by
  have : Nonempty α := S.phys_nonempty
  have : NeZero ℓ := ⟨S.left_pos.ne'⟩
  have : NeZero r := ⟨S.right_pos.ne'⟩
  obtain ⟨K, W', hW', ⟨S'⟩, _⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData u v S.u_unitary S.v_unitary
  have hsame : ∀ N : ℕ, 0 < N → mpo W' N = mpo W N :=
    fun N hN ↦ S'.mpo_eq_of_same_gates S N hN
  refine ⟨K, W', hW', ⟨S'⟩, hsame, fun N hN he ↦ ?_⟩
  have hE := hsame N (by omega)
  exact hE.trans ((hTR N hN he).trans (congrArg Matrix.conjTranspose hE.symm))

/-- Any supplied rectangular two-site standard form satisfying self-adjointness at all
positive even lengths `2 * N` automatically has square intermediate dimensions
`ℓ = card α` and `r = card α`, with no canonical-ambient hypothesis.
Source: arXiv:1703.09188, `PropChiral` and `prop:sigma1-and-sigma2-equal`,
lines 1201--1252 and 1643--1733. -/
theorem TwoSiteStandardFormData.ranks_eq_card_of_two_mul_mpo_eq_adjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 0 < N → mpo W (2 * N) = (mpo W (2 * N))ᴴ) :
    ℓ = Fintype.card α ∧ r = Fintype.card α :=
  S.ranks_eq_card_of_even_mpo_eq_adjoint
    (forall_even_gt_one_iff_forall_two_mul_pos.mpr hTR)

end EvenRingSymmetry

section UnconditionalLocalCriterion

/-- **Unconditional local time-reversal certificate for arbitrary rectangular standard
forms.** For any supplied rectangular two-site standard form with self-adjoint
even-length periodic operators, the intermediate dimensions equal `d`, the normalized
gate trace `timeReversalSign u v` is `±1`, and the relabelled square gates satisfy the
literal four-spin time-reversal equation, without any canonical-form-II hypothesis on
the ambient tensor `W`.
Source: arXiv:1703.09188, `PropChiral`, `UUdaggertrick`, and `eq:sigma-from-trace`,
lines 1201--1252 and 1595--1611. -/
theorem TwoSiteStandardFormData.exists_timeReversal_certificate_of_even_mpo_eq_adjoint
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ)
      (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      (σ = 1 ∨ σ = -1) ∧
      σ = timeReversalSign u v ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  obtain ⟨_, _, ⟨hW'⟩, ⟨S'⟩, _, hTR'⟩ := exists_cfii_same_gates_of_even_adjoint S hTR
  obtain ⟨hr, hl, σ, x, hσ, hlocal⟩ := S'.exists_timeReversal_certificate hW' hTR'
  let S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
  have hsign : σ = timeReversalSign u v :=
    (S₀.timeReversalSign_eq_of_local_relation x hlocal).symm.trans
      (S₀.timeReversalSign_eq_intrinsic.trans S.timeReversalSign_eq_intrinsic.symm)
  exact ⟨hr, hl, σ, x, hσ, hsign, hlocal⟩

/-- **Unconditional local characterization of time reversal.** For any supplied
rectangular two-site standard form (with no square-rank or ambient canonical-form-II
hypothesis), even-ring self-adjointness holds if and only if `r = d`, `ℓ = d`, and the
relabelled square gates satisfy the four-spin time-reversal equation for some sign
`σ ∈ {1, -1}` and unitary `x`.
Source: arXiv:1703.09188, `PropChiral` and `UUdaggertrick`, lines 1201--1252. -/
theorem TwoSiteStandardFormData.even_timeReversal_iff_exists_local_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  constructor
  · intro hTR
    obtain ⟨hr, hl, σ, x, hσ, _, hlocal⟩ :=
      S.exists_timeReversal_certificate_of_even_mpo_eq_adjoint hTR
    exact ⟨hr, hl, σ, x, hσ, hlocal⟩
  · rintro ⟨hr, hl, σ, x, hσ, hlocal⟩ N hN heven
    let S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
    exact S₀.mpo_even_eq_adjoint_of_timeReversal_certificate σ hσ x hlocal N hN heven

/-- For any supplied rectangular two-site standard form with self-adjoint even-length
periodic operators, the normalized four-spin trace `timeReversalSign u v` equals `1`
or `-1`, without any canonical-form-II hypothesis on `W`.
Source: arXiv:1703.09188, `eq:sigma-from-trace`, lines 1595--1611. -/
theorem TwoSiteStandardFormData.timeReversalSign_eq_one_or_neg_one_of_even_mpo_eq_adjoint
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    timeReversalSign u v = 1 ∨ timeReversalSign u v = -1 := by
  obtain ⟨_, _, σ, _, hσ, rfl, _⟩ :=
    S.exists_timeReversal_certificate_of_even_mpo_eq_adjoint hTR
  exact hσ

/-- **Gate-level local characterization of time reversal for arbitrary rectangular
unitary gates.** The alternating circuit tensor `standardFormTensorOfGates u v` is
self-adjoint on every even ring of length greater than one if and only if `r = d`,
`ℓ = d`, and the relabelled square gates satisfy the four-spin time-reversal equation.
Source: arXiv:1703.09188, `PropChiral` and `UUdaggertrick`, lines 1201--1252. -/
theorem mpo_standardFormTensorOfGates_even_eq_adjoint_iff
    {d ℓ r : ℕ} [NeZero d] [NeZero ℓ] [NeZero r]
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    (∀ N : ℕ, 1 < N → Even N →
      mpo (standardFormTensorOfGates u v) N = (mpo (standardFormTensorOfGates u v) N)ᴴ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ :=
  (standardFormTensorOfGatesData u v hu hv).even_timeReversal_iff_exists_local_certificate

end UnconditionalLocalCriterion

section UnconditionalUnwinding

/-- Four-spin dagger-trick unwinding for any supplied square standard form with
even-ring self-adjointness, without an ambient canonical-form-II hypothesis on `W`.
Source: arXiv:1703.09188, `eq:unwind-dagger-trick`, lines 1657--1687. -/
theorem TwoSiteStandardFormData.exists_unwind_dagger_trick_of_square
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
      (timeReversalSign u v * timeReversalSign (twoBlockInputGate u v) (twoBlockOutputGate v)) •
          (staircaseMiddle (A := Fin d) (E := Fin d) v *
            (u ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))ᴴ =
        staircaseMiddle (A := Fin d) (E := Fin d) v *
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u) := by
  obtain ⟨_, _, ⟨hW'⟩, ⟨S'⟩, _, hTR'⟩ := exists_cfii_same_gates_of_even_adjoint S hTR
  exact S'.exists_unwind_dagger_trick hW' hTR'

/-- All-length sequential unwinding for any supplied square standard form with
even-ring self-adjointness, without an ambient canonical-form-II hypothesis on `W`.
Source: arXiv:1703.09188, lines 1657--1733. -/
theorem TwoSiteStandardFormData.exists_printed_sequential_unwinding_of_square
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ, ∀ k : ℕ, ∀ hk : 0 < k,
      timeReversalSign u v •
        (printedLinkLayer k 0 (k - 1) (by omega) v *
          printedPairGate (2 * k) 0 (by omega) (x : Matrix _ _ ℂ)ᴴ *
          printedCellLayer k 1 (k - 1) (by omega) u) =
        (timeReversalSign u v *
          (timeReversalSign u v *
            timeReversalSign (twoBlockInputGate u v) (twoBlockOutputGate v)) ^ (k - 1)) •
          (printedUnwindingFactor k hk u v (x : Matrix _ _ ℂ))ᴴ := by
  obtain ⟨x, hx⟩ := S.exists_unwind_dagger_trick_of_square hTR
  exact ⟨x, fun k hk ↦ printed_sequential_unwinding k hk u v x _ _ hx⟩

/-- **Unconditional four-spin dagger-trick unwinding for arbitrary rectangular standard
forms.** For any supplied rectangular two-site standard form with even-ring
self-adjointness, `r = d` and `ℓ = d` follow unconditionally, and the relabelled
square gates `(u₀, v₀)` possess a unitary `x` satisfying the four-spin unwinding
equation with phase `timeReversalSign u v * timeReversalSign (doubledU u v) (doubledV v)`.
Source: arXiv:1703.09188, `eq:unwind-dagger-trick`, lines 1657--1687. -/
theorem TwoSiteStandardFormData.exists_unwind_dagger_trick_of_even_mpo_eq_adjoint
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      timeReversalSign u₀ v₀ = timeReversalSign u v ∧
      timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀) =
        timeReversalSign (doubledU u v) (doubledV v) ∧
      (timeReversalSign u v * timeReversalSign (doubledU u v) (doubledV v)) •
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
            (u₀ ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))ᴴ =
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u₀) := by
  obtain ⟨hl, hr⟩ := S.ranks_eq_card_of_even_mpo_eq_adjoint hTR
  simp only [Fintype.card_fin] at hl hr
  let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
  let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
  let S₀ : TwoSiteStandardFormData W u₀ v₀ := S.reindexRanks (finCongr hl) (finCongr hr)
  have hsign1 : timeReversalSign u₀ v₀ = timeReversalSign u v :=
    S₀.timeReversalSign_eq_intrinsic.trans S.timeReversalSign_eq_intrinsic.symm
  have hsign2 : timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀) =
      timeReversalSign (doubledU u v) (doubledV v) :=
    S₀.blockOp_two.timeReversalSign_eq_intrinsic.trans S.doubled.timeReversalSign_eq_intrinsic.symm
  obtain ⟨x, hx⟩ := S₀.exists_unwind_dagger_trick_of_square hTR
  have hphase : timeReversalSign u v * timeReversalSign (doubledU u v) (doubledV v) =
      timeReversalSign u₀ v₀ *
        timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀) := by
    rw [hsign1, hsign2]
  exact ⟨hr, hl, x, hsign1, hsign2, (congrArg (· • _) hphase).trans hx⟩

/-- **Unconditional finite-spin sequential unwinding for arbitrary rectangular standard
forms.** For any supplied rectangular two-site standard form with even-ring
self-adjointness, `r = d` and `ℓ = d` follow unconditionally, and a single two-spin
unitary `x` unwinds the printed finite-spin sequence for the relabelled square gates
at every positive length `k`, with the original rectangular one- and two-block trace
signs.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal` and `eq:unwind-dagger-trick`,
lines 1657--1733. -/
theorem TwoSiteStandardFormData.exists_printed_sequential_unwinding_of_even_mpo_eq_adjoint
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      ∀ k : ℕ, ∀ hk : 0 < k,
        timeReversalSign u v •
          (printedLinkLayer k 0 (k - 1) (by omega) v₀ *
            printedPairGate (2 * k) 0 (by omega)
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ *
            printedCellLayer k 1 (k - 1) (by omega) u₀) =
          (timeReversalSign u v *
            (timeReversalSign u v *
              timeReversalSign (doubledU u v) (doubledV v)) ^ (k - 1)) •
            (printedUnwindingFactor k hk u₀ v₀
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ := by
  obtain ⟨hr, hl, x, _, _, hx⟩ :=
    S.exists_unwind_dagger_trick_of_even_mpo_eq_adjoint hTR
  let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
  let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
  exact ⟨hr, hl, x, fun k hk ↦
    printed_sequential_unwinding k hk u₀ v₀
      (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (timeReversalSign u v)
      (timeReversalSign u v * timeReversalSign (doubledU u v) (doubledV v)) hx⟩

end UnconditionalUnwinding

section SimpleMPUBareEntry

/-- **Simple MPUs: printed blocking, trace parity, and sequential
unwinding.** Starting from any bare simple MPU tensor `U` whose two-site block is
self-adjoint on even rings of length greater than one (with no canonical-form-II,
pre-supplied standard form, or square-rank hypothesis), extract a reduced simple
canonical-form-II representative `V` of bond dimension `E ≤ D` generating identical
positive-length periodic operators, with square source ranks `ℓ[V] = d` and `r[V] = d`,
a local four-spin time-reversal certificate realizing `intrinsicTimeReversalSign (U.blockOp 2)`,
square printed `k`-blocked standard forms matching the periodic family and intrinsic
trace parity of `(U.blockOp 2).blockOp k` for every `k > 0`, and a single unitary `x`
satisfying both the four-spin dagger-trick relation and all-length sequential unwinding.
Source: arXiv:1703.09188, `PropChiral`, `eq:sigma-from-trace`, and
`prop:sigma1-and-sigma2-equal`, lines 1201--1252 and 1585--1733. -/
theorem IsMPUSimple.exists_printedBlocking_of_blockOp_two_even_mpo_eq_adjoint
    {d D : ℕ} [NeZero d] [NeZero D] {U : MPOTensor d D} (hU : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ (E : ℕ) (_hE : 0 < E) (V : MPOTensor d E) (hV : IsMPUCanonicalFormII V),
      IsMPUSimple V ∧ E ≤ D ∧
      (∀ N : ℕ, 0 < N → mpo V N = mpo U N) ∧
      ∃ (hl : ℓ[V] = d) (hr : r[V] = d),
        let u₀ := Matrix.reindex ((finCongr hl).prodCongr (finCongr hr)) (Equiv.refl _)
          (sourceU V hV.ρ hV.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _) ((finCongr hr).prodCongr (finCongr hl))
          (sourceV V hV.ρ hV.ρ_posDef)
        (∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
          (σ = 1 ∨ σ = -1) ∧
          σ = intrinsicTimeReversalSign (U.blockOp 2) ∧
          staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
            σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
              (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ) ∧
        (∀ k (hk : 0 < k),
          Nonempty (TwoSiteStandardFormData
            (MPOTensor.reindexPhysical (rectangularPrintedBlockedPhysicalEquiv (Fin d) k)
              ((V.blockOp 2).blockOp k))
            (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀)) ∧
          (∀ N : ℕ, 0 < N →
            mpo ((V.blockOp 2).blockOp k) N = mpo ((U.blockOp 2).blockOp k) N) ∧
          timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
            intrinsicTimeReversalSign ((U.blockOp 2).blockOp k) ∧
          (Odd k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
                intrinsicTimeReversalSign (U.blockOp 2)) ∧
          (Even k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
                intrinsicTimeReversalSign ((U.blockOp 2).blockOp 2))) ∧
        (∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
          (timeReversalSign u₀ v₀ *
              timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) •
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
              (u₀ ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))ᴴ =
            staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
              ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u₀) ∧
          ∀ k (hk : 0 < k),
            timeReversalSign u₀ v₀ •
              (printedLinkLayer k 0 (k - 1) (by omega) v₀ *
                printedPairGate (2 * k) 0 (by omega)
                  (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ *
                printedCellLayer k 1 (k - 1) (by omega) u₀) =
              (timeReversalSign u₀ v₀ *
                (timeReversalSign u₀ v₀ *
                  timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) ^ (k - 1)) •
                (printedUnwindingFactor k hk u₀ v₀
                  (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ) := by
  obtain ⟨E, hE, V, hV, hsV, hdim, hsame, ⟨S⟩⟩ := hU.exists_reduced_twoSiteStandardFormData
  have hblock : ∀ N : ℕ, 0 < N → mpo (V.blockOp 2) N = mpo (U.blockOp 2) N := fun N hN ↦ by
    rw [mpo_blockOp V, mpo_blockOp U, hsame (N * 2) (by omega)]
  have hTRV : ∀ N : ℕ, 1 < N → Even N → mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ := by
    intro N hN heven
    rw [hblock N (by omega)]
    exact hTR N hN heven
  have hblockK : ∀ k : ℕ, 0 < k → ∀ N : ℕ, 0 < N →
      mpo ((V.blockOp 2).blockOp k) N = mpo ((U.blockOp 2).blockOp k) N := fun k hk N hN ↦ by
    rw [mpo_blockOp (V.blockOp 2), mpo_blockOp (U.blockOp 2), hblock (N * k) (Nat.mul_pos hN hk)]
  have hsignV : intrinsicTimeReversalSign (V.blockOp 2) =
      intrinsicTimeReversalSign (U.blockOp 2) :=
    intrinsicTimeReversalSign_eq_of_mpo_two_eq (hblock 2 (by omega))
  have hsignV₂ : intrinsicTimeReversalSign ((V.blockOp 2).blockOp 2) =
      intrinsicTimeReversalSign ((U.blockOp 2).blockOp 2) :=
    intrinsicTimeReversalSign_eq_of_mpo_two_eq (hblockK 2 (by omega) 2 (by omega))
  have hsignVk : ∀ k : ℕ, 0 < k →
      intrinsicTimeReversalSign ((V.blockOp 2).blockOp k) =
        intrinsicTimeReversalSign ((U.blockOp 2).blockOp k) :=
    fun k hk ↦ intrinsicTimeReversalSign_eq_of_mpo_two_eq (hblockK k hk 2 (by omega))
  obtain ⟨hrV, hlV, σ, x₀, hσ, hcert⟩ := hV.exists_local_timeReversal_certificate hsV hTRV
  let u₀ := Matrix.reindex ((finCongr hlV).prodCongr (finCongr hrV)) (Equiv.refl _)
    (sourceU V hV.ρ hV.ρ_posDef)
  let v₀ := Matrix.reindex (Equiv.refl _) ((finCongr hrV).prodCongr (finCongr hlV))
    (sourceV V hV.ρ hV.ρ_posDef)
  let S₀ : TwoSiteStandardFormData (V.blockOp 2) u₀ v₀ :=
    S.reindexRanks (finCongr hlV) (finCongr hrV)
  have hσ_eq : σ = intrinsicTimeReversalSign (U.blockOp 2) :=
    (S₀.timeReversalSign_eq_of_local_relation x₀ hcert).symm.trans
      (S₀.timeReversalSign_eq_intrinsic.trans hsignV)
  obtain ⟨x, hx⟩ := S₀.exists_unwind_dagger_trick (hV.blockOp 2 (by decide)) hTRV
  refine ⟨E, hE, V, hV, hsV, hdim, hsame, hlV, hrV, ⟨σ, x₀, hσ, hσ_eq, hcert⟩, fun k hk ↦ ?_,
    ⟨x, hx, fun k hk ↦ printed_sequential_unwinding k hk u₀ v₀
      (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (timeReversalSign u₀ v₀)
      (timeReversalSign u₀ v₀ *
        timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) hx⟩⟩
  obtain ⟨ho, he⟩ := S₀.rectangularPrintedBlocking_trace_parity hTRV k hk
  refine ⟨⟨S₀.rectangularPrintedBlock k hk⟩, hblockK k hk,
    (S₀.rectangularPrintedBlocking_trace_eq_intrinsic k hk).trans (hsignVk k hk),
    fun hodd ↦ (ho hodd).trans (S₀.timeReversalSign_eq_intrinsic.trans hsignV),
    fun heven ↦ (he heven).trans (S₀.doubled.timeReversalSign_eq_intrinsic.trans hsignV₂)⟩

/-- **Simple MPUs under single-site even-ring self-adjointness.**
Specializes `IsMPUSimple.exists_printedBlocking_of_blockOp_two_even_mpo_eq_adjoint` to
any bare simple MPU tensor `U` satisfying `mpo U (2 * N) = (mpo U (2 * N))ᴴ` for every
`N > 0`, with no pre-supplied canonical form, standard form, or square-rank hypothesis.
Source: arXiv:1703.09188, `PropChiral`, `eq:sigma-from-trace`, and
`prop:sigma1-and-sigma2-equal`, lines 1201--1252 and 1585--1733. -/
theorem IsMPUSimple.exists_printedBlocking_of_even_mpo_eq_adjoint
    {d D : ℕ} [NeZero d] [NeZero D] {U : MPOTensor d D} (hU : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 0 < N → mpo U (2 * N) = (mpo U (2 * N))ᴴ) :
    ∃ (E : ℕ) (_hE : 0 < E) (V : MPOTensor d E) (hV : IsMPUCanonicalFormII V),
      IsMPUSimple V ∧ E ≤ D ∧
      (∀ N : ℕ, 0 < N → mpo V N = mpo U N) ∧
      ∃ (hl : ℓ[V] = d) (hr : r[V] = d),
        let u₀ := Matrix.reindex ((finCongr hl).prodCongr (finCongr hr)) (Equiv.refl _)
          (sourceU V hV.ρ hV.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _) ((finCongr hr).prodCongr (finCongr hl))
          (sourceV V hV.ρ hV.ρ_posDef)
        (∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
          (σ = 1 ∨ σ = -1) ∧
          σ = intrinsicTimeReversalSign (U.blockOp 2) ∧
          staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
            σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
              (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ) ∧
        (∀ k (hk : 0 < k),
          Nonempty (TwoSiteStandardFormData
            (MPOTensor.reindexPhysical (rectangularPrintedBlockedPhysicalEquiv (Fin d) k)
              ((V.blockOp 2).blockOp k))
            (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀)) ∧
          (∀ N : ℕ, 0 < N →
            mpo ((V.blockOp 2).blockOp k) N = mpo ((U.blockOp 2).blockOp k) N) ∧
          timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
            intrinsicTimeReversalSign ((U.blockOp 2).blockOp k) ∧
          (Odd k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
                intrinsicTimeReversalSign (U.blockOp 2)) ∧
          (Even k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
              (rectangularPrintedBlockedOutputGate k hk v₀) =
                intrinsicTimeReversalSign ((U.blockOp 2).blockOp 2))) ∧
        (∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
          (timeReversalSign u₀ v₀ *
              timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) •
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
              (u₀ ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))ᴴ =
            staircaseMiddle (A := Fin d) (E := Fin d) v₀ *
              ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u₀) ∧
          ∀ k (hk : 0 < k),
            timeReversalSign u₀ v₀ •
              (printedLinkLayer k 0 (k - 1) (by omega) v₀ *
                printedPairGate (2 * k) 0 (by omega)
                  (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ *
                printedCellLayer k 1 (k - 1) (by omega) u₀) =
              (timeReversalSign u₀ v₀ *
                (timeReversalSign u₀ v₀ *
                  timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) ^ (k - 1)) •
                (printedUnwindingFactor k hk u₀ v₀
                  (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ) :=
  hU.exists_printedBlocking_of_blockOp_two_even_mpo_eq_adjoint
    (fun N hN _ ↦ mpo_blockOp_two_eq_adjoint_of_even_mpo_eq_adjoint hTR N (by omega))

end SimpleMPUBareEntry

end MPOTensor
