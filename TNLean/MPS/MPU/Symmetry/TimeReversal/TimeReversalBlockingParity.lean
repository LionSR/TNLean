/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.TimeReversal.CanonicalTwistedTransfer
public import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
public import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm

/-!
# Blocking parity of the time-reversal sign

Let `𝒰` be a time-reversal-invariant MPU in standard form described by `u`, `v`, and let its
`k`-site blocking `𝒰_k` be described by `u⁽ᵏ⁾`, `v⁽ᵏ⁾`. The sign `σ⁽ᵏ⁾` of equation
`UUdaggertrick-2`, computed from `u⁽ᵏ⁾` and `v⁽ᵏ⁾`, equals `σ⁽¹⁾` for odd `k` and `σ⁽²⁾` for even
`k`. This is Proposition `prop:sigma1-and-sigma2-equal` of arXiv:1703.09188, lines 1643--1655.

The tensor in standard form is read as in `PropChiral` and the trace formula
(`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`): the standard form of `𝒰` has
gates on the two-site block `𝒰₂`, and the gates of `𝒰_k` are those of a standard form of
`(𝒰_k)₂`. Time-reversal invariance is self-adjointness of the operators of `𝒰₂` on rings of an
even number of two-site blocks, the hypothesis of `PropChiral` (lines 1201--1252), with lengths
counted as in `docs/paper-gaps/mpu_standard_form_parity_gap.tex`. The gates of each blocking are
supplied: the statement says "let the blocked MPU `𝒰_k` be described by `u⁽ᵏ⁾`, `v⁽ᵏ⁾`", and the
proof chooses them freely by Proposition `prop:sigma-well-defined` (lines 1657--1658).

**Local fix (proof route):** In
`TwoSiteStandardFormData.timeReversalSign_blocking_parity`, the source proves
the identity by choosing the gates
`u⁽ᵏ⁾ = (1 ⊗ v^{⊗(k-1)} ⊗ 1) u^{⊗k}`, `v⁽ᵏ⁾ = 1^{⊗(k-1)} ⊗ v ⊗ 1^{⊗(k-1)}` and unwinding the
local relations, `σ⁽ᵏ⁾ = σ⁽¹⁾ ζ^{k-1}` (lines 1657--1732). Here the sign of every standard form
is identified with the intrinsic trace of the blocked periodic operators
(`TwoSiteStandardFormData.timeReversalSign_eq_intrinsic`), and the odd and even pattern is the
intrinsic blocking parity `IsMPU.intrinsic_blocking_trace_parity`. Statement and hypotheses are
the source's. Documented in `docs/paper-gaps/mpu_time_reversal_blocking_parity_route.tex`.

## Main results

* `MPOTensor.intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq`: equal positive-length periodic
  families have equal blocked intrinsic traces.
* `MPOTensor.IsMPU.intrinsic_blocking_trace_parity`: intrinsic blocking parity for any
  positive-dimensional time-reversal-invariant MPU.
* `MPOTensor.intrinsicTimeReversalSign_reindexPhysical`: the intrinsic trace sign is unchanged by
  a sitewise relabelling of the physical index.
* `MPOTensor.TwoSiteStandardFormData.timeReversalSign_blocking_parity`: the proposition.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

section IntrinsicBlockingParity

variable {α : Type*} [Fintype α] [DecidableEq α] {D E : ℕ}

/-- Equal positive-length periodic families have equal intrinsic traces at
every positive physical blocking, even at different bond dimensions. The
actual blocked periodic operators are the same reindexing of length `2*k`.
No equality at length zero or bond-space identification is asserted.

Source: arXiv:1703.09188, canonical replacement and
`prop:sigma-well-defined`, lines 319--356 and 1613--1631. -/
theorem intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq
    {U : MPTensor (α × α) (Fin D)} {V : MPTensor (α × α) (Fin E)}
    (hEq : ∀ N : ℕ, 0 < N → mpo U N = mpo V N) (k : ℕ) (hk : 0 < k) :
    intrinsicTimeReversalSign (U.blockOp k) =
      intrinsicTimeReversalSign (V.blockOp k) := by
  apply intrinsicTimeReversalSign_eq_of_mpo_two_eq
  rw [mpo_blockOp, mpo_blockOp, hEq (2 * k) (Nat.mul_pos (by omega) hk)]

/-- Intrinsic time-reversal blocking parity for any positive-dimensional
MPU with actual adjoint symmetry on every even ring. Canonical replacement
and all spectral data are derived internally; there is no canonical,
full-support, simplicity, source-factor, local-certificate or stabilization
premise on the input tensor.

Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1643--1733,
using canonical replacement from lines 319--356. This gives the intrinsic
numerical parity identities, not the printed blocked-gate construction. -/
theorem IsMPU.intrinsic_blocking_trace_parity
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo U N = (mpo U N)ᴴ) :
    ∀ k : ℕ, 0 < k →
      (Odd k → intrinsicTimeReversalSign (U.blockOp k) =
        intrinsicTimeReversalSign U) ∧
      (Even k → intrinsicTimeReversalSign (U.blockOp k) =
        intrinsicTimeReversalSign (U.blockOp 2)) := by
  obtain ⟨Dred, _, V, hV, _, hMpo⟩ := hU.exists_reduced_cfii_representative
  have hEq : ∀ N : ℕ, 0 < N → mpo U N = mpo V N :=
    fun N hN ↦ (hMpo N hN).symm
  have hTRV : ∀ N : ℕ, 1 < N → Even N → mpo V N = (mpo V N)ᴴ := by
    intro N hN heven
    simpa only [hMpo N (Nat.zero_lt_of_lt hN)] using hTR N hN heven
  have hfirst : intrinsicTimeReversalSign U = intrinsicTimeReversalSign V :=
    intrinsicTimeReversalSign_eq_of_mpo_two_eq (hEq 2 (by omega))
  have hsecond := intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq hEq 2 (by omega)
  intro k hk
  have hblocked := intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq hEq k hk
  constructor
  · intro hodd
    exact hblocked.trans ((hV.intrinsic_blocking_trace_eq_of_odd hTRV k hk hodd).trans
      hfirst.symm)
  · intro heven
    exact hblocked.trans ((hV.intrinsic_blocking_trace_eq_of_even hTRV k hk heven).trans
      hsecond.symm)

end IntrinsicBlockingParity

/-- The intrinsic trace sign is unchanged by a sitewise relabelling of the physical index: the
exchange of the two sites commutes with the same relabelling on both.

Source: arXiv:1703.09188, `eq:sigma-from-trace` and `prop:sigma-well-defined`,
lines 1595--1631. -/
theorem intrinsicTimeReversalSign_reindexPhysical
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {D : ℕ}
    (e : β ≃ α) (W : MPTensor (α × α) (Fin D)) :
    intrinsicTimeReversalSign (reindexPhysical e W) = intrinsicTimeReversalSign W := by
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e
  rw [intrinsicTimeReversalSign, intrinsicTimeReversalSign, hcard,
    timeReversalPeriodicTrace, timeReversalPeriodicTrace, mpo_reindexPhysical]
  let P : β × β ≃ α × α := Equiv.prodCongr e e
  have hS : (pairSwapMatrix : Matrix (β × β) (β × β) ℂ) =
      Matrix.reindex P.symm P.symm (pairSwapMatrix : Matrix (α × α) (α × α) ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pairSwapMatrix_apply, P,
      Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map, EmbeddingLike.apply_eq_iff_eq]
  have hM : Matrix.reindex (finTwoArrowEquiv β) (finTwoArrowEquiv β)
      (Matrix.reindex (reindexPhysicalConfigEquiv 2 e).symm (reindexPhysicalConfigEquiv 2 e).symm
        (mpo W 2)) =
      Matrix.reindex P.symm P.symm
        (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) (mpo W 2)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, P, Equiv.prodCongr_symm,
      Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map]
    congr 1 <;> funext t <;> fin_cases t <;> rfl
  rw [hM]
  congr 1
  set X := Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) (mpo W 2)
  calc Matrix.trace (pairSwapMatrix * Matrix.reindex P.symm P.symm X)
      = Matrix.trace (Matrix.reindex P.symm P.symm pairSwapMatrix *
          Matrix.reindex P.symm P.symm X) := by rw [← hS]
    _ = Matrix.trace (Matrix.reindex P.symm P.symm (pairSwapMatrix * X)) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    _ = Matrix.trace (pairSwapMatrix * X) := Matrix.trace_reindex _ _

/-- **Blocking parity of the time-reversal sign.** Let `𝒰 = V` be a time-reversal-invariant MPU in
standard form described by `u`, `v`: the two-site block `V₂` carries standard-form data with
gates `u`, `v`, and the operators of `V₂` are self-adjoint on rings of an even number of
two-site blocks. For a blocking length `k > 0`, let the blocked MPU `𝒰_k` be described by
`u⁽ᵏ⁾`, `v⁽ᵏ⁾`, gates of a standard form of the two-site block of `V_k`, and let `u⁽²⁾`, `v⁽²⁾`
describe `𝒰₂`. With `σ⁽ᵏ⁾` the sign obtained from `u⁽ᵏ⁾` and `v⁽ᵏ⁾` by equation
`UUdaggertrick-2`,
`σ⁽ᵏ⁾ = σ⁽¹⁾` for odd `k` and `σ⁽ᵏ⁾ = σ⁽²⁾` for even `k`. No equality of `σ⁽¹⁾` and `σ⁽²⁾` is
asserted.

The time-reversal hypothesis is that of `PropChiral` (arXiv:1703.09188, lines 1201--1252), on
rings counted in two-site blocks (`docs/paper-gaps/mpu_standard_form_parity_gap.tex`). It
concerns `V₂`, not `V`: self-adjointness at every even number of original sites is a stronger
hypothesis, and under it all the signs `σ⁽ᵏ⁾` would agree with `σ⁽¹⁾`.

The proof follows the route recorded in the module docstring.

Source: arXiv:1703.09188, Proposition `prop:sigma1-and-sigma2-equal`, lines 1643--1655, with
the free choice of the blocked gates at lines 1657--1658. -/
theorem TwoSiteStandardFormData.timeReversalSign_blocking_parity
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r ℓ₂ r₂ ℓₖ rₖ : ℕ}
    {V : MPTensor (α × α) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData (V.blockOp 2) u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ)
    {u₂ : Matrix (Fin ℓ₂ × Fin r₂) ((Fin 2 → α) × (Fin 2 → α)) ℂ}
    {v₂ : Matrix ((Fin 2 → α) × (Fin 2 → α)) (Fin r₂ × Fin ℓ₂) ℂ}
    (S₂ : TwoSiteStandardFormData ((V.blockOp 2).blockOp 2) u₂ v₂)
    (k : ℕ) (hk : 0 < k)
    {uₖ : Matrix (Fin ℓₖ × Fin rₖ) ((Fin k → α) × (Fin k → α)) ℂ}
    {vₖ : Matrix ((Fin k → α) × (Fin k → α)) (Fin rₖ × Fin ℓₖ) ℂ}
    (Sₖ : TwoSiteStandardFormData ((V.blockOp k).blockOp 2) uₖ vₖ) :
    (Odd k → timeReversalSign uₖ vₖ = timeReversalSign u v) ∧
      (Even k → timeReversalSign uₖ vₖ = timeReversalSign u₂ v₂) := by
  have : Nonempty α := S.phys_nonempty
  have : NeZero D := ⟨S.bond_pos.ne'⟩
  have hMPU : IsMPU (V.blockOp 2) := TwoSiteStandardFormData.isMPU _ _ _ S
  -- Every sign is an intrinsic trace of a direct blocking of `V`.
  have hblock : ∀ n : ℕ, intrinsicTimeReversalSign ((V.blockOp 2).blockOp n) =
      intrinsicTimeReversalSign (V.blockOp (2 * n)) := fun n ↦ by
    rw [← reindexPhysical_nestedBlockEquiv_blockOp_blockOp V (p := 2 * n) (m := 2) (e := n) rfl,
      intrinsicTimeReversalSign_reindexPhysical]
  have hsign : ∀ (n : ℕ) {ℓn rn : ℕ}
      {a : Matrix (Fin ℓn × Fin rn) ((Fin n → α) × (Fin n → α)) ℂ}
      {b : Matrix ((Fin n → α) × (Fin n → α)) (Fin rn × Fin ℓn) ℂ},
      TwoSiteStandardFormData ((V.blockOp n).blockOp 2) a b →
        timeReversalSign a b = intrinsicTimeReversalSign (V.blockOp (2 * n)) := by
    intro n _ _ a b T
    rw [T.timeReversalSign_eq_intrinsic, ← reindexPhysical_blockOp_two_blockOp_two_mul V n,
      intrinsicTimeReversalSign_reindexPhysical]
  have hfirst : timeReversalSign u v = intrinsicTimeReversalSign (V.blockOp 2) :=
    S.timeReversalSign_eq_intrinsic
  obtain ⟨hodd, heven⟩ := hMPU.intrinsic_blocking_trace_parity hTR k hk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hsign k Sₖ, ← hblock k, hodd h, hfirst]
  · rw [hsign k Sₖ, ← hblock k, heven h, hblock 2, hsign 2 S₂]

end MPOTensor
