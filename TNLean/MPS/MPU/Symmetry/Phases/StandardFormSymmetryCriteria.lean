/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Index.Index
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
import TNLean.MPS.MPU.Symmetry.TimeReversal.SuppliedTimeReversalCriterion
import TNLean.MPS.MPU.Symmetry.Transposition.SuppliedTranspositionCriterion
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormSourceCuts

/-!
# Local criteria for time reversal and transposition in standard form

Definition `SF` of CPSV17 defines the standard form of the two-site block
`𝒱₂` of a simple tensor `𝒱`, written in the canonical form II assumed
throughout Section III of the source (lines 350--356). Its gates come from
the source cuts of `𝒱`, normalized at the canonical right fixed point `ρ`
(lines 482--543). The two-site block of such a tensor is again in canonical
form II, so the criteria for supplied standard forms of a canonical ambient
tensor apply to every standard form in the sense of the source. The statements
below are therefore the source propositions, for any choice of the factors in
the standard form of `𝒱₂`; the construction of such a standard form for every
simple MPU is `MPOTensor.IsMPUSimple.exists_reduced_twoSiteStandardFormData`.

**Local fix (standard form of the canonical representative):** a tensor in
standard form is read as the two-site block of a simple tensor in canonical
form II, following the source's standing convention (line 326) and its
explicit "not necessarily in CF" qualifiers elsewhere (lines 710--747, 871,
1349). See `docs/paper-gaps/mpu_standard_form_canonical_convention.tex`.

**Length convention.** From line 1209 on, the source places two spins on each
site of the standard-form chain. The symmetry hypotheses are therefore stated
for `mpo (V.blockOp 2) N` at even `N`, that is, at original chain lengths
divisible by four, exactly as in the source propositions. They say nothing
about original lengths `2 mod 4`. For example, the one-site tensor `e^{iπ/4}·1`
has gates `u = i·1`, `v = 1` satisfying `UUdaggertrick` with `σ = -1`, while its
original length-two operator `i·1` is not self-adjoint. For the reading of
standard-form lengths see `docs/paper-gaps/mpu_standard_form_parity_gap.tex`.
Both symmetries force the source ranks of `𝒱` to equal the physical dimension,
so the index vanishes.

## Main results

* `MPOTensor.IsMPUCanonicalFormII.standardForm_even_timeReversal_iff`:
  Proposition `PropChiral`.
* `MPOTensor.IsMPUCanonicalFormII.standardForm_even_transposition_iff`:
  Proposition `prop:local-char-transposition`.
* `MPOTensor.IsMPUCanonicalFormII.index_eq_zero_of_standardForm_even_mpo_eq_adjoint`
  and `MPOTensor.IsMPUCanonicalFormII.index_eq_zero_of_standardForm_even_mpo_eq_transpose`:
  the zero-index observations preceding the two propositions.

## References

* arXiv:1703.09188, Definition `SF`, lines 603--622; Proposition `PropChiral`,
  lines 1196--1252; Proposition `prop:local-char-transposition`, lines
  1256--1288.

## The time-reversal sign of a standard form

For a time-reversal-invariant MPU in standard form, Proposition `PropChiral`
provides a unitary `x` and a sign `σ = ±1` with
`v₂₃ (u₁₂ ⊗ u₃₄) = σ (x₁₂ ⊗ x₃₄†) v₂₃†`. The normalized four-spin trace
`d⁻² tr[𝕊₁₂,₃₄ v₂₃ u₁₂ u₃₄ v₂₃]` recovers that sign. Here the local relation
is a consequence of the global symmetry, not a hypothesis. As in
`MPOTensor.IsMPUCanonicalFormII.standardForm_even_timeReversal_iff`, `N` counts
two-spin sites of the standard-form chain; see
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`. A standard form is that of
the two-site block of a canonical tensor, as recorded in
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`.

### Main results

* `MPOTensor.IsMPUCanonicalFormII.standardForm_timeReversalSign`: the lemma
  containing `eq:sigma-from-trace`.

### References

* arXiv:1703.09188, `UUdaggertrick-2` and the lemma containing
  `eq:sigma-from-trace`, lines 1585--1611.
-/

@[expose] public section

section

open scoped Matrix Kronecker

namespace MPOTensor

namespace IsMPUCanonicalFormII

variable {d D : ℕ} {V : MPOTensor d D}

/-- A simple tensor in canonical form II whose right source rank is the
physical dimension has index zero. Source: arXiv:1703.09188, Definition
`def:index` and the formulas following it, lines 681--688. -/
theorem index_eq_zero_of_rightRank_eq_phys (hV : IsMPUCanonicalFormII V)
    (hsimple : IsMPUSimple V) (hr : r[V] = d) : hV.index = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.neZero_phys.out
  have hS : IsMPUSimple (V.blockOp 1) := by
    rw [blockOp_one_eq_reindexPhysical]
    exact hsimple.reindexPhysical _
  have h := hV.index_eq_logb_rightRank_div Nat.one_pos hS
  rw [blockOp_one_eq_reindexPhysical, rightRank_reindexPhysical, Fintype.card_fin,
    hr, pow_one, div_self hd, Real.logb_one] at h
  exact h

/-- Time-reversal invariance of the standard form at every even length forces
the index of the simple canonical tensor to vanish. Source: arXiv:1703.09188,
the discussion preceding Proposition `PropChiral`, lines 1199--1207. -/
theorem index_eq_zero_of_standardForm_even_mpo_eq_adjoint
    (hV : IsMPUCanonicalFormII V) (hsimple : IsMPUSimple V)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ) :
    hV.index = 0 :=
  hV.index_eq_zero_of_rightRank_eq_phys hsimple
    (by simpa only [Fintype.card_fin] using
      (hV.sourceRanks_eq_phys_of_standardForm_even_mpo_eq_adjoint hsimple hTR).1)

/-- Transposition invariance of the standard form at every even length forces
the index of the simple canonical tensor to vanish. Source: arXiv:1703.09188,
the discussion preceding Proposition `prop:local-char-transposition`, lines
1258--1263. -/
theorem index_eq_zero_of_standardForm_even_mpo_eq_transpose
    (hV : IsMPUCanonicalFormII V) (hsimple : IsMPUSimple V)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᵀ) :
    hV.index = 0 :=
  hV.index_eq_zero_of_rightRank_eq_phys hsimple
    (by simpa only [Fintype.card_fin] using
      ((hV.twoSiteStandardFormData hsimple).intermediateRanks_eq_phys_of_even_mpo_eq_transpose
        (hV.blockOp 2 (by decide)) hTR).1)

/-- **Local characterization of time reversal.** Let `u, v` be the gates of a
standard form of the two-site block of a tensor in canonical form II. The
generated MPU satisfies `U⁽ᴺ⁾ = U⁽ᴺ⁾†` for every even `N` if and only if the
intermediate dimensions equal the physical dimension and, in these
coordinates, there are a unitary `x` and a sign `σ = ±1` with
`(1 ⊗ v₂₃ ⊗ 1)(u₁₂ ⊗ u₃₄) = σ (x₁₂ ⊗ x₃₄†)(1 ⊗ v₂₃† ⊗ 1)`.
The rank equalities are part of the conclusion of the forward direction.

Source: arXiv:1703.09188, Proposition `PropChiral`, equation `UUdaggertrick`,
lines 1214--1225, with proof at lines 1230--1252. -/
theorem standardForm_even_timeReversal_iff
    {ℓ r : ℕ} (hV : IsMPUCanonicalFormII V)
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData (V.blockOp 2) u v) :
    (∀ N : ℕ, 1 < N → Even N →
        mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ) ↔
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
  S.even_timeReversal_iff_exists_certificate (hV.blockOp 2 (by decide))

/-- **Local characterization of transposition.** Let `u, v` be the gates of a
standard form of the two-site block of a tensor in canonical form II. The
generated MPU satisfies `U⁽ᴺ⁾ = U⁽ᴺ⁾ᵀ` for every even `N` if and only if the
intermediate dimensions equal the physical dimension and, in these
coordinates, there are a unitary `x` and a real `φ` with
`(1 ⊗ v₂₃ ⊗ 1)(u₁₂ ⊗ u₃₄) = e^{iφ} (x₁₂ ⊗ x₃₄ᵀ)(1 ⊗ v₂₃ᵀ ⊗ 1)`.

Source: arXiv:1703.09188, Proposition `prop:local-char-transposition`,
equation `UUtransposetrick`, lines 1266--1276, with proof at lines
1278--1283. -/
theorem standardForm_even_transposition_iff
    {ℓ r : ℕ} (hV : IsMPUCanonicalFormII V)
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData (V.blockOp 2) u v) :
    (∀ N : ℕ, 1 < N → Even N →
        mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᵀ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (φ : ℝ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          Complex.exp ((φ : ℂ) * Complex.I) •
            ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ := by
  refine ⟨S.exists_transposition_exponential_certificate (hV.blockOp 2 (by decide)), ?_⟩
  rintro ⟨hr, hl, φ, x, hlocal⟩
  refine (S.even_transposition_iff_exists_certificate (hV.blockOp 2 (by decide))).mpr
    ⟨hr, hl, Complex.exp ((φ : ℂ) * Complex.I), x, ?_, hlocal⟩
  rw [Complex.norm_exp_ofReal_mul_I]

end IsMPUCanonicalFormII

end MPOTensor

end

section

open scoped Matrix Kronecker

namespace MPOTensor

namespace IsMPUCanonicalFormII

variable {d D : ℕ} {V : MPOTensor d D}

/-- **Trace formula for the time-reversal sign.** Let `u, v` be the gates of a
standard form of the two-site block of a tensor in canonical form II, and
suppose the generated MPU satisfies `U⁽ᴺ⁾ = U⁽ᴺ⁾†` for every even `N`. Then the
intermediate dimensions equal the physical dimension and, in these
coordinates, the normalized trace `σ = d⁻² tr[𝕊₁₂,₃₄ v₂₃ u₁₂ u₃₄ v₂₃]` is a
sign, with a unitary `x` satisfying `v₂₃ (u₁₂ ⊗ u₃₄) = σ (x₁₂ ⊗ x₃₄†) v₂₃†`.
Any sign in such a relation equals this trace, by
`MPOTensor.TwoSiteStandardFormData.timeReversalSign_eq_of_local_relation`.

Source: arXiv:1703.09188, lemma containing `eq:sigma-from-trace`, lines
1595--1603, with proof at lines 1605--1611. -/
theorem standardForm_timeReversalSign
    {ℓ r : ℕ} (hV : IsMPUCanonicalFormII V)
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData (V.blockOp 2) u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      (timeReversalSign u₀ v₀ = 1 ∨ timeReversalSign u₀ v₀ = -1) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        timeReversalSign u₀ v₀ •
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  obtain ⟨hr, hl, σ, x, hσ, hlocal⟩ := (hV.standardForm_even_timeReversal_iff S).mp hTR
  have hsign := (S.reindexRanks (finCongr hl) (finCongr hr)).timeReversalSign_eq_of_local_relation
    x hlocal
  refine ⟨hr, hl, x, ?_, ?_⟩
  · rw [hsign]
    exact hσ
  · rw [hsign]
    exact hlocal

end IsMPUCanonicalFormII

end MPOTensor

end
