/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Transfer.Spectrum.PrimitiveOverlap
public import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapInjective
public import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
public import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Shared gauge-phase lemmas for MPS tensors

Gauge-phase equivalent tensors have matrix product vectors that differ by the powers of the phase.
Conversely, a gauge-phase relation is recovered from overlaps that do not decay: for irreducible
left-canonical tensors, matrix product vectors that agree up to phases force the tensors to be
related by an invertible gauge and a phase.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Kraus

namespace MPSTensor

section GaugePhase

variable {α : Type*} [Fintype α] {D : ℕ}

omit [Fintype α] in
/-- If `B i = ζ • (X * A i * X⁻¹)` then `mpv B σ = ζ^N * mpv A σ`. -/
theorem mpv_eq_pow_mul_of_gaugePhase
    (A B : MPTensor α (Fin D))
    (X : GL (Fin D) ℂ) (ζ : ℂ)
    (hX :
      ∀ i : α,
        B i =
          ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
            ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ∀ (N : ℕ) (σ : Fin N → α), mpv B σ = ζ ^ N * mpv A σ := by
  intro N σ
  rw [mpv, coeff, evalWord_gaugePhase X ζ hX, Matrix.trace_smul, Kraus.trace_conj_eq,
    List.length_ofFn, smul_eq_mul, mpv, coeff]

omit [Fintype α] in
/-- The phase identity `mpv B σ = ζ ^ N * mpv A σ` for a gauge-phase relation across an
identification `D₁ = D₂` of bond dimensions. -/
theorem mpv_eq_pow_mul_of_cast_gaugePhase {D₁ D₂ : ℕ} (h : D₁ = D₂)
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {X : GL (Fin D₂) ℂ} {ζ : ℂ}
    (hX : ∀ i, B i = ζ • ((X : Matrix (Fin D₂) (Fin D₂) ℂ) *
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) A) i *
      ((X⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ)))
    {N : ℕ} (σ : Fin N → α) : mpv B σ = ζ ^ N * mpv A σ := by
  subst h
  exact mpv_eq_pow_mul_of_gaugePhase A B X ζ hX N σ

/-- If at length `N` the matrix-product amplitudes of `B1` and `B2` are `ζ1 ^ N` and `ζ2 ^ N`
times those of `A`, then the overlap of `B1` with `B2` is `(ζ1 * conj ζ2) ^ N` times the
self-overlap of `A`. -/
theorem mpvOverlap_cross_scale_of_mpv_eq_pow_mul
    {D D1 D2 N : ℕ} {A : MPTensor α (Fin D)} {B1 : MPTensor α (Fin D1)} {B2 : MPTensor α (Fin D2)}
    {ζ1 ζ2 : ℂ}
    (hmpv1 : ∀ σ : Fin N → α, mpv B1 σ = ζ1 ^ N * mpv A σ)
    (hmpv2 : ∀ σ : Fin N → α, mpv B2 σ = ζ2 ^ N * mpv A σ) :
    mpvOverlap B1 B2 N = (ζ1 * star ζ2) ^ N * mpvOverlap A A N := by
  simp only [mpvOverlap, hmpv1, hmpv2, star_mul, star_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- If at length `N` the matrix-product amplitudes of `B` are `ζ ^ N` times those of `A`, then
the overlap of `A` with `B` is `(conj ζ) ^ N` times the self-overlap of `A`. -/
theorem mpvOverlap_eq_star_pow_mul_self_of_mpv_eq_pow_mul
    {D D' N : ℕ} {A : MPTensor α (Fin D)} {B : MPTensor α (Fin D')} {ζ : ℂ}
    (hmpv : ∀ σ : Fin N → α, mpv B σ = ζ ^ N * mpv A σ) :
    mpvOverlap A B N = (star ζ) ^ N * mpvOverlap A A N := by
  simpa using mpvOverlap_cross_scale_of_mpv_eq_pow_mul (ζ1 := 1) (fun σ => by simp) hmpv

/-- If the matrix-product amplitudes of `B` are `ζ ^ N` times those of `A` at every positive
length `N`, and the self-overlaps of `A` and `B` have the same nonzero limit in norm, then `ζ`
has unit norm: the quotient of the self-overlaps is `‖ζ‖ ^ (2 * N)`, which tends to one only if
`‖ζ‖ = 1`. -/
theorem norm_eq_one_of_mpv_eq_pow_mul
    {D D' : ℕ} {A : MPTensor α (Fin D)} {B : MPTensor α (Fin D')} {ζ : ℂ}
    {r : ℝ} (hr : r ≠ 0)
    (hAA : Filter.Tendsto (fun N => ‖mpvOverlap A A N‖) Filter.atTop (nhds r))
    (hBB : Filter.Tendsto (fun N => ‖mpvOverlap B B N‖) Filter.atTop (nhds r))
    (hmpv : ∀ N : ℕ, 0 < N → ∀ σ : Fin N → α, mpv B σ = ζ ^ N * mpv A σ) :
    ‖ζ‖ = 1 := by
  have hPow : Filter.Tendsto (fun N => (‖ζ‖ ^ 2) ^ N) Filter.atTop (nhds 1) := by
    refine ((tendsto_div_nhds_one_iff_eq₀ hBB hAA hr).2 rfl).congr' ?_
    filter_upwards [hAA.eventually_ne hr, Filter.eventually_gt_atTop 0] with N hN hNpos
    rw [mpvOverlap_cross_scale_of_mpv_eq_pow_mul (hmpv N hNpos) (hmpv N hNpos), norm_mul,
      norm_pow, norm_mul, norm_star, ← sq, mul_div_cancel_right₀ _ hN]
  have hsq : ‖ζ‖ ^ 2 = 1 := by
    have hsucc := hPow.const_mul (‖ζ‖ ^ 2)
    simp_rw [← pow_succ', mul_one] at hsucc
    exact tendsto_nhds_unique hsucc (hPow.comp (Filter.tendsto_add_atTop_nat 1))
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).1 hsq

section OverlapGauge

variable [NeZero D]

/-! ## Gauge-phase equivalence from unit-modulus overlap -/

/-- **Bond-dimension equality from a non-decaying rectangular overlap.**

Source: arXiv:1606.00608, Lemma `equalMPS`, statement lines 1080--1091 and
proof lines 1093--1117.  Two irreducible trace-preserving tensors whose
rectangular MPV overlap has norm tending to one have equal bond dimensions.
Indeed, distinct bond dimensions would force the same overlap to tend to zero.

This is the bond-dimension part of the source lemma, separated from the
same-dimension gauge recovery below.  The relation to the full source statement
is recorded in `docs/paper-gaps/cpsv16_equalMPS_gauge_phase_gap.tex`. -/
theorem dim_eq_of_mpvOverlap_norm_tendsto_one_of_irreducible_TP
    {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hA_irr : Kraus.IsIrreducibleFamily A)
    (hB_irr : Kraus.IsIrreducibleFamily B)
    (hA_norm : ∑ i : α, (A i)ᴴ * A i = 1)
    (hB_norm : ∑ i : α, (B i)ᴴ * B i = 1)
    (hOverlap :
      Filter.Tendsto (fun N => ‖mpvOverlap A B N‖) Filter.atTop (nhds (1 : ℝ))) :
    D₁ = D₂ := by
  by_contra hdim
  have hzero :
      Filter.Tendsto (fun N => mpvOverlap A B N) Filter.atTop
        (nhds (0 : ℂ)) :=
    mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP
      A B hA_irr hB_irr hA_norm hB_norm hdim
  have hnorm_zero :
      Filter.Tendsto (fun N => ‖mpvOverlap A B N‖) Filter.atTop
        (nhds (0 : ℝ)) := by
    simpa using hzero.norm
  exact one_ne_zero (tendsto_nhds_unique hOverlap hnorm_zero)

/-- **Spectral radius lower bound from unit-modulus overlap.**

Source: arXiv:1606.00608, proof of Lemma equalMPS, lines 1093-1117.
This is the spectral-radius step inside the proof: if the modulus of the
overlap tends to `1`, the cross-transfer spectral radius is at least `1`.

The proof is the contrapositive of
`mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one`: if the
spectral radius were strictly less than `1`, the overlap (and hence its
modulus) would tend to `0`, contradicting the hypothesis.

The proof uses the rectangular overlap-decay theorem
`mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one`, whose proof rests on the
mixed-transfer trace identity, with no proportionality hypothesis required. -/
theorem mixedTransferSpectralRadius_ge_one_of_mpvOverlap_norm_tendsto_one
    (A B : MPTensor α (Fin D))
    (hOverlap :
      Filter.Tendsto (fun N => ‖mpvOverlap A B N‖) Filter.atTop
        (nhds (1 : ℝ))) :
    1 ≤ Kraus.mixedMapSpectralRadius A B := by
  by_contra hlt
  push Not at hlt
  have hzero :
      Filter.Tendsto (fun N => mpvOverlap A B N) Filter.atTop
        (nhds (0 : ℂ)) :=
    mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one
      (A := A) (B := B) hlt
  have hnorm_zero :
      Filter.Tendsto (fun N => ‖mpvOverlap A B N‖) Filter.atTop
        (nhds (0 : ℝ)) := by
    simpa using hzero.norm
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique hOverlap hnorm_zero
  exact one_ne_zero h01

/-- **Gauge-phase equivalence from unit-modulus overlap.**

Source: arXiv:1606.00608, Lemma equalMPS, statement lines 1080-1091 and
proof lines 1093-1117. If two
irreducible trace-preserving (left-canonical) blocks of the same bond
dimension have asymptotically unit-modulus overlap, then they are
gauge-phase equivalent.

This is the **proportionality-free** version of the gauge recovery — the
counterpart to the proportionality-based gauge recovery
without the extra `NonzeroProportionalMPV₂` hypothesis. The proof uses the
cross-transfer-matrix spectral radius (computed via
`mixedTransferSpectralRadius_ge_one_of_mpvOverlap_norm_tendsto_one`)
together with the rigidity theorem
`modulus_one_eigenvalue_implies_gauge_of_irreducible_TP`.

**Scope restriction (same bond dimension):** this theorem proves the gauge
recovery for two tensors of a common bond dimension `D`. The source Lemma
equalMPS additionally concludes `D_a = D_b` in the unit-overlap case; that
bond-dimension matching follows from the rectangular overlap-decay theorem
`mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP` (distinct bond dimensions
force the overlap to decay, so a non-decaying overlap forces equal dimensions),
which is applied directly where blocks of differing dimension arise. Documented
in `docs/paper-gaps/cpsv16_equalMPS_gauge_phase_gap.tex`. -/
theorem gaugePhaseEquiv_of_overlap_norm_tendsto_one_of_irreducible_TP
    (A B : MPTensor α (Fin D))
    (hA_irr : Kraus.IsIrreducibleFamily A)
    (hB_irr : Kraus.IsIrreducibleFamily B)
    (hA_norm : ∑ i : α, (A i)ᴴ * A i = 1)
    (hB_norm : ∑ i : α, (B i)ᴴ * B i = 1)
    (hOverlap :
      Filter.Tendsto (fun N => ‖mpvOverlap A B N‖) Filter.atTop (nhds (1 : ℝ))) :
    GaugePhaseEquiv A B :=
  modulus_one_eigenvalue_implies_gauge_of_irreducible_TP
    A B hA_irr hB_irr hA_norm hB_norm
    (mixedTransferSpectralRadius_ge_one_of_mpvOverlap_norm_tendsto_one
      (A := A) (B := B) hOverlap)

end OverlapGauge

/-! ### `GaugePhaseEquiv` across an equality of bond dimensions -/

omit [Fintype α] in
/-- Symmetry of `GaugePhaseEquiv` across a bond-dim cast: if the cast
maps the *right-hand* tensor into the *left-hand* space, then we may
flip both the cast direction and the equivalence direction.

The two forms are mathematically the same statement (after eliminating
the cast by `subst`), but the cast routing differs at the term level,
so we record this as an explicit auxiliary lemma. -/
theorem gaugePhaseEquiv_swap_cast {D₁ D₂ : ℕ}
    (h : D₁ = D₂) {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hGP : GaugePhaseEquiv (cast (congr_arg (fun n => MPTensor α (Fin n)) h.symm) B) A) :
    GaugePhaseEquiv (cast (congr_arg (fun n => MPTensor α (Fin n)) h) A) B := by
  subst h
  exact hGP.symm

end GaugePhase

end MPSTensor
