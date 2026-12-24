/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
public import TNLean.MPS.CanonicalForm.Definitions
public import QICLean.Kraus.MixedMap.Basic
import TNLean.MPS.CanonicalForm.BNT.Basic
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapInjective
import QICLean.Analysis.Order.ComplexPhasePositivity
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Separation of normal tensors

The self-overlap of each normal tensor tends to one. Two normal tensors have rectangular matrix
product vector overlap tending to zero, unless their bond dimensions agree and they are related by
an invertible gauge and a unit phase. In the latter case the overlap modulus tends to one, and the
matrix product vectors differ by the corresponding power of the phase at every length.

It follows that the matrix product vectors of finitely many normal tensors, no two of them related
by a gauge and a scalar, are linearly independent at all large lengths. This statement does not
change when a tensor is rescaled, so it holds for every normal tensor in the algebraic sense
(products of some length span the full matrix algebra), without a normalization of the transfer
map. Conversely, two normal tensors whose matrix product vectors are proportional at infinitely
many lengths are related by a gauge and a scalar.

## Main statements

* `IsNormalTensor.overlap_dichotomy`: both self-overlaps tend to one, and the cross-overlap tends
  to zero or has modulus tending to one with gauge-phase equivalence by a unit phase.
* `exists_eventually_linearIndependent_of_isNormal`: a finite family of normal tensors, pairwise
  not gauge-phase equivalent, is linearly independent at all large lengths.
* `exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul`: two normal tensors with proportional matrix
  product vectors at infinitely many lengths are gauge-phase equivalent.
* `exists_gauge_of_eventually_mpv_eq_pow_mul`: if the factor of proportionality is `ζ ^ N` at all
  large lengths, the scalar in the gauge relation is `ζ`.
* `isBasisOfNormalTensors_toTensorFromBlocks_iff`: normal tensors form a basis of normal tensors of
  their weighted direct sum exactly when no two of them are gauge-phase equivalent.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, Appendix A,
  Lemma A.2 (equalMPS) and Corollary A.3 (eqV), lines 1080--1132, and
  Proposition `prop:char-BNT`, lines 1135--1148.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] {D₁ D₂ : ℕ}

/-- **Overlap decay for normal tensors.** The overlap of two normal tensors that are not related
by a gauge and a scalar tends to zero.

Source: arXiv:1606.00608, Appendix A, Lemma A.2 (equalMPS), lines 1080--1117. -/
theorem _root_.MPTensor.IsNormalTensor.mpvOverlap_tendsto_zero
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    Tendsto (fun N ↦ mpvOverlap A B N) atTop (nhds 0) := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  obtain ⟨σA, _, _, hTPA, hGaugeA, _, hIrrA⟩ := hA.exists_tpGauge
  obtain ⟨σB, _, _, hTPB, hGaugeB, _, hIrrB⟩ := hB.exists_tpGauge
  have hOverlap : ∀ N, mpvOverlap (Kraus.tpGauge A σA) (Kraus.tpGauge B σB) N =
      mpvOverlap A B N := fun N ↦ Finset.sum_congr rfl fun w _ ↦ by
    rw [GaugeEquiv.sameMPV hGaugeA N w, GaugeEquiv.sameMPV hGaugeB N w]
  refine Tendsto.congr hOverlap ?_
  by_cases hdim : D₁ = D₂
  · exact mpvOverlap_tendsto_zero_of_not_gaugePhaseEquiv_cast_left_of_irreducible_TP
      hdim _ _ hIrrA hIrrB hTPA hTPB fun h ↦ hNot hdim
        ((gaugePhaseEquiv_cast_congr rfl rfl hdim hGaugeA.toGaugePhaseEquiv
          hGaugeB.toGaugePhaseEquiv).2 h)
  · exact mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP _ _ hIrrA hIrrB hTPA hTPB hdim

/-- For normal tensors that are not equal up to a gauge and a scalar, the mixed transfer map
vanishes if one of its multiples by a unit scalar is idempotent: the trace of the powers of the
mixed map is the overlap of the two vectors, which tends to zero, and the trace of an idempotent is
its rank (arXiv:1606.00608, lines 546--554 and 584). -/
theorem _root_.MPTensor.IsNormalTensor.mixedMapLM_eq_zero_of_isIdempotentElem_smul
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    {c : ℂ} (hc : ‖c‖ = 1) (hidem : IsIdempotentElem (c • Kraus.mixedMapLM A B)) :
    Kraus.mixedMapLM A B = 0 := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  refine (smul_eq_zero.mp (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem
    (norm_eq_zero.mp ?_))).resolve_left (Complex.ne_zero_of_norm_eq_one hc)
  refine tendsto_nhds_unique tendsto_const_nhds
    ((((hA.mpvOverlap_tendsto_zero hB hNot).comp (tendsto_add_atTop_nat 1)).norm.congr
      fun N ↦ ?_).trans_eq (by rw [norm_zero]))
  rw [Function.comp_apply, ← trace_mixedMapLM_rect_pow_eq_mpvOverlap, ← hidem.pow_succ_eq N,
    smul_pow, map_smul, norm_smul, norm_pow, hc, one_pow, one_mul]

/-- For normal tensors that are not equal up to a gauge and a scalar, an idempotent mixed transfer
map vanishes (arXiv:1606.00608, lines 546--554 and 584). -/
theorem _root_.MPTensor.IsNormalTensor.mixedMapLM_eq_zero_of_isIdempotentElem
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (hidem : IsIdempotentElem (Kraus.mixedMapLM A B)) : Kraus.mixedMapLM A B = 0 :=
  hA.mixedMapLM_eq_zero_of_isIdempotentElem_smul hB hNot norm_one (by rwa [one_smul])

/-- **Normal-tensor overlap dichotomy** (arXiv:1606.00608, Appendix A,
Lemma A.2 (equalMPS), lines 1080--1117).

For two normal tensors of positive, possibly different, bond dimensions, both self-overlaps tend
to one. Their rectangular overlap either tends to zero, or its modulus tends to one and the tensors
are related by an invertible gauge and a unit phase. -/
theorem _root_.MPTensor.IsNormalTensor.overlap_dichotomy
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B) :
    (Tendsto (fun N ↦ mpvOverlap A A N) atTop (nhds 1) ∧
      Tendsto (fun N ↦ mpvOverlap B B N) atTop (nhds 1)) ∧
        (Tendsto (fun N ↦ mpvOverlap A B N) atTop (nhds 0) ∨
          (Tendsto (fun N ↦ ‖mpvOverlap A B N‖) atTop (nhds (1 : ℝ)) ∧
            ∃ hdim : D₁ = D₂,
              ∃ X : GL (Fin D₂) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
                ∀ i, B i = ζ • ((X : Matrix (Fin D₂) (Fin D₂) ℂ) *
                  (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) i *
                  (↑(X⁻¹) : Matrix (Fin D₂) (Fin D₂) ℂ)))) := by
  refine ⟨⟨hA.selfOverlap_tendsto_one, hB.selfOverlap_tendsto_one⟩, ?_⟩
  by_cases h : ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B
  · obtain ⟨hdim, X, ζ, _, hrel⟩ := h
    have hζ : ‖ζ‖ = 1 := norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hA hB hdim hrel
    have hCross : ∀ N, ‖mpvOverlap A A N‖ = ‖mpvOverlap A B N‖ := fun N ↦ by
      rw [mpvOverlap_eq_star_pow_mul_self_of_mpv_eq_pow_mul
        (fun _ ↦ mpv_eq_pow_mul_of_cast_gaugePhase hdim hrel) N, norm_mul, norm_pow, norm_star,
        hζ, one_pow, one_mul]
    exact Or.inr ⟨(by simpa using hA.selfOverlap_tendsto_one.norm : Tendsto
      (fun N ↦ ‖mpvOverlap A A N‖) atTop (nhds (1 : ℝ))).congr hCross, hdim, X, ζ, hζ, hrel⟩
  · exact Or.inl (hA.mpvOverlap_tendsto_zero hB (not_exists.1 h))

/-- **Exact phase alternative for normal tensors** (arXiv:1606.00608, Appendix A,
Corollary A.3 (eqV), lines 1121--1128).

For two normal tensors of positive, possibly different, bond dimensions, either the rectangular
overlap tends to zero, or their matrix product vectors differ at every length by a fixed unit phase
raised to that length. -/
theorem _root_.MPTensor.IsNormalTensor.mpv_phase_alternative
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B) :
    Tendsto (fun N ↦ mpvOverlap A B N) atTop (nhds 0) ∨
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ (N : ℕ) (σ : Fin N → α), mpv B σ = ζ ^ N * mpv A σ :=
  (hA.overlap_dichotomy hB).2.imp_right fun ⟨_, hdim, _, ζ, hζ, hrel⟩ ↦
    ⟨ζ, hζ, fun _ ↦ mpv_eq_pow_mul_of_cast_gaugePhase hdim hrel⟩

/-- Normal tensors which are not MPV-phase equivalent have asymptotically
vanishing overlap.

This is the contrapositive form of arXiv:1606.00608, Corollary `eqV`, lines
1121--1128. -/
theorem overlap_tendsto_zero_of_not_mpvBlockPhaseEquiv
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B)
    (hNot : ¬ MPVBlockPhaseEquiv A B) :
    Tendsto (fun N ↦ mpvOverlap A B N) atTop (nhds 0) :=
  (hA.mpv_phase_alternative hB).resolve_right fun ⟨ζ, hζ, hmpv⟩ ↦
    hNot ⟨ζ, Complex.ne_zero_of_norm_eq_one hζ, fun N _ σ ↦ hmpv N σ⟩

/-! ### Linear independence -/

omit [Fintype α] in
/-- **Eventual linear independence of normal tensors.** The matrix product vectors of finitely
many normal tensors, no two of them related by a gauge and a scalar, are linearly independent at
all large lengths. No normalization of the transfer maps is assumed: each tensor is replaced by a
multiple of itself in the left-canonical gauge, which multiplies its vectors by nonzero scalars.

This is the corollary to Lemma `equalMPS` at arXiv:1606.00608, lines 1121--1132. -/
theorem exists_eventually_linearIndependent_of_isNormal
    [Finite α] {ι : Type*} [Finite ι] {dim : ι → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : ι) → MPTensor α (Fin (dim k))) (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∃ N₀ : ℕ, ∀ N > N₀, LinearIndependent ℂ (fun k ↦ mpvState (A k) N) := by
  have : Fintype α := Fintype.ofFinite α
  choose B ζ hζ hGauge hMpv _ hB using
    fun k ↦ exists_leftCanonical_normalTensor_scale_of_isNormal (hNormal k)
  have hB' : BlocksNotGaugePhaseEquiv B :=
    hDistinct.of_gaugePhaseEquiv fun k ↦ (hGauge k).gaugePhaseEquiv_of_smul (hζ k)
  obtain ⟨N₀, h⟩ := eventually_atTop.1
    (eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal B
      (fun k ↦ (hB k).selfOverlap_tendsto_one)
      fun j k hjk ↦ (hB j).mpvOverlap_tendsto_zero (hB k) (hB' j k hjk))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [← LinearIndependent.units_smul_iff _ (fun k ↦ Units.mk0 (ζ k ^ N) (pow_ne_zero N (hζ k)))]
  convert h N hN.le using 1
  funext k
  ext σ
  exact (hMpv k N σ).symm

omit [Fintype α] in
/-- Two normal tensors whose matrix product vectors are proportional at infinitely many lengths
have the same bond dimension and are related by a gauge and a scalar. The factors of
proportionality are arbitrary, and the transfer maps need not be normalized.

Source: arXiv:1606.00608, Lemma `equalMPS`, lines 1080--1117, and Corollary `eqV`, lines
1121--1128. -/
theorem exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B)
    (h : ∃ᶠ N in atTop, ∃ c : ℂ, ∀ σ : Fin N → α, mpv B σ = c * mpv A σ) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  by_contra hNot
  let dim : Bool → ℕ := fun b ↦ cond b D₁ D₂
  let F : (b : Bool) → MPTensor α (Fin (dim b)) := fun b ↦ match b with
    | true => A
    | false => B
  have : ∀ b, NeZero (dim b) := by rintro (_ | _) <;> assumption
  obtain ⟨N₀, hLI⟩ := exists_eventually_linearIndependent_of_isNormal F
    (by rintro (_ | _) <;> assumption) (by
      rintro (_ | _) (_ | _) hjk hdim hG
      · exact hjk rfl
      · exact hNot ⟨hdim.symm, gaugePhaseEquiv_swap_cast hdim.symm hG⟩
      · exact hNot ⟨hdim, hG⟩
      · exact hjk rfl)
  obtain ⟨N, ⟨c, hc⟩, hN⟩ := (h.and_eventually (eventually_gt_atTop N₀)).exists
  have hstate : mpvState B N = c • mpvState A N := by ext σ; exact hc σ
  refine one_ne_zero (Fintype.linearIndependent_iff.1 (hLI N hN) (fun b ↦ cond b (-c) 1) ?_ false)
  rw [Fintype.sum_bool]
  change -c • mpvState A N + (1 : ℂ) • mpvState B N = 0
  rw [hstate, one_smul, neg_smul, neg_add_cancel]

omit [Fintype α] in
/-- Two normal tensors whose matrix product vectors satisfy
`V^{(N)}(B) = ζ ^ N • V^{(N)}(A)` at all large lengths satisfy `B i = ζ • (X * A i * X⁻¹)`
for an invertible `X`: the scalar in the gauge relation is `ζ`, since its powers agree with those
of `ζ` at two consecutive lengths at which the vector of `A` is nonzero.

Source: arXiv:1606.00608, Lemma `equalMPS`, lines 1080--1117, and Proposition
`prop:char-BNT`, lines 1135--1148. -/
theorem exists_gauge_of_eventually_mpv_eq_pow_mul [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) {ζ : ℂ}
    (h : ∀ᶠ N in atTop, ∀ σ : Fin N → α, mpv B σ = ζ ^ N * mpv A σ) :
    ∃ hdim : D₁ = D₂, ∃ X : GL (Fin D₂) ℂ, ∀ i,
      B i = ζ • ((X : Matrix (Fin D₂) (Fin D₂) ℂ) *
        (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) i *
        (↑(X⁻¹) : Matrix (Fin D₂) (Fin D₂) ℂ)) := by
  obtain ⟨hdim, X, η, hη, hrel⟩ := exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul hA hB
    (h.mono fun N hN ↦ ⟨ζ ^ N, hN⟩).frequently
  obtain ⟨N₀, hLI⟩ := exists_eventually_linearIndependent_of_isNormal (fun _ : Unit ↦ A)
    (fun _ ↦ hA) fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk
  have hpow : ∀ᶠ N in atTop, ζ ^ N = η ^ N := by
    filter_upwards [h, eventually_gt_atTop N₀] with N hN hN₀
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin N → α, mpv A σ ≠ 0 := by
      by_contra! hzero
      exact (hLI N hN₀).ne_zero () (by ext σ; simpa using hzero σ)
    exact mul_right_cancel₀ hσ
      ((hN σ).symm.trans (mpv_eq_pow_mul_of_cast_gaugePhase hdim hrel σ))
  obtain ⟨N, hN, hN'⟩ := (hpow.and ((tendsto_add_atTop_nat 1).eventually hpow)).exists
  have hζη : ζ = η := by
    rw [pow_succ, pow_succ, hN] at hN'
    exact mul_left_cancel₀ (pow_ne_zero N hη) hN'
  exact ⟨hdim, X, hζη ▸ hrel⟩

/-- MPV phase equivalence between normal tensors is realized letterwise by a
gauge and a nonzero scalar, after identifying their bond dimensions.

This is the grouping implication in arXiv:1606.00608, Lemma `equalMPS`
(lines 1080--1117) and Proposition `prop:char-BNT` (lines 1135--1148). -/
theorem MPVBlockPhaseEquiv.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
    {X : MPTensor α (Fin D₁)} {Y : MPTensor α (Fin D₂)}
    (hX : IsNormalTensor X) (hY : IsNormalTensor Y)
    (h : MPVBlockPhaseEquiv X Y) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv
        (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) X) Y := by
  have : NeZero D₁ := ⟨hX.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hY.bondDim_ne_zero⟩
  obtain ⟨ζ, _, hmpv⟩ := h
  exact exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul hX.isNormal hY.isNormal
    ((eventually_gt_atTop 0).mono fun N hN ↦ ⟨ζ ^ N, hmpv N hN⟩).frequently

/-- **Geometric proportionality scalar for two normal blocks.**

If two CPSV16 normal tensors generate matrix product vectors that are
eventually proportional by a nonzero scalar, then at every positive length
their proportionality may be chosen as the power of one fixed unit phase. The
bond dimensions may differ.

This theorem concerns the unit-phase part of the proportionality between
normalized normal blocks. It does not construct the positive geometric
rescaling needed to remove a length-dependent positive coefficient in
the commuting-form decomposition; the missing rescaling argument is
documented in `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

Source: CPSV16, Corollary eqV, lines 1121--1128, combined with the one-block
case of the proportionality hypothesis in Theorem thm1, lines 1167--1182;
see also arXiv:2011.12127, Theorem IV.4. -/
theorem _root_.MPTensor.EventuallyNonzeroProportionalMPV₂.exists_unit_phase_power_of_isNormalTensor
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hProp : EventuallyNonzeroProportionalMPV₂ A B)
    (hA : IsNormalTensor A) (hB : IsNormalTensor B) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ N : ℕ, 0 < N → ∀ σ : Fin N → α,
      mpv A σ = a ^ N * mpv B σ := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  obtain ⟨hdim, X, ζ, _, hrel⟩ := exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul
    hB.isNormal hA.isNormal (hProp.mono fun _ ⟨c, _, hc⟩ ↦ ⟨c, hc⟩).frequently
  exact ⟨ζ, norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hB hA hdim hrel,
    fun _ _ ↦ mpv_eq_pow_mul_of_cast_gaugePhase hdim hrel⟩

/-! ### Bases of normal tensors -/

/-- Eventual linear independence excludes gauge-phase-equivalent duplicate
members of a basis of normal tensors.

This is condition (ii) in the characterization of arXiv:1606.00608,
Proposition 2.7 (`prop:char-BNT`, lines 278--280 and 1137--1142). -/
theorem IsBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
    {β : Type*} [Fintype β] [DecidableEq β] {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α β} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩)) :
    BlocksNotGaugePhaseEquiv B := by
  intro j k hjk hdim hGPE
  obtain ⟨N₀, hLI⟩ := hBNT.eventually_li
  have hN := hLI (N₀ + 1) (by omega)
  obtain ⟨X, ζ, _hζ, hConj⟩ := hGPE
  have hState : ζ ^ (N₀ + 1) • mpvState (B j) (N₀ + 1) =
      mpvState (B k) (N₀ + 1) := by
    apply PiLp.ext
    intro σ
    simp only [PiLp.smul_apply, mpvState_apply, smul_eq_mul]
    rw [mpv_eq_pow_mul_of_cast_gaugePhase hdim hConj]
  have hPair : LinearIndepOn ℂ
      (fun l : Fin g => mpvState (B l) (N₀ + 1)) {j, k} :=
    hN.linearIndepOn {j, k}
  have hNot := (linearIndepOn_pair_iff _ hjk (hN.ne_zero j)).mp hPair
  exact hNot (ζ ^ (N₀ + 1)) hState

/-- **Bases of normal tensors of a weighted direct sum.** A finite family of normal tensors is a
basis of normal tensors of the weighted direct sum `⊕_k μ_k A_k` exactly when distinct members
are not gauge-phase equivalent; the weights are arbitrary.

The spanning clause is the block expansion `V^{(N)}(⊕_k μ_k A_k) = ∑_k μ_k^N V^{(N)}(A_k)`;
eventual linear independence is equivalent to gauge-phase separation by the corollary to
Lemma `equalMPS` and by condition (ii) of Proposition 2.7 of arXiv:1606.00608
(`prop:char-BNT`, lines 271--280 and 1121--1142). -/
theorem isBasisOfNormalTensors_toTensorFromBlocks_iff
    {r : ℕ} {dim : Fin r → ℕ} (μ : Fin r → ℂ)
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} (hNormal : ∀ k, IsNormalTensor (A k)) :
    IsBasisOfNormalTensors (toTensorFromBlocks μ A) (fun k => ⟨dim k, A k⟩) ↔
      BlocksNotGaugePhaseEquiv A := by
  refine ⟨fun h => h.blocks_not_gaugePhaseEquiv, fun hDistinct => ?_⟩
  have : ∀ k, NeZero (dim k) := fun k => ⟨(hNormal k).bondDim_ne_zero⟩
  refine ⟨hNormal, fun N _ => ⟨fun k => μ k ^ N, fun σ => ?_⟩,
    exists_eventually_linearIndependent_of_isNormal A (fun k => (hNormal k).isNormal) hDistinct⟩
  simpa [smul_eq_mul] using mpv_toTensorFromBlocks_eq_sum μ A σ

end MPSTensor
