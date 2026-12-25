/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Virtual unitary rigidity of canonical matrix product unitaries

Two full-support canonical-form-II representatives with identical periodic
operators at every length above one have equal bond dimensions and are related
letterwise by a unitary virtual similarity. This is the virtual-gauge part of
the local standard-form relation of arXiv:1703.09188, lines 624–652; it does
not establish the two physical rank-leg relations in that statement.

The proof first recovers length-one equality from the normal-tensor overlap
dichotomy. The phase thereby obtained is one because the normalized finite
chains of lengths two and three are nonzero and equal. Full support reduces
canonical form II to one ambient-dimensional block, whose weight has unit
modulus. Its left-canonical normalization then makes the virtual gauge
unitary.

**Scope restriction (supplied full-support canonical form II):** The two public
conclusions concern representatives with a supplied full-support presentation,
not arbitrary ambient MPU tensors. The restriction and the separate
representative-reduction obligation are recorded in
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.

## Virtual rigidity from equality on even periodic chains

Equality of the even periodic families of two reduced canonical MPU tensors
still determines an unblocked virtual unitary gauge, with a possible sign.
The normal-tensor overlap dichotomy supplies the unblocked gauge: its vanishing
overlap alternative contradicts equality along the even subsequence. Equality
at length two then forces the scalar phase to square to one. No extra physical
blocking is used.

Source: arXiv:1703.09188, `PropChiral`, lines 1209–1252, and CPSV16,
Corollary `eqV`, lines 1121–1128. This is the virtual comparison needed before
reconstructing the four-spin source gates, not the local gate criterion itself.
**Scope restriction (reduced canonical presentation):** The supplied full-support
presentation restriction is documented in
`docs/paper-gaps/mpu_canonical_form_full_support.tex`; the even-length issue is
recorded in `docs/paper-gaps/mpu_standard_form_parity_gap.tex`.
-/

@[expose] public section

section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

/-- The normalized tensor relabelled to `Fin (card (α × α))`, on which the normal-tensor
gauge and overlap statements used below are stated. -/
private noncomputable abbrev flat {α : Type*} [Fintype α] {D : ℕ}
    (U : MPTensor (α × α) (Fin D)) : MPSTensor (Fintype.card (α × α)) D :=
  Kraus.reindexPhysical (Fintype.equivFin (α × α)).symm (normalizedFlattening U)

private theorem isNormalTensor_flat {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    MPTensor.IsNormalTensor (flat U) := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D := hU.neZero_bond
  exact hU.isNormalTensor_normalizedFlattening.reindexPhysical _

private theorem trace_transferMatrix_flat_pow_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) {N : ℕ} (hN : 1 < N) :
    Matrix.trace (transferMatrix (Kraus.mapLM (flat U)) ^ N) = 1 := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D := hU.neZero_bond
  rw [Kraus.transferMap_reindexPhysical_equiv]
  exact hU.isMPU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN

/-- A coefficient of the relabelled normalized tensor is a scaled matrix element of the
periodic operator. -/
private theorem mpv_normalizedFlattening {α : Type*} [Fintype α] {D : ℕ}
    (U : MPTensor (α × α) (Fin D)) {N : ℕ}
    (σ : Fin N → Fin (Fintype.card (α × α))) :
    MPTensor.mpv (flat U) σ =
      ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) ^ N *
        mpo U N (fun k ↦ ((Fintype.equivFin (α × α)).symm (σ k)).1)
          (fun k ↦ ((Fintype.equivFin (α × α)).symm (σ k)).2) := by
  have hflat : flat U =
      fun ij ↦ ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) •
        Kraus.reindexPhysical (Fintype.equivFin (α × α)).symm U ij := by
    funext ij
    simp [flat, normalizedFlattening, Kraus.reindexPhysical]
  rw [hflat, MPSTensor.mpv_smul, MPTensor.mpv_reindexPhysical, mpv_eq_mpo]

/-- Equality of periodic operators beyond one site gives equality of the
normalized word traces at those lengths. -/
private theorem normalizedFlattening_mpv_eq_of_mpo_eq_gt_one
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hEq : ∀ N : ℕ, 1 < N → mpo U N = mpo V N) :
    ∀ N : ℕ, 1 < N → ∀ σ : Fin N → Fin (Fintype.card (α × α)),
      MPTensor.mpv (flat U) σ =
        MPTensor.mpv (flat V) σ := by
  intro N hN σ
  rw [mpv_normalizedFlattening, mpv_normalizedFlattening, hEq N hN]

/-- The overlap dichotomy upgrades equality beyond one site to a unit-phase
relation at every positive length. -/
private theorem normalizedFlattening_exists_phase_of_mpo_eq_gt_one
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → mpo U N = mpo V N) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin (Fintype.card (α × α)),
      MPTensor.mpv (flat U) σ =
        a ^ N * MPTensor.mpv (flat V) σ := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D₁ := hU.neZero_bond
  let : NeZero D₂ := hV.neZero_bond
  have hProp : MPTensor.EventuallyNonzeroProportionalMPV₂
      (flat U) (flat V) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with N hN
    exact ⟨1, one_ne_zero, fun σ => by
      simpa using normalizedFlattening_mpv_eq_of_mpo_eq_gt_one hEq N hN σ⟩
  exact hProp.exists_unit_phase_power_of_isNormalTensor
    (isNormalTensor_flat hU) (isNormalTensor_flat hV)

/-- A normalized MPU has a nonzero coefficient at every length above one. -/
private theorem normalizedFlattening_exists_mpv_ne_zero
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) {N : ℕ} (hN : 1 < N) :
    ∃ σ : Fin N → Fin (Fintype.card (α × α)), MPTensor.mpv (flat U) σ ≠ 0 := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D := hU.neZero_bond
  by_contra hzero
  push Not at hzero
  have hOverlap : MPTensor.mpvOverlap (flat U) (flat U) N = 1 := by
    rw [← MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap]
    exact trace_transferMatrix_flat_pow_eq_one hU hN
  simp only [MPTensor.mpvOverlap, hzero, star_zero, mul_zero, Finset.sum_const_zero] at hOverlap
  exact zero_ne_one hOverlap

/-- Equality beyond one site extends to every positive length for full-support
canonical MPU tensors. -/
private theorem normalizedFlattening_sameMPV₂Pos_of_mpo_eq_gt_one
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → mpo U N = mpo V N) :
    MPTensor.SameMPV₂Pos (flat U) (flat V) := by
  obtain ⟨a, ha, hphase⟩ := normalizedFlattening_exists_phase_of_mpo_eq_gt_one hU hV hEq
  have hpow : ∀ N : ℕ, 1 < N → a ^ N = 1 := by
    intro N hN
    obtain ⟨σ, hσ⟩ := normalizedFlattening_exists_mpv_ne_zero hU hN
    have hEqσ := normalizedFlattening_mpv_eq_of_mpo_eq_gt_one hEq N hN σ
    have hVσ : MPTensor.mpv (flat V) σ ≠ 0 := by
      rw [← hEqσ]
      exact hσ
    have hrel := hphase N (by omega) σ
    rw [hEqσ] at hrel
    apply mul_right_cancel₀ hVσ
    simpa using hrel.symm
  have ha1 : a = 1 := by
    have htwo := hpow 2 (by omega)
    have hthree := hpow 3 (by omega)
    simpa [pow_succ, htwo] using hthree
  intro N hN σ
  simpa [ha1] using hphase N hN σ

/-- Positive-length equality gives a literal invertible virtual gauge after
identifying the two bond dimensions. -/
private theorem normalizedFlattening_exists_gauge_of_mpo_eq_gt_one
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → mpo U N = mpo V N) :
    ∃ hdim : D₁ = D₂,
      MPTensor.GaugeEquiv
        (cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U))
        (flat V) := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D₁ := hU.neZero_bond
  let : NeZero D₂ := hV.neZero_bond
  have hSame := normalizedFlattening_sameMPV₂Pos_of_mpo_eq_gt_one hU hV hEq
  have hPhase : MPSTensor.MPVBlockPhaseEquiv (flat U) (flat V) :=
    ⟨1, one_ne_zero, fun N hN σ => by simpa using (hSame N hN σ).symm⟩
  obtain ⟨hdim, X, ζ, hζ, hrel⟩ :=
    hPhase.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
      (isNormalTensor_flat hU) (isNormalTensor_flat hV)
  have hζpow : ∀ N : ℕ, 1 < N → ζ ^ N = 1 := by
    intro N hN
    obtain ⟨σ, hVσ⟩ := normalizedFlattening_exists_mpv_ne_zero hV hN
    have hConj := MPSTensor.mpv_eq_pow_mul_of_gaugePhase
      (A := cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U))
      (B := (flat V)) X ζ hrel N σ
    rw [MPSTensor.mpv_cast_dim hdim (flat U) N σ,
      hSame N (by omega) σ] at hConj
    apply mul_right_cancel₀ hVσ
    simpa using hConj.symm
  have hζone : ζ = 1 := by
    have htwo := hζpow 2 (by omega)
    have hthree := hζpow 3 (by omega)
    simpa [pow_succ, htwo] using hthree
  refine ⟨hdim, X, fun i => ?_⟩
  simpa [hζone] using hrel i

/-- A fully supported isometric inclusion transports left-canonical
normalization from a block to the ambient tensor. -/
private theorem leftCanonical_of_unitary_block_intertwining
    {α : Type*} [Fintype α] {m D : ℕ} (A : MPTensor α (Fin D)) (B : MPTensor α (Fin m))
    (W : Matrix (Fin D) (Fin m) ℂ)
    (hWstarW : Wᴴ * W = 1) (hWWstar : W * Wᴴ = 1)
    (hInter : ∀ i, A i * W = W * B i)
    (hB : MPTensor.IsLeftCanonical B) : MPTensor.IsLeftCanonical A := by
  have hA : ∀ i, A i = W * B i * Wᴴ := by
    intro i
    have h := congrArg (· * Wᴴ) (hInter i)
    simpa only [Matrix.mul_assoc, hWWstar, Matrix.mul_one] using h
  change ∑ i, (A i)ᴴ * A i = 1
  simp_rw [hA]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hWstarW, Matrix.one_mul]
  calc
    ∑ i, W * (B i)ᴴ * B i * Wᴴ =
        W * (∑ i, (B i)ᴴ * B i) * Wᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hB]; simpa using hWWstar

/-- In a full-support canonical-form-II presentation of an MPU, the sole
block's weight has unit modulus, so the ambient normalized flattening is
left-canonical. Source: CPSV17, lines 269–281 and 344–356. -/
theorem IsMPUCanonicalFormII.isLeftCanonical_normalizedFlattening
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) :
    MPTensor.IsLeftCanonical (normalizedFlattening U) := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D := hU.neZero_bond
  let data := hU.cfii.toCanonicalFormData
  have htrace : ∀ N : ℕ, 1 < N →
      Matrix.trace (transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ N) = 1 :=
    fun _ hN => hU.isMPU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN
  have hr : data.r = 1 := data.r_eq_one_of_shifted_transfer_trace htrace
  let k : Fin data.r := ⟨0, by omega⟩
  have hweight : data.weights k * starRingEnd ℂ (data.weights k) = 1 :=
    data.transferEigenvalue_eq_one htrace k
  let W := data.ambientBlockInclusion k
  have hWstarW : Wᴴ * W = 1 := data.ambientBlockInclusion_conjTranspose_mul_self k
  have hWWstar : W * Wᴴ = 1 :=
    data.ambientBlockInclusion_mul_conjTranspose_eq_one hr hU.fullSupport_eq k
  have hB : MPTensor.IsLeftCanonical (fun i => data.weights k • data.blocks k i) := by
    have hws : star (data.weights k) * data.weights k = 1 := by
      rw [RCLike.star_def, mul_comm]
      exact hweight
    change ∑ i, (data.weights k • data.blocks k i)ᴴ * (data.weights k • data.blocks k i) = 1
    calc ∑ i, (data.weights k • data.blocks k i)ᴴ * (data.weights k • data.blocks k i)
        = ∑ i, (star (data.weights k) * data.weights k) •
            ((data.blocks k i)ᴴ * data.blocks k i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
          rw [hws]
          simp only [one_smul]
          exact hU.cfii.blocks_left_canonical k
  exact leftCanonical_of_unitary_block_intertwining (normalizedFlattening U)
    (fun i => data.weights k • data.blocks k i) W hWstarW hWWstar
    (data.mul_ambientBlockInclusion k) hB

private theorem normalizedFlattening_cast_dim
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ} (hdim : D₁ = D₂)
    (U : MPTensor (α × α) (Fin D₁)) :
    cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U) =
      flat (cast (congrArg (fun E ↦ MPTensor (α × α) (Fin E)) hdim) U) := by
  cases hdim
  rfl

/-- Two full-support canonical-form-II tensors generating equal periodic
unitaries have equal bond dimensions and differ by a unitary similarity on
the virtual bond. This is the virtual part of CPSV17, lines 624–652; the
relations between the two open standard-form factors are separate. -/
theorem IsMPUCanonicalFormII.exists_unitary_virtual_gauge_of_mpo_eq
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → mpo U N = mpo V N) :
    ∃ hdim : D₁ = D₂, ∃ z : Matrix.unitaryGroup (Fin D₂) ℂ,
      ∀ i j : α,
        V (i, j) = (z : Matrix (Fin D₂) (Fin D₂) ℂ) *
          (cast (congrArg (fun E ↦ MPTensor (α × α) (Fin E)) hdim) U) (i, j) *
          (z : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D₁ := hU.neZero_bond
  let : NeZero D₂ := hV.neZero_bond
  obtain ⟨hdim, X, hGauge⟩ :=
    normalizedFlattening_exists_gauge_of_mpo_eq_gt_one hU hV hEq
  have hLeftU : MPTensor.IsLeftCanonical
      (cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U)) :=
    (MPSTensor.leftCanonical_cast_dim hdim (flat U)).2
      ((Kraus.isTP_reindexPhysical_iff _ _).2 hU.isLeftCanonical_normalizedFlattening)
  have hLeftV : MPTensor.IsLeftCanonical (flat V) :=
    ((Kraus.isTP_reindexPhysical_iff _ _).2 hV.isLeftCanonical_normalizedFlattening)
  have hIrrU : Kraus.IsIrreducibleFamily
      (cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U)) :=
    (MPSTensor.isIrreducibleFamily_cast_dim hdim (flat U)).2
      (isNormalTensor_flat hU).no_invariant_proj
  have hIrrV : Kraus.IsIrreducibleFamily (flat V) :=
    (isNormalTensor_flat hV).no_invariant_proj
  obtain ⟨z, _, hRel⟩ :=
    MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
      X 1 one_ne_zero (by simpa using hGauge) hLeftU hLeftV hIrrU hIrrV
  refine ⟨hdim, z, ?_⟩
  intro i j
  have h := hRel (Fintype.equivFin (α × α) (i, j))
  rw [normalizedFlattening_cast_dim hdim U] at h
  simp only [flat, Kraus.reindexPhysical, Equiv.symm_apply_apply, normalizedFlattening,
    one_smul] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h
  have hc : ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr
      ((Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))).ne')
  apply Matrix.ext
  intro a b
  have he := congrArg (fun M : Matrix (Fin D₂) (Fin D₂) ℂ => M a b) h
  simp only [Matrix.smul_apply, smul_eq_mul] at he
  exact (mul_left_cancel₀ hc) he

end MPOTensor

end

section

open scoped Matrix BigOperators

namespace MPOTensor

/-- Even-chain equality determines an unblocked virtual unitary similarity
up to a sign. In particular, this does not infer equality on odd chains.
Source: CPSV17, `PropChiral`, lines 1209–1252, using the normal overlap
dichotomy of CPSV16, Corollary `eqV`, lines 1121–1128. -/
theorem IsMPUCanonicalFormII.exists_unitary_virtual_sign_gauge_of_mpo_eq_even
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N) :
    ∃ (hdim : D₁ = D₂) (η : ℂ) (z : Matrix.unitaryGroup (Fin D₂) ℂ),
      (η = 1 ∨ η = -1) ∧ ∀ i j : α,
        V (i, j) = η • ((z : Matrix (Fin D₂) (Fin D₂) ℂ) *
          (cast (congrArg (fun E ↦ MPTensor (α × α) (Fin E)) hdim) U) (i, j) *
          (z : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ) := by
  let : Nonempty α := hU.nonempty_phys
  let : NeZero D₁ := hU.neZero_bond
  let : NeZero D₂ := hV.neZero_bond
  have hMPV : ∀ N : ℕ, 1 < N → Even N → ∀ w : Fin N → Fin (Fintype.card (α × α)),
      MPTensor.mpv (flat U) w =
        MPTensor.mpv (flat V) w := by
    intro N hN heven w
    rw [mpv_normalizedFlattening, mpv_normalizedFlattening, hEq N hN heven]
  have hA := isNormalTensor_flat hU
  have hB := isNormalTensor_flat hV
  have hEvenTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := fun n : ℕ ↦ n) (fun n ↦ by omega)
      Filter.tendsto_id
  obtain ⟨_, hzero | ⟨_, hdim, X, η, hη, hrel⟩⟩ := hA.overlap_dichotomy hB
  · exfalso
    have hCrossSelf : ∀ᶠ n : ℕ in Filter.atTop,
        MPTensor.mpvOverlap (flat U) (flat V) (2 * n) =
          MPTensor.mpvOverlap (flat U) (flat U) (2 * n) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      unfold MPTensor.mpvOverlap
      apply Finset.sum_congr rfl
      intro w _
      rw [← hMPV (2 * n) (by omega) (even_two_mul n) w]
    have hone := (hA.selfOverlap_tendsto_one.comp hEvenTop).congr'
      (Filter.EventuallyEq.symm hCrossSelf)
    exact zero_ne_one (tendsto_nhds_unique (hzero.comp hEvenTop) hone)
  · have hη0 : η ≠ 0 := Complex.ne_zero_of_norm_eq_one hη
    have hηsq : η ^ 2 = 1 := by
      have hSelf : MPTensor.mpvOverlap (flat U) (flat U) 2 = 1 := by
        rw [← MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap]
        exact trace_transferMatrix_flat_pow_eq_one hU (by omega)
      have hNonzero : ∃ w : Fin 2 → Fin (Fintype.card (α × α)),
          MPTensor.mpv (flat U) w ≠ 0 := by
        by_contra hall
        push Not at hall
        simp only [MPTensor.mpvOverlap, hall, star_zero, mul_zero,
          Finset.sum_const_zero] at hSelf
        exact zero_ne_one hSelf
      obtain ⟨w, hw⟩ := hNonzero
      have hphase := MPSTensor.mpv_eq_pow_mul_of_gaugePhase
        (A := cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U))
        (B := (flat V)) X η hrel 2 w
      rw [MPSTensor.mpv_cast_dim hdim (flat U) 2 w,
        ← hMPV 2 (by omega) (by decide) w] at hphase
      apply mul_right_cancel₀ hw
      simpa only [one_mul] using hphase.symm
    have hLeftU : MPTensor.IsLeftCanonical
        (cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U)) :=
      (MPSTensor.leftCanonical_cast_dim hdim (flat U)).2
        ((Kraus.isTP_reindexPhysical_iff _ _).2 hU.isLeftCanonical_normalizedFlattening)
    have hIrrU : Kraus.IsIrreducibleFamily
        (cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U)) :=
      (MPSTensor.isIrreducibleFamily_cast_dim hdim (flat U)).2
        hA.no_invariant_proj
    obtain ⟨z, _, hRel⟩ :=
      MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
        X η hη0 hrel hLeftU
        ((Kraus.isTP_reindexPhysical_iff _ _).2 hV.isLeftCanonical_normalizedFlattening) hIrrU
        hB.no_invariant_proj
    refine ⟨hdim, η, z, sq_eq_one_iff.mp hηsq, ?_⟩
    intro i j
    have h := hRel (Fintype.equivFin (α × α) (i, j))
    have hcast : cast (congrArg (MPSTensor (Fintype.card (α × α))) hdim) (flat U) =
        flat (cast (congrArg (fun E ↦ MPTensor (α × α) (Fin E)) hdim) U) := by
      cases hdim
      rfl
    rw [hcast] at h
    simp only [flat, Kraus.reindexPhysical, Equiv.symm_apply_apply, normalizedFlattening] at h
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
    have hc : ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) ≠ 0 := by
      apply inv_ne_zero
      exact Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos.mpr
        (by exact_mod_cast Fintype.card_pos (α := α))).ne')
    apply Matrix.ext
    intro a b
    have he := congrArg (fun M : Matrix (Fin D₂) (Fin D₂) ℂ ↦ M a b) h
    simp only [Matrix.smul_apply, smul_eq_mul] at he ⊢
    apply mul_left_cancel₀ hc
    simpa only [mul_assoc, mul_left_comm η] using he

end MPOTensor

end
