/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Circuit.RingUnblock
import TNLean.MPS.Preparation.Measurement.OverlappingMeasurementPreparation
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalityChain
import TNLean.MPS.CanonicalForm.Periodic.Blocking.IrreducibleFormBlocking
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.PeriodicSectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.Preparation.BlockSum.BlockSumUnitary
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockStates
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Channel.KrausMap.KrausMap

/-!
# Measurement preparation of arbitrary translation-invariant MPS on original sites

Every translation-invariant matrix product state tensor `A : MPSTensor d D`, with no normality,
canonical-form, injectivity, or period assumption, is prepared on the original physical ring
`Geometry.ring N` for every chain length `N ≥ 2` with `mpvState A N ≠ 0` and every `0 < ε ≤ 1`:

* `MPSTensor.exists_divisor_normal_sectors_fixedPoints`: for each positive divisor `g`, derives a
  finite family of gauge-phase inequivalent left-canonical normal sectors on `g`-site blocks, with
  faithful stationary matrices and strict mixed-transfer gaps, matching `mpv A` at every chain
  length `M * g` with `(M * g).gcd D.factorial = g`.
* `MPSPreparation.exists_isOneRoundConversion_divisor_le_log`: prepares every nonzero target in a
  fixed divisor class `g` on `Geometry.ring (M * g)` in one measurement round and depth
  `O(log (M / ε))`.
* `MPSPreparation.exists_isMeasurementConversion_divisor_le_log_log`: prepares every nonzero target
  in a fixed divisor class `g` on `Geometry.ring (M * g)` in depth `O(log (log (M / ε) + 1))`.
* `MPSPreparation.exists_isOneRoundConversion_le_log_arbitrary`: unrestricted `O(log (N / ε))`
  one-round measurement preparation on `Geometry.ring N` for all `N ≥ 2`.
* `MPSPreparation.exists_isMeasurementConversion_le_log_log_arbitrary`: unrestricted
  `O(log (log (N / ε) + 1))` multi-round measurement preparation on `Geometry.ring N` for all
  `N ≥ 2`.

## Inherited local corrections

**Local fix (unweighted support, common mixed rate, and nonzero target):** block isometries are
taken from the unweighted direct sum of the normal representatives, the decay rate bounds both
self-transfer and mixed-transfer gaps, and `mpvState A N ≠ 0` is retained explicitly as the
normalization of the source presupposes. See
`docs/paper-gaps/mswc24_measurement_preparation_scope.tex` and
`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`.

## References

* arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
  and Supplemental Material, eqs. (S2)--(S4) and proof of Theorem 1.
* arXiv:1606.00608, Section II.C and Appendix A.
* PGVWC07, Theorem 5 (periodic block decomposition).
-/

@[expose] public section

open MPTensor Matrix MPSTensor QuantumCircuit
open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSTensor

/-- **Divisor-indexed normal-sector expansion for an arbitrary tensor.** For every tensor
`A : MPSTensor d D` and every `g > 0`, there is a local basis equivalence `e : Fin n ≃ Cfg d g`
preserving `0` and a finite family of left-canonical normal sectors `Aj` with faithful trace-one
stationary matrices `σ` and strict mixed-transfer gaps, whose length-dependent linear combination
equals `mpv A` along `MPSPreparation.groupCfgEquiv e M` at every length `M * g` satisfying
`(M * g).gcd D.factorial = g`.

Source: PGVWC07, Theorem 5; arXiv:1606.00608, Section II.C; arXiv:2307.01696, eqs. (S2)--(S4). -/
theorem exists_divisor_normal_sectors_fixedPoints {d D : ℕ} [NeZero d]
    (A : MPSTensor d D) (g : ℕ) (hg : 0 < g) :
    ∃ (n : ℕ) (_ : NeZero n) (e : Fin n ≃ Cfg d g), e 0 = 0 ∧
      ∃ (b : ℕ) (Dj : Fin b → ℕ) (Aj : (j : Fin b) → MPSTensor n (Dj j))
        (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) (β : ℕ → Fin b → ℂ),
        (∀ j, Kraus.IsNormal (Aj j)) ∧ (∀ j, IsLeftCanonical (Aj j)) ∧
        (∀ j, (σ j).PosDef) ∧ (∀ j, (σ j).trace = 1) ∧
        (∀ j, Kraus.mapLM (Aj j) (σ j) = σ j) ∧
        (∀ j j', j ≠ j' → ∀ z,
          Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) z → ‖z‖ < 1) ∧
        ∀ (M : ℕ) [NeZero M], (M * g).gcd D.factorial = g →
          ∀ x : Cfg n M, mpv A (MPSPreparation.groupCfgEquiv e M x) =
            ∑ j, β M j * mpv (Aj j) x := by
  classical
  let n := Fintype.card (Cfg d g)
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e₀ : Fin n ≃ Cfg d g := (Fintype.equivFin (Cfg d g)).symm
  let e : Fin n ≃ Cfg d g := (Equiv.swap (0 : Fin n) (e₀.symm 0)).trans e₀
  have he0 : e 0 = 0 := by simp only [Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.apply_symm_apply, e]
  obtain ⟨r, dim, μ, blocks, period, hper, hμ, hdim, hSame, hsum⟩ :=
    exists_periodic_blockDecomposition A
  have hperiodFac : ∀ k : Fin r, period k ∣ D.factorial := fun k ↦
    Nat.dvd_factorial (hper k).period_pos ((hper k).period_le_bondDim.trans
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (dim j)) (Finset.mem_univ k)).trans hsum))
  let S : Finset (Fin r) := Finset.univ.filter fun k ↦ period k ∣ g
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let ι : Fin S.card → Fin r := fun k ↦ (eS k : Fin r)
  have hperiodg : ∀ k : Fin S.card, period (ι k) ∣ g := fun k ↦
    (Finset.mem_filter.mp (eS k).property).2
  let m : Fin S.card → ℕ := fun k ↦ (period (ι k)).gcd g
  obtain ⟨sd, B, hsd, -, hperRaw, hblock⟩ :=
    exists_periodic_family_blockDecomposition (fun k ↦ blocks (ι k)) (fun k ↦ period (ι k))
      (fun k ↦ hper (ι k)) hg
  have hperB : ∀ (k : Fin S.card) (a : Fin (m k)), IsPeriodic 1 (B k a) := fun k a ↦ by
    have h1 : period (ι k) / (period (ι k)).gcd g = 1 := by
      rw [Nat.gcd_eq_left_iff_dvd.mpr (hperiodg k), Nat.div_self (hper (ι k)).period_pos]
    exact h1 ▸ hperRaw k a
  let f := (finSigmaFinEquiv (n := m)).symm
  let dim' : Fin (∑ k, m k) → ℕ := fun j ↦ sd (f j).1 (f j).2
  let μ' : Fin (∑ k, m k) → ℂ := fun j ↦ μ (ι (f j).1) ^ g
  let C : (j : Fin (∑ k, m k)) → MPSTensor n (dim' j) := fun j ↦
    Kraus.reindexPhysical e (B (f j).1 (f j).2)
  have hLeftC : ∀ j, IsLeftCanonical (C j) := fun j ↦ by
    let : NeZero (dim' j) := ⟨(hsd _ _).ne'⟩
    exact ((IsPeriodic.one_iff_primitive (C j)).mp ((hperB _ _).reindexPhysical e)).2.1
  have hNormalC : ∀ j, IsNormalTensor (C j) := fun j ↦ by
    let : NeZero (dim' j) := ⟨(hsd _ _).ne'⟩
    obtain ⟨hIrr, hTP, hPrim⟩ :=
      (IsPeriodic.one_iff_primitive (C j)).mp ((hperB _ _).reindexPhysical e)
    exact isNormalTensor_of_isNormal_leftCanonical (C j)
      (isNormal_of_tp_primitive_irreducible (C j) hTP hPrim hIrr) hTP
  let data : CanonicalFormData (toTensorFromBlocks μ' C) :=
    CanonicalFormData.ofBlocks (fun j ↦ hsd _ _) μ' (fun j ↦ pow_ne_zero g (hμ _).ne') C hNormalC
  let ref := data.bntRefinement
  let P := ref.representativeSectorDecomposition
  have hPnorm : ∀ j, IsNormalTensor (P.basis j) := fun _ ↦ data.blocks_normal _
  have hPleft : ∀ j, IsLeftCanonical (P.basis j) := fun j ↦ hLeftC _
  have hPdim : ∀ j, 0 < P.basisDim j := fun j ↦ Nat.pos_of_ne_zero (hPnorm j).bondDim_ne_zero
  have hfixed : ∀ j, ∃ σ : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ,
      σ.PosDef ∧ σ.trace = 1 ∧ Kraus.mapLM (P.basis j) σ = σ := fun j ↦ by
    let : NeZero (P.basisDim j) := ⟨(hPdim j).ne'⟩
    obtain ⟨σ, hmem, hpos, hfix, _⟩ :=
      IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible
        (Kraus.mapLM (P.basis j)) (Kraus.isPositiveMap_mapLM (P.basis j))
        (Kraus.isTracePreservingMap_mapLM_of_isTP (P.basis j) (hPleft j))
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily (P.basis j)
          (hPnorm j).no_invariant_proj)
    exact ⟨σ, hpos, hmem.2, hfix⟩
  choose σ hpos htr hfix using hfixed
  have hSameP : SameMPV₂Pos (toTensorFromBlocks μ' C) P.toTensor :=
    ref.sameMPV₂Pos_representativeSectorDecomposition
  have hblocked := sameMPV₂Pos_block_toTensorFromBlocks A μ blocks hSame g hg
  have hflat := sameMPV_toTensorFromBlocks_refinement (fun k ↦ μ (ι k) ^ g)
    (fun k ↦ Kraus.block (blocks (ι k)) g) m sd B hblock
  refine ⟨n, inferInstance, e, he0, P.basisCount, P.basisDim, P.basis, σ, P.coeff,
    fun j ↦ (hPnorm j).isNormal, hPleft, hpos, htr, hfix, fun j k hjk z hz ↦ ?_,
    fun M _ hgcd x ↦ ?_⟩
  · let : NeZero (P.basisDim j) := ⟨(hPdim j).ne'⟩
    let : NeZero (P.basisDim k) := ⟨(hPdim k).ne'⟩
    have hneq : BlocksNotGaugePhaseEquiv P.basis := data.phaseClasses.blocks_not_equiv
    refine mixedMap_eigenvalue_norm_lt_one_of_normal_inequivalent (P.basis j) (P.basis k)
      (hPnorm j).isNormal (hPnorm k).isNormal (hPleft j) (hPleft k) (fun h ↦ ?_) hz
    simpa only [eqRec_eq_cast] using hneq j k hjk h
  · have hMpos : 0 < M := NeZero.pos M
    let σ' : Fin M → Fin g → Fin d := fun k ↦ e (x k)
    have hzero : ∀ k : Fin r, ¬ period k ∣ g → mpv (Kraus.block (blocks k) g) σ' = 0 :=
      fun k hk ↦ by
        rw [mpv_block_eq_mpv_blockConfig]
        refine pgvwc07_stateVector_eq_zero_of_not_dvd (blocks k) (hper k) (fun hdvd ↦ hk ?_) _
        exact hgcd ▸ Nat.dvd_gcd hdvd (hperiodFac k)
    have hsumS : mpv (Kraus.block A g) σ' =
        ∑ k ∈ S, (μ k ^ g) ^ M * mpv (Kraus.block (blocks k) g) σ' := by
      rw [hblocked M hMpos σ', mpv_toTensorFromBlocks_eq_sum]
      exact (Finset.sum_filter_of_ne fun k _ hk ↦ by
        by_contra hn; exact right_ne_zero_of_mul hk (hzero k hn)).symm
    have hsumSel : mpv (Kraus.block A g) σ' =
        mpv (toTensorFromBlocks (fun k ↦ μ (ι k) ^ g)
          (fun k ↦ Kraus.block (blocks (ι k)) g)) σ' := by
      rw [mpv_toTensorFromBlocks_eq_sum, hsumS, ← Finset.sum_coe_sort S]
      exact (eS.sum_comp fun k : S ↦ (μ k ^ g) ^ M * mpv (Kraus.block (blocks k) g) σ').symm
    have hreidx : mpv (toTensorFromBlocks μ' (fun j ↦ B (f j).1 (f j).2)) σ' =
        mpv (toTensorFromBlocks μ' C) x := by
      rw [mpv_toTensorFromBlocks_eq_sum, mpv_toTensorFromBlocks_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      exact (MPTensor.mpv_reindexPhysical e (B (f j).1 (f j).2) x).symm
    calc mpv A (MPSPreparation.groupCfgEquiv e M x)
        = mpv (Kraus.block A g) σ' := (mpv_block_eq_mpv_blockConfig A g σ').symm
      _ = mpv (toTensorFromBlocks (fun k ↦ μ (ι k) ^ g)
            (fun k ↦ Kraus.block (blocks (ι k)) g)) σ' := hsumSel
      _ = mpv (toTensorFromBlocks μ' (fun j ↦ B (f j).1 (f j).2)) σ' := hflat M σ'
      _ = mpv (toTensorFromBlocks μ' C) x := hreidx
      _ = mpv P.toTensor x := hSameP M hMpos x
      _ = ∑ j, P.coeff M j * mpv (P.basis j) x := P.mpv_toTensor_eq_sum_coeff x

end MPSTensor

namespace MPSPreparation

section Lift

private noncomputable def liftGroupState {d g n : ℕ} (e : Fin n ≃ Cfg d g) (M : ℕ)
    (ψ₀ : MPVSpace (Fin n) M) : MPVSpace (Fin d) (M * g) :=
  WithLp.toLp 2 fun s ↦ ψ₀ ((groupCfgEquiv e M).symm s)

private theorem norm_liftGroupState {d g n : ℕ} (e : Fin n ≃ Cfg d g) (M : ℕ)
    (ψ₀ : MPVSpace (Fin n) M) : ‖liftGroupState e M ψ₀‖ = ‖ψ₀‖ := by
  have hsq : ‖liftGroupState e M ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (groupCfgEquiv e M).symm.sum_comp fun x ↦ ‖ψ₀ x‖ ^ 2
  nlinarith only [hsq, norm_nonneg (liftGroupState e M ψ₀), norm_nonneg ψ₀]

private theorem liftGroupState_inner_normalizedMPVState {d D g n : ℕ} (e : Fin n ≃ Cfg d g)
    (A : MPSTensor d D) (M : ℕ) (ψ₀ : MPVSpace (Fin n) M) :
    let φ₀ : MPVSpace (Fin n) M := WithLp.toLp 2 fun x ↦ mpv A (groupCfgEquiv e M x)
    (mpvState A (M * g) ≠ 0 → φ₀ ≠ 0) ∧
    ‖mpvState A (M * g)‖ = ‖φ₀‖ ∧
    ⟪liftGroupState e M ψ₀, normalizedMPVState A (M * g)⟫_ℂ =
      ⟪ψ₀, ((‖φ₀‖ : ℂ)⁻¹) • φ₀⟫_ℂ ∧
    (ψ₀ = ((‖φ₀‖ : ℂ)⁻¹) • φ₀ → liftGroupState e M ψ₀ = normalizedMPVState A (M * g)) := by
  intro φ₀
  have hmpv : liftGroupState e M φ₀ = mpvState A (M * g) := by
    ext s; simp only [liftGroupState, φ₀, PiLp.toLp_apply, mpvState_apply, Equiv.apply_symm_apply]
  have hnorm : ‖mpvState A (M * g)‖ = ‖φ₀‖ := by rw [← hmpv, norm_liftGroupState]
  refine ⟨fun hne h0 ↦ hne (by rw [← hmpv, h0]; ext s; rfl), hnorm, ?_, fun hψ ↦ ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply, normalizedMPVState, hnorm, ← hmpv]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
      ((groupCfgEquiv e M).symm.sum_comp fun x ↦ ⟪ψ₀ x, (((‖φ₀‖ : ℂ)⁻¹) • φ₀) x⟫_ℂ)
    rfl
  · ext s; rw [hψ, normalizedMPVState, hnorm, ← hmpv]; rfl

private theorem normalizedMPVState_ne_zero_fun {d D N : ℕ} {A : MPSTensor d D}
    (h0 : mpvState A N ≠ 0) : (fun s ↦ normalizedMPVState A N s) ≠ 0 := fun h ↦ by
  have h1 := norm_normalizedMPVState h0
  rw [show normalizedMPVState A N = 0 from by ext s; exact congrFun h s] at h1
  simp at h1

end Lift

/-! ### Per-divisor preparation on original sites -/

section PerDivisor

/-- `K m e^{-r q} ≤ ε` for `m ≤ M` once the block length `q` is at least
`log(M/ε) / r + max(log K, 0) / r + s`. -/
private theorem mul_mul_exp_neg_le_of_block_length {K M ε r s q m : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hε : 0 < ε) (hr : 0 < r) (hs : 0 ≤ s) (hm : m ≤ M)
    (hq : 1 / r * Real.log (M / ε) + (max (Real.log K) 0 / r + s) ≤ q) :
    K * (m * Real.exp (-(r * q))) ≤ ε := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    hK.le).trans (mul_mul_exp_neg_le_of_log_le hK hM hε ?_)
  have h1 := mul_le_mul_of_nonneg_left hq hr.le
  have h2 : r * (1 / r * Real.log (M / ε) + (max (Real.log K) 0 / r + s)) =
      Real.log (M / ε) + max (Real.log K) 0 + r * s := by field_simp; ring
  rw [Real.log_div hM.ne' hε.ne'] at h2 h1
  linarith only [h1, h2, mul_nonneg hr.le hs, le_max_left (Real.log K) 0]

/-- A bound by one of three nonnegative multiples of `x` is a bound by their sum. -/
private theorem le_sum_three_mul_of_or {a b c x t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (h : t ≤ a * x ∨ t ≤ b * x ∨ t ≤ c * x) : t ≤ (a + b + c) * x := by
  rw [add_mul, add_mul]
  have h1 : 0 ≤ a * x := mul_nonneg ha hx
  have h2 : 0 ≤ b * x := mul_nonneg hb hx
  have h3 : 0 ≤ c * x := mul_nonneg hc hx
  rcases h with h | h | h <;> linarith only [h2, h3, h, h1]

/-- **One-round original-site preparation for a fixed divisor class.** For `2 ≤ d`, any
`A : MPSTensor d D`, and any positive `g`, there is a constant `c` such that for all `0 < ε ≤ 1`
and all `M ≥ 2` with `(M * g).gcd D.factorial = g` and `mpvState A (M * g) ≠ 0`, a unit vector
within `ε` of `normalizedMPVState A (M * g)` is prepared on `Geometry.ring (M * g)` in one round
of measurements and depth at most `c * Real.log (M / ε)`.

Source: arXiv:2307.01696, paragraph "Long-range MPS using measurements" and Supplemental Material,
proof of Theorem 1. -/
theorem exists_isOneRoundConversion_divisor_le_log {d D : ℕ} (hd2 : 2 ≤ d)
    (A : MPSTensor d D) (g : ℕ) [NeZero g] :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (M / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin (M * g) → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring (M * g)) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i))
            (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := by
  classical
  have hd : 0 < d := by omega
  have : NeZero d := ⟨hd.ne'⟩
  have hg1 : 1 ≤ g := NeZero.pos g
  obtain ⟨n, _, e, he0, b, Dj, Aj, σ, β, hN, hA, hσ, htr, hfix, hmix, hφ⟩ :=
    exists_divisor_normal_sectors_fixedPoints A g (NeZero.pos g)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨0, fun _ _ _ M _ _ hgcd h0 ↦ absurd ?_ h0⟩
    ext s; rw [mpvState_apply, ← (groupCfgEquiv e M).apply_symm_apply s, hφ M hgcd]; simp
  have : NeZero b := ⟨hb.ne'⟩
  have hDj : ∀ j, NeZero (Dj j) := fun j ↦ Matrix.neZero_of_trace_eq_one (htr j)
  set D' := ∑ j, Dj j
  set ι' : (j : Fin b) → Fin (Dj j) → Fin D' := flatCoord Dj
  have hι' : ∀ j, Function.Injective (ι' j) := fun j ↦ flatCoord_injective j
  have hdisj' : ∀ j j', j ≠ j' → ∀ a a', ι' j a ≠ ι' j' a' := fun j j' h ↦ flatCoord_ne h
  set AJ := MPSTensor.blockSum Aj ι' fun _ ↦ 1
  set ω : Fin b → Fin D' × Fin D' → ℂ := fun j ↦ embedPair (ι' j) (fixedPointPair (σ j))
  have hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0 := fun j j' ↦ by
    split_ifs with h
    · subst h; rw [inner_embedPair_self (hι' j), fixedPointPair_norm_sq (hσ j).posSemidef, htr j]
    · exact inner_embedPair_eq_zero_of_disjoint (hdisj' j j' h) _ _
  have hωS : ∀ j {K : ℕ} (c : Fin K → Fin D' × Fin D'), pairProductState (ω j) c ≠ 0 →
      ∀ k, c k ∈ blockPairs ι' := fun j _ c hc k ↦
    mem_blockPairs_of_pairProductState_embedPair_ne_zero j _ hc k
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ := exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨L₀, hL₀⟩ := exists_isInjectiveOn_block_blockSum hι' hdisj' hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle
  obtain ⟨K, hK, herr⟩ := exists_one_sub_norm_inner_sum_blockIsometryState_le hι' hdisj' hN hA hσ
    htr hfix hlam hmixle (γ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Cp, Lp, hCp⟩ := exists_isOneRoundConversion_group_of_isInjectiveOn hd2 e he0 D' b
  obtain ⟨C1, L1, hC1⟩ := exists_isOneRoundConversion_group_of_isInjectiveOn hd2 e he0 D' 1
  set Lmin := L₀ + Lp + L1 + 1
  obtain ⟨Ks, hKs⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (Lmin * g)
  set r := -(1 / 4 * Real.log t) with hr
  have hr0 : 0 < r := by have := Real.log_neg ht0 ht1; rw [hr]; linarith only [this]
  have hexp : ∀ q : ℕ, Real.exp (-(1 / 4) * q / correlationLength (t : ℂ)) =
      Real.exp (-(r * q)) := fun q ↦ by
    congr 1; rw [mul_div_right_comm, neg_div_correlationLength, hnorm, hr]; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := 1 / r
  set bq : ℝ := max (Real.log K) 0 / r + Lmin
  have hb1 : 1 ≤ bq := by
    have : 0 ≤ max (Real.log K) 0 / r := by positivity
    have h1 : (1 : ℝ) ≤ Lmin := by exact_mod_cast (show 1 ≤ Lmin by omega)
    linarith only [this, h1]
  set c₀ := a + bq / Real.log 2
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨4 * Cp * c₀ + C1 * c₀ + Ks / Real.log 2, fun ε hε hε1 M _ hM2 hgcd h0 ↦ ?_⟩
  have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hlog : Real.log 2 ≤ Real.log (M / ε) :=
    Real.log_le_log two_pos (hM2'.trans (le_div_self (by positivity) hε hε1))
  have hlog0 : 0 ≤ Real.log (M / ε) := hl2.le.trans hlog
  set Q := a * Real.log (M / ε) + bq
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ a * Real.log (M / ε) := by positivity
    linarith only [hb1, this]
  have hQc : Q ≤ c₀ * Real.log (M / ε) := by
    have hbl : bq ≤ bq / Real.log 2 * Real.log (M / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hb1)
    simp only [c₀, add_mul]; linarith only [hbl]
  have hc : ∀ T : ℕ, ((T : ℝ) ≤ 4 * Cp * c₀ * Real.log (M / ε) ∨
      (T : ℝ) ≤ C1 * c₀ * Real.log (M / ε) ∨ (T : ℝ) ≤ Ks / Real.log 2 * Real.log (M / ε)) →
      (T : ℝ) ≤ (4 * Cp * c₀ + C1 * c₀ + Ks / Real.log 2) * Real.log (M / ε) := fun _ ↦
    le_sum_three_mul_of_or (by positivity) (by positivity) (by positivity) hlog0
  let φ₀ : MPVSpace (Fin n) M := WithLp.toLp 2 fun x ↦ mpv A (groupCfgEquiv e M x)
  have hφ₀_eq : ∀ x, φ₀ x = ∑ j, β M j * mpv (Aj j) x := fun x ↦ hφ M hgcd x
  have hφ₀_ne : φ₀ ≠ 0 := (liftGroupState_inner_normalizedMPVState e A M 0).1 h0
  set q := ⌈Q⌉₊
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith only [hQ1])
  have hq0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith only [hQ1, hQq])
  have hLq : Lmin ≤ q := by
    have : (Lmin : ℝ) ≤ q := by
      have : 0 ≤ a * Real.log (M / ε) + max (Real.log K) 0 / r := by positivity
      linarith only [hQq, this]
    exact_mod_cast this
  have hqr : 1 / r * Real.log (M / ε) + (max (Real.log K) 0 / r + Lmin) ≤ (q : ℝ) := hQq
  have hMQ' : ¬q ≤ M → (M : ℝ) < Q := fun h ↦ Nat.lt_ceil.mp (not_le.mp h)
  clear_value q Q c₀ bq a
  by_cases hqM : q ≤ M
  · obtain ⟨m', ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqM
    have hinjℓ : ∀ k, IsInjectiveOn (Kraus.block AJ (ℓ k)) (blockPairs ι' : Set _) :=
      fun k ↦ hL₀ _ (by have := hℓq k; omega)
    have hβ : β M ≠ 0 := fun hβ0 ↦ hφ₀_ne (by ext x; rw [hφ₀_eq x]; simp [hβ0])
    set α := ghzAmplitude (β M)
    have hα : ∑ j, star (α j) * α j = 1 := ghzAmplitude_norm_sq hβ
    set ψ₀ : MPVSpace (Fin n) M := ∑ j, α j • blockIsometryState AJ (ω j) hsum
    have hψ_fun : (fun s ↦ liftGroupState e M ψ₀ s) =
        fun s ↦ ∑ j, α j * blockIsometryState AJ (ω j) hsum ((groupCfgEquiv e M).symm s) := by
      funext s; simp only [liftGroupState, ψ₀, PiLp.toLp_apply, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨liftGroupState e M ψ₀, Cp * (2 * q),
      (norm_liftGroupState e M ψ₀).trans (norm_sum_smul_blockIsometryState hι' hdisj'
        (fun j ↦ (hσ j).posSemidef) htr hα hsum hinjℓ),
      hc _ (Or.inl ?_), ?_, ?_⟩
    · push_cast; have : (0 : ℝ) ≤ Cp := Nat.cast_nonneg _; nlinarith only [hQ1, hQc, hqQ]
    · rw [hψ_fun]
      exact hCp AJ (blockPairs ι') ω hω α hα ℓ hsum (2 * q) (fun j c ↦ hωS j c)
        (fun k ↦ by have := hℓq k; omega) hℓ2 hinjℓ
    · rw [(liftGroupState_inner_normalizedMPVState e A M ψ₀).2.2.1]
      refine (herr (β M) hβ (m' + 1) ℓ hsum q hℓq hinjℓ φ₀ hφ₀_eq).trans ?_
      rw [hexp]
      have hMM : ((m' + 1 : ℕ) : ℝ) ≤ M := by rw [← hm]; exact_mod_cast Nat.div_le_self M q
      exact mul_mul_exp_neg_le_of_block_length hK (by linarith only [hM2']) hε hr0
        (Nat.cast_nonneg _) hMM hqr
  · have hMQ : (M : ℝ) < Q := hMQ' hqM
    have hψ1 := norm_normalizedMPVState h0
    by_cases hML : Lmin ≤ M
    · have hM1 : ∑ _ : Fin 1, M = M := by simp
      have hinjM : IsInjectiveOn (Kraus.block AJ M) (blockPairs ι' : Set _) := hL₀ M (by omega)
      obtain ⟨ω₁, hω₁, hω₁S, heq⟩ := exists_blockIsometryState_eq_smul hι' hdisj' hM1 hinjM
        (β M) φ₀ hφ₀_eq hφ₀_ne
      have hl1 : liftGroupState e M (blockIsometryState AJ ω₁ hM1) =
          normalizedMPVState A (M * g) :=
        (liftGroupState_inner_normalizedMPVState e A M _).2.2.2 heq
      refine ⟨normalizedMPVState A (M * g), C1 * M, hψ1, hc _ (Or.inr (Or.inl ?_)), ?_,
        one_sub_norm_inner_self_le hε hψ1⟩
      · push_cast; have : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hMQ.le.trans hQc) this
      · have hp := hC1 AJ (blockPairs ι') (fun _ : Fin 1 ↦ ω₁)
          (fun j j' ↦ by rw [ite_eq_left (Subsingleton.elim j j')]; exact hω₁) (fun _ ↦ 1)
          (by rw [Fin.sum_univ_one, star_one, mul_one])
          (fun _ : Fin 1 ↦ M) hM1 M (fun _ c ↦ hω₁S c) (fun _ ↦ by omega) (fun _ ↦ le_rfl)
          (fun _ ↦ hinjM)
        simpa only [Fin.sum_univ_one, one_mul, ← hl1, liftGroupState, PiLp.toLp_apply] using hp
    · refine ⟨normalizedMPVState A (M * g), Ks, hψ1, hc _ (Or.inr (Or.inr ?_)),
        exists_isOneRoundConversion_of_isPreparedInDepth
          (hKs (M * g) (hM2.trans (Nat.le_mul_of_pos_right M hg1))
            (Nat.mul_le_mul_right g (by omega)) _ hψ1)
          (normalizedMPVState_ne_zero_fun h0),
        one_sub_norm_inner_self_le hε hψ1⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- **Multi-round original-site preparation for a fixed divisor class.** For `2 ≤ d`, any
`A : MPSTensor d D`, and any positive `g`, there is a constant `c` such that for all `0 < ε ≤ 1`
and all `M ≥ 2` with `(M * g).gcd D.factorial = g` and `mpvState A (M * g) ≠ 0`, a unit vector
within `ε` of `normalizedMPVState A (M * g)` is prepared on `Geometry.ring (M * g)` in depth at
most `c * Real.log (Real.log (M / ε) + 1)`.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
and Supplemental Material, proof of Theorem 1. -/
theorem exists_isMeasurementConversion_divisor_le_log_log {d D : ℕ} (hd2 : 2 ≤ d)
    (A : MPSTensor d D) (g : ℕ) [NeZero g] :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (M / ε) + 1) ∧
        (∃ v : Fin (M * g) → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring (M * g)) T (fun σ ↦ ∏ i, v i (σ i))
            (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := by
  classical
  have hd : 0 < d := by omega
  have : NeZero d := ⟨hd.ne'⟩
  have hg1 : 1 ≤ g := NeZero.pos g
  obtain ⟨n, _, e, _, b, Dj, Aj, σ, β, hN, hA, hσ, htr, hfix, hmix, hφ⟩ :=
    exists_divisor_normal_sectors_fixedPoints A g (NeZero.pos g)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨0, fun _ _ _ M _ _ hgcd h0 ↦ absurd ?_ h0⟩
    ext s; rw [mpvState_apply, ← (groupCfgEquiv e M).apply_symm_apply s, hφ M hgcd]; simp
  have : NeZero b := ⟨hb.ne'⟩
  have hDj : ∀ j, NeZero (Dj j) := fun j ↦ Matrix.neZero_of_trace_eq_one (htr j)
  set D' := ∑ j, Dj j
  set ι' : (j : Fin b) → Fin (Dj j) → Fin D' := flatCoord Dj
  have hι' : ∀ j, Function.Injective (ι' j) := fun j ↦ flatCoord_injective j
  have hdisj' : ∀ j j', j ≠ j' → ∀ a a', ι' j a ≠ ι' j' a' := fun j j' h ↦ flatCoord_ne h
  set AJ := MPSTensor.blockSum Aj ι' fun _ ↦ 1
  set ω : Fin b → Fin D' × Fin D' → ℂ := fun j ↦ embedPair (ι' j) (fixedPointPair (σ j))
  have hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0 := fun j j' ↦ by
    split_ifs with h
    · subst h; rw [inner_embedPair_self (hι' j), fixedPointPair_norm_sq (hσ j).posSemidef, htr j]
    · exact inner_embedPair_eq_zero_of_disjoint (hdisj' j j' h) _ _
  have hωS : ∀ j {K : ℕ} (c : Fin K → Fin D' × Fin D'), pairProductState (ω j) c ≠ 0 →
      ∀ k, c k ∈ blockPairs ι' := fun j _ c hc k ↦
    mem_blockPairs_of_pairProductState_embedPair_ne_zero j _ hc k
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ := exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨L₀, hL₀⟩ := exists_isInjectiveOn_block_blockSum hι' hdisj' hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle
  obtain ⟨K, hK, herr⟩ := exists_one_sub_norm_inner_sum_blockIsometryState_le hι' hdisj' hN hA hσ
    htr hfix hlam hmixle (γ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨s, C, hs, hLs, hC⟩ := exists_isMeasurementConversion_group_sum_blockIsometryState
    hd2 e AJ (blockPairs ι') (b + 1) L₀ hL₀
  have hs0 : 0 < s := by omega
  obtain ⟨Ks, hKs⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (4 * s * g)
  set r := -(1 / 4 * Real.log t) with hr
  have hr0 : 0 < r := by have := Real.log_neg ht0 ht1; rw [hr]; linarith only [this]
  have hexp : ∀ q : ℕ, Real.exp (-(1 / 4) * q / correlationLength (t : ℂ)) =
      Real.exp (-(r * q)) := fun q ↦ by
    congr 1; rw [mul_div_right_comm, neg_div_correlationLength, hnorm, hr]; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := 1 / r
  set bq : ℝ := max (Real.log K) 0 / r + 4 * s + 1
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ bq := by positivity
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith only [hl2])
  set c₀ := (C : ℝ) * ((1 + Real.logb 2 (a + bq + 1)) / Real.log (1 + Real.log 2) + 1 / Real.log 2)
  have hc₀ : 0 ≤ c₀ := by
    have : 0 ≤ Real.logb 2 (a + bq + 1) := Real.logb_nonneg one_lt_two (by linarith only [ha0,
        hb0]); positivity
  refine ⟨c₀ + Ks / Real.log (1 + Real.log 2), fun ε hε hε1 M _ hM2 hgcd h0 ↦ ?_⟩
  have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hlog : Real.log 2 ≤ Real.log (M / ε) :=
    Real.log_le_log two_pos (hM2'.trans (le_div_self (by positivity) hε hε1))
  have hLX : Real.log (1 + Real.log 2) ≤ Real.log (Real.log (M / ε) + 1) :=
    Real.log_le_log (by positivity) (by linarith only [hlog])
  have hc : ∀ T : ℕ, ((T : ℝ) ≤ c₀ * Real.log (Real.log (M / ε) + 1) ∨ T ≤ Ks) →
      (T : ℝ) ≤ (c₀ + Ks / Real.log (1 + Real.log 2)) * Real.log (Real.log (M / ε) + 1) :=
    fun T hT ↦ by
      have h1 : 0 ≤ c₀ * Real.log (Real.log (M / ε) + 1) := by
        have := hμ.le.trans hLX; positivity
      have h2 : (Ks : ℝ) ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (M / ε) + 1) :=
        calc (Ks : ℝ) = Ks / Real.log (1 + Real.log 2) * Real.log (1 + Real.log 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hLX (div_nonneg (Nat.cast_nonneg _) hμ.le)
      have h3 : 0 ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (M / ε) + 1) := by
        have := hμ.le.trans hLX; positivity
      rw [add_mul]; rcases hT with h | h
      · linarith only [h3, h]
      · have : (T : ℝ) ≤ Ks := by exact_mod_cast h
        linarith only [h1, h2, this]
  let φ₀ : MPVSpace (Fin n) M := WithLp.toLp 2 fun x ↦ mpv A (groupCfgEquiv e M x)
  have hφ₀_eq : ∀ x, φ₀ x = ∑ j, β M j * mpv (Aj j) x := fun x ↦ hφ M hgcd x
  have hφ₀_ne : φ₀ ≠ 0 := (liftGroupState_inner_normalizedMPVState e A M 0).1 h0
  have hlog0 : 0 ≤ Real.log (M / ε) := hl2.le.trans hlog
  set Q := a * Real.log (M / ε) + bq
  set q := ⌈Q⌉₊
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4s : 4 * s ≤ q := by
    have : ((4 * s : ℕ) : ℝ) ≤ q := by
      push_cast
      have : (0 : ℝ) ≤ a * Real.log (M / ε) + max (Real.log K) 0 / r + 1 := by positivity
      linarith only [hQq, this]
    exact_mod_cast this
  have hqr : 1 / r * Real.log (M / ε) + (max (Real.log K) 0 / r + (4 * s + 1)) ≤ (q : ℝ) := by
    rw [← add_assoc (max (Real.log K) 0 / r)]; exact hQq
  have hMQ' : ¬q ≤ M → (M : ℝ) < Q := fun h ↦ Nat.lt_ceil.mp (not_le.mp h)
  clear_value q
  by_cases hqM : q ≤ M
  · have hq0 : 0 < q := by omega
    obtain ⟨m', ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqM
    have hinjℓ : ∀ k, IsInjectiveOn (Kraus.block AJ (ℓ k)) (blockPairs ι' : Set _) :=
      fun k ↦ hL₀ _ (by have := hℓq k; omega)
    have hβ : β M ≠ 0 := fun hβ0 ↦ hφ₀_ne (by ext x; rw [hφ₀_eq x]; simp [hβ0])
    set α := ghzAmplitude (β M)
    have hα : ∑ j, star (α j) * α j = 1 := ghzAmplitude_norm_sq hβ
    obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 h4s
    set ψ₀ : MPVSpace (Fin n) M := ∑ j, α j • blockIsometryState AJ (ω j) hsum
    have hψ_fun : (fun x ↦ liftGroupState e M ψ₀ x) =
        fun x ↦ ∑ j, α j * blockIsometryState AJ (ω j) hsum ((groupCfgEquiv e M).symm x) := by
      funext x; simp only [liftGroupState, ψ₀, PiLp.toLp_apply, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨liftGroupState e M ψ₀, C * (h + 1),
      (norm_liftGroupState e M ψ₀).trans (norm_sum_smul_blockIsometryState hι' hdisj'
        (fun j ↦ (hσ j).posSemidef) htr hα hsum hinjℓ),
      hc _ (Or.inl ?_), ?_, ?_⟩
    · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
      have h2h : (2 : ℝ) ^ h ≤ q := by
        have hnat : 2 ^ h ≤ q := ((Nat.pow_le_pow_right two_pos (by omega)).trans
          (Nat.le_mul_of_pos_right (2 ^ (h + 2)) hs0)).trans hh1
        exact_mod_cast hnat
      linarith only [hqQ, h2h]
    · rw [hψ_fun]
      exact hC (by omega) h ℓ hsum (fun k ↦ hh1.trans (hℓq k))
        (fun k ↦ (hℓ2 k).trans (by
          rw [show 2 ^ (h + 1) * (8 * s) = 2 * (2 ^ (h + 1) * (4 * s)) by ring]; omega))
        ω hω (fun j x ↦ hωS j x) α hα
    · rw [(liftGroupState_inner_normalizedMPVState e A M ψ₀).2.2.1]
      refine (herr (β M) hβ (m' + 1) ℓ hsum q hℓq hinjℓ φ₀ hφ₀_eq).trans ?_
      rw [hexp]
      have hMM : ((m' + 1 : ℕ) : ℝ) ≤ M := by rw [← hm]; exact_mod_cast Nat.div_le_self M q
      exact mul_mul_exp_neg_le_of_block_length hK (by linarith only [hM2']) hε hr0
        (by positivity) hMM hqr
  · have hMQ : (M : ℝ) < Q := hMQ' hqM
    have hψ1 := norm_normalizedMPVState h0
    by_cases hM4 : 4 * s ≤ M
    · have hM1 : ∑ _ : Fin 1, M = M := by simp
      obtain ⟨ω₁, hω₁, hω₁S, heq⟩ := exists_blockIsometryState_eq_smul hι' hdisj' hM1
        (hL₀ M (by omega)) (β M) φ₀ hφ₀_eq hφ₀_ne
      obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 hM4
      have hl1 : liftGroupState e M (blockIsometryState AJ ω₁ hM1) =
          normalizedMPVState A (M * g) :=
        (liftGroupState_inner_normalizedMPVState e A M _).2.2.2 heq
      refine ⟨normalizedMPVState A (M * g), C * (h + 1), hψ1, hc _ (Or.inl ?_), ?_,
        one_sub_norm_inner_self_le hε hψ1⟩
      · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
        have h2h : (2 : ℝ) ^ h ≤ M := by
          have hnat : 2 ^ h ≤ M := ((Nat.pow_le_pow_right two_pos (by omega)).trans
            (Nat.le_mul_of_pos_right (2 ^ (h + 2)) hs0)).trans hh1
          exact_mod_cast hnat
        linarith only [hMQ, h2h]
      · have hp := hC (b := 1) (by omega) h (fun _ : Fin 1 ↦ M) hM1 (fun _ ↦ hh1)
          (fun _ ↦ by
            rw [show 2 ^ (h + 1) * (8 * s) = 2 * (2 ^ (h + 1) * (4 * s)) by ring]; omega)
          (fun _ ↦ ω₁)
          (fun j j' ↦ by rw [ite_eq_left (Subsingleton.elim j j')]; exact hω₁)
          (fun _ x ↦ hω₁S x) (fun _ ↦ 1) (by rw [Fin.sum_univ_one, star_one, mul_one])
        simpa only [Fin.sum_univ_one, one_mul, ← hl1, liftGroupState, PiLp.toLp_apply] using hp
    · refine ⟨normalizedMPVState A (M * g), Ks, hψ1, hc _ (Or.inr le_rfl),
        (hKs (M * g) (hM2.trans (Nat.le_mul_of_pos_right M hg1))
          (Nat.mul_le_mul_right g (by omega)) _ hψ1).exists_isMeasurementConversion
          (normalizedMPVState_ne_zero_fun h0),
        one_sub_norm_inner_self_le hε hψ1⟩

end PerDivisor

/-! ### Original-site preparation of all translation-invariant MPS -/

section AllTranslationInvariant

private theorem transport_oneRound_eq {d D N₁ N₂ : ℕ} (h : N₁ = N₂) {A : MPSTensor d D}
    {c ε : ℝ} {B : ℝ}
    (H : ∃ (ψ : MPVSpace (Fin d) N₁) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * B ∧
      (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N₁ → Fin d → ℂ,
        IsOneRoundConversion (Geometry.ring N₁) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
      1 - ‖⟪ψ, normalizedMPVState A N₁⟫_ℂ‖ ≤ ε) :
    ∃ (ψ : MPVSpace (Fin d) N₂) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * B ∧
      (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N₂ → Fin d → ℂ,
        IsOneRoundConversion (Geometry.ring N₂) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
      1 - ‖⟪ψ, normalizedMPVState A N₂⟫_ℂ‖ ≤ ε := by
  subst h; exact H

private theorem transport_measurement_eq {d D N₁ N₂ : ℕ} (h : N₁ = N₂) {A : MPSTensor d D}
    {c ε : ℝ} {B : ℝ}
    (H : ∃ (ψ : MPVSpace (Fin d) N₁) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * B ∧
      (∃ v : Fin N₁ → Fin d → ℂ,
        IsMeasurementConversion (Geometry.ring N₁) T (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
      1 - ‖⟪ψ, normalizedMPVState A N₁⟫_ℂ‖ ≤ ε) :
    ∃ (ψ : MPVSpace (Fin d) N₂) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * B ∧
      (∃ v : Fin N₂ → Fin d → ℂ,
        IsMeasurementConversion (Geometry.ring N₂) T (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
      1 - ‖⟪ψ, normalizedMPVState A N₂⟫_ℂ‖ ≤ ε := by
  subst h; exact H

/-- **All translation-invariant MPS prepared in depth `O(log(N/ε))` on original sites.** For every
tensor `A : MPSTensor d D`, with no normality, canonical-form, injectivity, or period assumption,
there is a constant `c` depending only on `A` such that for every `0 < ε ≤ 1` and every chain
length `N ≥ 2` with `mpvState A N ≠ 0`, a unit vector within overlap error `ε` of
`normalizedMPVState A N` is prepared on `Geometry.ring N` with one round of measurements in depth
at most `c * Real.log (N / ε)`.

Source: arXiv:2307.01696, paragraph "Long-range MPS using measurements" and Supplemental Material,
proof of Theorem 1. -/
theorem exists_isOneRoundConversion_le_log_arbitrary {d D : ℕ} (A : MPSTensor d D) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  classical
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · refine ⟨0, fun ε hε _ N _ _ h0 ↦ ⟨_, 0, norm_normalizedMPVState h0, by simp,
      exists_isOneRoundConversion_of_isPreparedInDepth
        (isPreparedInDepth_zero_of_le_one (by omega) _) (normalizedMPVState_ne_zero_fun h0),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  have hdiv : ∀ g : ℕ, ∃ c : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (M / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin (M * g) → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring (M * g)) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i))
            (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := fun g ↦ by
    by_cases hg : 0 < g
    · have : NeZero g := ⟨hg.ne'⟩
      obtain ⟨c, hc⟩ := exists_isOneRoundConversion_divisor_le_log hd2 A g
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  choose cdiv hcdiv using hdiv
  obtain ⟨K₀, hK₀⟩ := exists_isPreparedInDepth_of_norm_eq_one (by omega : 0 < d) (2 * D.factorial)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set cmax : ℝ := ∑ g ∈ D.factorial.divisors, max (cdiv g) 0
  have hcmax0 : 0 ≤ cmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨cmax + K₀ / Real.log 2, fun ε hε hε1 N _ hN2 h0 ↦ ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2'.trans (le_div_self (by positivity) hε hε1))
  have hlogN0 : 0 ≤ Real.log (N / ε) := hl2.le.trans hlogN
  by_cases hshort : N < 2 * D.factorial
  · have hψ1 := norm_normalizedMPVState h0
    refine ⟨normalizedMPVState A N, K₀, hψ1, ?_,
      exists_isOneRoundConversion_of_isPreparedInDepth (hK₀ N hN2 hshort.le _ hψ1)
        (normalizedMPVState_ne_zero_fun h0),
      one_sub_norm_inner_self_le hε hψ1⟩
    have h1 : 0 ≤ cmax * Real.log (N / ε) := by positivity
    have h2 : (K₀ : ℝ) ≤ K₀ / Real.log 2 * Real.log (N / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _)
    rw [add_mul]; linarith only [h1, h2]
  · push Not at hshort
    let g := N.gcd D.factorial
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgN : g ∣ N := Nat.gcd_dvd_left _ _
    have hg_mem : g ∈ D.factorial.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.factorial_pos D).ne'⟩
    have hg_le : g ≤ D.factorial := Nat.gcd_le_right N (Nat.factorial_pos D)
    let M := N / g
    have hMg : M * g = N := Nat.div_mul_cancel hgN
    have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le hg).mpr (by omega)
    have : NeZero M := ⟨by omega⟩
    have hgcd : (M * g).gcd D.factorial = g := by rw [hMg]
    have h0' : mpvState A (M * g) ≠ 0 := by rwa [hMg]
    obtain ⟨ψ, T, hψ1, hT, hprep, herr⟩ := hcdiv g hg ε hε hε1 M hM2 hgcd h0'
    have hlogM : Real.log (M / ε) ≤ Real.log (N / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.div_le_self N g) hε.le)
    have hlogM0 : 0 ≤ Real.log (M / ε) :=
      hl2.le.trans (Real.log_le_log two_pos ((by exact_mod_cast hM2 : (2 : ℝ) ≤ M).trans
        (le_div_self (by positivity) hε hε1)))
    have hcg : cdiv g ≤ cmax := (le_max_left _ _).trans
      (Finset.single_le_sum (fun x _ ↦ le_max_right (cdiv x) 0) hg_mem)
    have hT' : (T : ℝ) ≤ (cmax + K₀ / Real.log 2) * Real.log (N / ε) := by
      have hK0 : 0 ≤ K₀ / Real.log 2 * Real.log (N / ε) := by positivity
      calc (T : ℝ) ≤ cdiv g * Real.log (M / ε) := hT
        _ ≤ cmax * Real.log (M / ε) := mul_le_mul_of_nonneg_right hcg hlogM0
        _ ≤ cmax * Real.log (N / ε) := mul_le_mul_of_nonneg_left hlogM hcmax0
        _ ≤ (cmax + K₀ / Real.log 2) * Real.log (N / ε) := by rw [add_mul]; linarith only [hK0]
    exact transport_oneRound_eq hMg ⟨ψ, T, hψ1, hT', hprep, herr⟩

/-- **All translation-invariant MPS prepared in depth `O(log(log(N/ε) + 1))` on original sites.**
For every tensor `A : MPSTensor d D`, with no normality, canonical-form, injectivity, or period
assumption, there is a constant `c` depending only on `A` such that for every `0 < ε ≤ 1` and
every chain length `N ≥ 2` with `mpvState A N ≠ 0`, a unit vector within overlap error `ε` of
`normalizedMPVState A N` is prepared on `Geometry.ring N` with measurement rounds in depth at most
`c * Real.log (Real.log (N / ε) + 1)`.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
and Supplemental Material, proof of Theorem 1. -/
theorem exists_isMeasurementConversion_le_log_log_arbitrary {d D : ℕ} (A : MPSTensor d D) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  classical
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · refine ⟨0, fun ε hε _ N _ _ h0 ↦ ⟨_, 0, norm_normalizedMPVState h0, by simp,
      (isPreparedInDepth_zero_of_le_one (by omega) _).exists_isMeasurementConversion
        (normalizedMPVState_ne_zero_fun h0),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  have hdiv : ∀ g : ℕ, ∃ c : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (M / ε) + 1) ∧
        (∃ v : Fin (M * g) → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring (M * g)) T (fun σ ↦ ∏ i, v i (σ i))
            (fun s ↦ ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := fun g ↦ by
    by_cases hg : 0 < g
    · have : NeZero g := ⟨hg.ne'⟩
      obtain ⟨c, hc⟩ := exists_isMeasurementConversion_divisor_le_log_log hd2 A g
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  choose cdiv hcdiv using hdiv
  obtain ⟨K₀, hK₀⟩ := exists_isPreparedInDepth_of_norm_eq_one (by omega : 0 < d) (2 * D.factorial)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith only [hl2])
  set cmax : ℝ := ∑ g ∈ D.factorial.divisors, max (cdiv g) 0
  have hcmax0 : 0 ≤ cmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨cmax + K₀ / Real.log (1 + Real.log 2), fun ε hε hε1 N _ hN2 h0 ↦ ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2'.trans (le_div_self (by positivity) hε hε1))
  have hLX : Real.log (1 + Real.log 2) ≤ Real.log (Real.log (N / ε) + 1) :=
    Real.log_le_log (by positivity) (by linarith only [hlogN])
  have hLX0 : 0 ≤ Real.log (Real.log (N / ε) + 1) := hμ.le.trans hLX
  by_cases hshort : N < 2 * D.factorial
  · have hψ1 := norm_normalizedMPVState h0
    refine ⟨normalizedMPVState A N, K₀, hψ1, ?_,
      (hK₀ N hN2 hshort.le _ hψ1).exists_isMeasurementConversion
        (normalizedMPVState_ne_zero_fun h0),
      one_sub_norm_inner_self_le hε hψ1⟩
    have h1 : 0 ≤ cmax * Real.log (Real.log (N / ε) + 1) := by positivity
    have h2 : (K₀ : ℝ) ≤ K₀ / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      exact mul_le_mul_of_nonneg_left hLX (Nat.cast_nonneg _)
    rw [add_mul]; linarith only [h1, h2]
  · push Not at hshort
    let g := N.gcd D.factorial
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgN : g ∣ N := Nat.gcd_dvd_left _ _
    have hg_mem : g ∈ D.factorial.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.factorial_pos D).ne'⟩
    have hg_le : g ≤ D.factorial := Nat.gcd_le_right N (Nat.factorial_pos D)
    let M := N / g
    have hMg : M * g = N := Nat.div_mul_cancel hgN
    have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le hg).mpr (by omega)
    have : NeZero M := ⟨by omega⟩
    have hgcd : (M * g).gcd D.factorial = g := by rw [hMg]
    have h0' : mpvState A (M * g) ≠ 0 := by rwa [hMg]
    obtain ⟨ψ, T, hψ1, hT, hprep, herr⟩ := hcdiv g hg ε hε hε1 M hM2 hgcd h0'
    have hlogM : Real.log 2 ≤ Real.log (M / ε) :=
      Real.log_le_log two_pos ((by exact_mod_cast hM2 : (2 : ℝ) ≤ M).trans
        (le_div_self (by positivity) hε hε1))
    have hlogMN : Real.log (M / ε) ≤ Real.log (N / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.div_le_self N g) hε.le)
    have hLM : Real.log (Real.log (M / ε) + 1) ≤ Real.log (Real.log (N / ε) + 1) :=
      Real.log_le_log (by linarith only [hl2, hlogM]) (by linarith only [hlogMN])
    have hLM0 : 0 ≤ Real.log (Real.log (M / ε) + 1) :=
      hμ.le.trans (Real.log_le_log (by positivity) (by linarith only [hlogM]))
    have hcg : cdiv g ≤ cmax := (le_max_left _ _).trans
      (Finset.single_le_sum (fun x _ ↦ le_max_right (cdiv x) 0) hg_mem)
    have hT' : (T : ℝ) ≤ (cmax + K₀ / Real.log (1 + Real.log 2)) *
        Real.log (Real.log (N / ε) + 1) := by
      have hK0 : 0 ≤ K₀ / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
        positivity
      calc (T : ℝ) ≤ cdiv g * Real.log (Real.log (M / ε) + 1) := hT
        _ ≤ cmax * Real.log (Real.log (M / ε) + 1) := mul_le_mul_of_nonneg_right hcg hLM0
        _ ≤ cmax * Real.log (Real.log (N / ε) + 1) := mul_le_mul_of_nonneg_left hLM hcmax0
        _ ≤ (cmax + K₀ / Real.log (1 + Real.log 2)) * Real.log (Real.log (N / ε) + 1) := by
          rw [add_mul]; linarith only [hK0]
    exact transport_measurement_eq hMg ⟨ψ, T, hψ1, hT', hprep, herr⟩

end AllTranslationInvariant

end MPSPreparation
