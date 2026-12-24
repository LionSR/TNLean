/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Circuit.RingUnblock
public import TNLean.MPS.Preparation.Measurement.SupportedBlockApproximation
import TNLean.MPS.Preparation.Measurement.OverlappingMeasurementPreparation
import TNLean.MPS.Preparation.Measurement.CoherentBlockTreePreparation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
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

/-- A state of `M` grouped sites, read on the `M g` original sites. -/
noncomputable def liftGroupState {d g n : ℕ} (e : Fin n ≃ Cfg d g) (M : ℕ)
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

end Lift

/-! ### Per-divisor preparation on original sites -/

section PerDivisor

/-- **Preparation for a fixed divisor class.** Let `Prep N T ψ` say that `ψ` is prepared in depth
`T` on a ring of `N` sites. If there are circuits for block states of grouped tensors on the
original sites with rate `f`, and short rings are prepared in bounded depth, then the normalized
periodic states at the lengths `M g` with `gcd(M g, D!) = g` are prepared with error `ε` in depth
at most `c f(log(M/ε))`. -/
theorem exists_preparation_divisor {d D : ℕ} [NeZero d] (A : MPSTensor d D) (g : ℕ) [NeZero g]
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop} {f : ℝ → ℝ}
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    (hprep : ∀ {n : ℕ} [NeZero n] (e : Fin n ≃ Cfg d g), e 0 = 0 → ∀ b,
      HasBlockStateCircuits (fun M T ψ ↦ Prep (M * g) T (liftGroupState e M ψ)) f b)
    (hshort : ∀ L, ∃ Ks, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 →
      Prep N Ks ψ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ M : ℕ, 2 ≤ M →
      (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (M / ε)) ∧
        Prep (M * g) T ψ ∧ 1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := by
  obtain ⟨n, _, e, he0, b, Dj, Aj, σ, β, hN, hA, hσ, htr, hfix, hmix, hφ⟩ :=
    exists_divisor_normal_sectors_fixedPoints A g (NeZero.pos g)
  obtain ⟨c, hc⟩ := exists_preparation_of_normal_sectors hN hA hσ htr hfix hmix
    (fun M ↦ (M * g).gcd D.factorial = g ∧ mpvState A (M * g) ≠ 0)
    (fun M ↦ WithLp.toLp 2 fun x ↦ mpv A (groupCfgEquiv e M x)) β
    (fun M h ↦ (liftGroupState_inner_normalizedMPVState e A M 0).1 h.2)
    (fun M _ h x ↦ hφ M h.1 x) hf0 hf (hprep e he0 b) fun L ↦ by
      obtain ⟨Ks, hKs⟩ := hshort (L * g)
      exact ⟨Ks, fun M hM hML ψ hψ ↦ hKs (M * g)
        (hM.trans (Nat.le_mul_of_pos_right M (NeZero.pos g)))
        (Nat.mul_lt_mul_of_pos_right hML (NeZero.pos g)) _ ((norm_liftGroupState e M ψ).trans hψ)⟩
  refine ⟨c, fun ε hε hε1 M hM hgcd h0 ↦ ?_⟩
  obtain ⟨ψ, T, hψ, hT, hp, herr⟩ := hc ε hε hε1 M hM ⟨hgcd, h0⟩
  refine ⟨liftGroupState e M ψ, T, (norm_liftGroupState e M ψ).trans hψ, hT, hp, ?_⟩
  rwa [(liftGroupState_inner_normalizedMPVState e A M ψ).2.2.1]

/-- One round of measurements for the labels and one unitary per block are circuits, on the
original sites, for block states of grouped tensors, of linear rate. -/
private theorem hasBlockStateCircuits_group_isOneRoundConversion {d g n : ℕ} [NeZero d] [NeZero g]
    [NeZero n] (hd : 2 ≤ d) (e : Fin n ≃ Cfg d g) (he0 : e 0 = 0) (b : ℕ) :
    HasBlockStateCircuits (d := n) (fun M T ψ ↦ ∃ T₁ T₂, T₁ + T₂ ≤ T ∧
      ∃ v : Fin (M * g) → Fin d → ℂ, IsOneRoundConversion (Geometry.ring (M * g)) T₁ T₂
        (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ liftGroupState e M ψ s)) (fun x ↦ x) b := by
  intro D A S L hinj
  obtain ⟨C, L₁, hC⟩ := exists_isOneRoundConversion_group_of_isInjectiveOn hd e he0 D b
  obtain ⟨C', L₁', hC'⟩ := exists_isOneRoundConversion_group_of_isInjectiveOn hd e he0 D 1
  refine ⟨L + L₁ + L₁', fun q ↦ 2 * (C + C') * q, by omega, exists_linear_cost_le _, ?_, ?_⟩
  all_goals
    intro M N _ _ ℓ hN q hq hℓq hℓ2 ω hω hωS α hα
    simp only [liftGroupState, PiLp.toLp_apply, sum_smul_blockIsometryState_apply]
  · obtain ⟨T₁, T₂, hT, h⟩ := hC A S ω hω α hα ℓ hN (2 * q) hωS
      (fun k ↦ by have := hℓq k; omega) hℓ2 fun k ↦ hinj _ (by have := hℓq k; omega)
    exact ⟨T₁, T₂, hT.trans (by nlinarith only []), h⟩
  · obtain ⟨T₁, T₂, hT, h⟩ := hC' A S ω hω α hα ℓ hN (2 * q) hωS
      (fun k ↦ by have := hℓq k; omega) hℓ2 fun k ↦ hinj _ (by have := hℓq k; omega)
    exact ⟨T₁, T₂, hT.trans (by nlinarith only []), h⟩

/-- The supported polar trees are circuits, on the original sites, for block states of grouped
tensors, with the rate `log(x + 1)`. -/
private theorem hasBlockStateCircuits_group_isMeasurementConversion {d g n : ℕ} [NeZero g]
    (hd : 2 ≤ d) (e : Fin n ≃ Cfg d g) (b : ℕ) :
    HasBlockStateCircuits (d := n) (fun M T ψ ↦ ∃ v : Fin (M * g) → Fin d → ℂ,
      IsMeasurementConversion (Geometry.ring (M * g)) T (fun σ ↦ ∏ i, v i (σ i))
        (fun s ↦ liftGroupState e M ψ s)) (fun x ↦ Real.log (x + 1)) b := by
  intro D A S L hinj
  obtain ⟨s, C, hs, hLs, hC⟩ := exists_isMeasurementConversion_group_sum_blockIsometryState
    hd e A S (b + 1) L hinj
  have key (b' : ℕ) (hb' : b' ≤ b + 1) := preparesBlockStates_of_tree (d := n) (s := s) (C := C)
    (Prep := fun M T ψ ↦ ∃ v : Fin (M * g) → Fin d → ℂ,
        IsMeasurementConversion (Geometry.ring (M * g)) T (fun σ ↦ ∏ i, v i (σ i))
          (fun s ↦ liftGroupState e M ψ s))
    (fun hT ⟨v, hv⟩ ↦ ⟨v, hv.mono hT⟩) A S (by omega)
    fun h M N _ _ ℓ hN h1 h2 (ω : Fin b' → _) hω hωS α hα ↦ by
      simpa only [liftGroupState, PiLp.toLp_apply, sum_smul_blockIsometryState_apply] using
        hC hb' h ℓ hN h1 h2 ω hω hωS α hα
  exact ⟨4 * s, _, by omega, exists_tree_cost_le C, key b (by omega), key 1 (by omega)⟩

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
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc⟩ := exists_preparation_divisor A g (f := fun x ↦ x)
    (Prep := fun N T ψ ↦ ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
      IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s))
    (Real.log_pos one_lt_two) (monotone_id.monotoneOn _)
    (hasBlockStateCircuits_group_isOneRoundConversion hd2)
    (exists_isOneRoundConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 M _ ↦ hc ε hε hε1 M⟩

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
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc⟩ := exists_preparation_divisor A g
    (Prep := fun N T ψ ↦ ∃ v : Fin N → Fin d → ℂ,
      IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s))
    log_log_two_add_one_pos monotoneOn_log_add_one
    (fun e _ ↦ hasBlockStateCircuits_group_isMeasurementConversion hd2 e)
    (exists_isMeasurementConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 M _ ↦ hc ε hε hε1 M⟩

end PerDivisor

/-! ### Original-site preparation of all translation-invariant MPS -/

section AllTranslationInvariant

/-- **From the divisor classes to every length.** If for every `g ≥ 1` the normalized periodic
states at the lengths `M g`, `M ≥ 2`, with `gcd(M g, D!) = g` are prepared with error `ε` in depth
at most `c_g f(log(M/ε))`, and short rings are prepared in bounded depth, then the normalized
periodic states at all lengths `N ≥ 2` are prepared in depth at most `c f(log(N/ε))`: every
`N ≥ 2 D!` belongs to one of the finitely many classes `g ∣ D!`. -/
theorem exists_preparation_of_divisors {d D : ℕ} (A : MPSTensor d D)
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop} {f : ℝ → ℝ}
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    (hdiv : ∀ (g : ℕ) [NeZero g], ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M],
      2 ≤ M → (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (M / ε)) ∧
        Prep (M * g) T ψ ∧ 1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε)
    (hshort : ∀ L, ∃ Ks, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 →
      Prep N Ks ψ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ, 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (N / ε)) ∧
        Prep N T ψ ∧ 1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  have hdiv' : ∀ g : ℕ, ∃ c : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M],
      2 ≤ M → (M * g).gcd D.factorial = g → mpvState A (M * g) ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) (M * g)) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (M / ε)) ∧
        Prep (M * g) T ψ ∧ 1 - ‖⟪ψ, normalizedMPVState A (M * g)⟫_ℂ‖ ≤ ε := fun g ↦ by
    by_cases hg : 0 < g
    · have : NeZero g := ⟨hg.ne'⟩
      exact (hdiv g).imp fun _ hc _ ↦ hc
    · exact ⟨0, fun h ↦ absurd h hg⟩
  choose cdiv hcdiv using hdiv'
  obtain ⟨K₀, hK₀⟩ := hshort (2 * D.factorial)
  set cmax : ℝ := ∑ g ∈ D.factorial.divisors, max (cdiv g) 0
  have hcmax0 : 0 ≤ cmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  -- The logarithmic scale is at least `log 2`, where `f` is positive and monotone.
  have hscale : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {N : ℕ}, 2 ≤ N →
      Real.log 2 ≤ Real.log (N / ε) := fun hε hε1 N hN ↦
    Real.log_le_log two_pos ((by exact_mod_cast hN : (2 : ℝ) ≤ N).trans
      (le_div_self (Nat.cast_nonneg N) hε hε1))
  have hpos : ∀ {x}, Real.log 2 ≤ x → f (Real.log 2) ≤ f x := fun hx ↦
    hf Set.self_mem_Ici hx hx
  refine ⟨cmax + K₀ / f (Real.log 2), fun ε hε hε1 N hN2 h0 ↦ ?_⟩
  have hfN := hpos (hscale hε hε1 hN2)
  have hK0 : (K₀ : ℝ) ≤ K₀ / f (Real.log 2) * f (Real.log (N / ε)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hf0]
    exact mul_le_mul_of_nonneg_left hfN (Nat.cast_nonneg _)
  rw [add_mul]
  by_cases hshort : N < 2 * D.factorial
  · have hψ1 := norm_normalizedMPVState h0
    refine ⟨_, K₀, hψ1, ?_, hK₀ N hN2 hshort _ hψ1, one_sub_norm_inner_self_le hε hψ1⟩
    linarith only [hK0, mul_nonneg hcmax0 (hf0.le.trans hfN)]
  · obtain ⟨g, hgdef⟩ : ∃ g, g = N.gcd D.factorial := ⟨_, rfl⟩
    have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_mem : g ∈ D.factorial.divisors :=
      Nat.mem_divisors.mpr ⟨hgdef ▸ Nat.gcd_dvd_right _ _, (Nat.factorial_pos D).ne'⟩
    have hg_le : g ≤ D.factorial := Nat.divisor_le hg_mem
    obtain ⟨M, rfl⟩ : ∃ M, N = M * g :=
      ⟨N / g, (Nat.div_mul_cancel (hgdef ▸ Nat.gcd_dvd_left _ _)).symm⟩
    have hM2 : 2 ≤ M := by
      by_contra h
      exact hshort ((Nat.mul_le_mul (show M ≤ 1 by omega) hg_le).trans_lt
        (by have := Nat.factorial_pos D; omega))
    have : NeZero M := ⟨by omega⟩
    obtain ⟨ψ, T, hψ1, hT, hprep, herr⟩ := hcdiv g hg ε hε hε1 M hM2 hgdef.symm h0
    have hM := hscale hε hε1 hM2
    have hMN : f (Real.log (M / ε)) ≤ f (Real.log ((M * g : ℕ) / ε)) := by
      refine hf hM (hscale hε hε1 hN2) (Real.log_le_log ?_ (div_le_div_of_nonneg_right ?_ hε.le))
      · exact div_pos (Nat.cast_pos.2 (by omega)) hε
      · exact_mod_cast Nat.le_mul_of_pos_right M hg
    have hcg : cdiv g ≤ cmax := (le_max_left _ _).trans
      (Finset.single_le_sum (fun x _ ↦ le_max_right (cdiv x) 0) hg_mem)
    refine ⟨ψ, T, hψ1, ?_, hprep, herr⟩
    calc (T : ℝ) ≤ cdiv g * f (Real.log (M / ε)) := hT
      _ ≤ cmax * f (Real.log (M / ε)) :=
          mul_le_mul_of_nonneg_right hcg (hf0.le.trans (hpos hM))
      _ ≤ cmax * f (Real.log ((M * g : ℕ) / ε)) := mul_le_mul_of_nonneg_left hMN hcmax0
      _ ≤ _ := by linarith only [hK0, (Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)]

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
        (isPreparedInDepth_zero_of_le_one (by omega) _) (coe_ne_zero_of_norm_eq_one (norm_normalizedMPVState h0)),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  obtain ⟨c, hc⟩ := exists_preparation_of_divisors A (f := fun x ↦ x)
    (Prep := fun N T ψ ↦ ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
      IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s))
    (Real.log_pos one_lt_two) (monotone_id.monotoneOn _)
    (fun g _ ↦ exists_isOneRoundConversion_divisor_le_log hd2 A g)
    (exists_isOneRoundConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 N _ ↦ hc ε hε hε1 N⟩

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
        (coe_ne_zero_of_norm_eq_one (norm_normalizedMPVState h0)),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  obtain ⟨c, hc⟩ := exists_preparation_of_divisors A
    (Prep := fun N T ψ ↦ ∃ v : Fin N → Fin d → ℂ,
      IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun s ↦ ψ s))
    log_log_two_add_one_pos monotoneOn_log_add_one
    (fun g _ ↦ exists_isMeasurementConversion_divisor_le_log_log hd2 A g)
    (exists_isMeasurementConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 N _ ↦ hc ε hε hε1 N⟩

end AllTranslationInvariant

end MPSPreparation
