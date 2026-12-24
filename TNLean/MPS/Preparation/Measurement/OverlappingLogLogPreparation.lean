/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.RepeatedBlockSum
import TNLean.MPS.Preparation.Measurement.OverlappingMeasurementPreparation
import TNLean.MPS.Preparation.Measurement.CoherentBlockTreePreparation
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.CanonicalForm.BNTPresentation.RepresentativeAfterBlocking
import QICLean.Analysis.Norm.UnitNormalizationDistance
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Preparation.BlockSum.BlockSumUnitary
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockStates
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation
import QICLean.Kraus.Transfer

/-!
# Non-normal canonical states in double-logarithmic measurement depth

Combine the amplitude-uniform overlapping-sector approximation with a coherent supported
polar tree. A single circuit preserves arbitrary complex sector superpositions, including
lengths with vanishing individual amplitudes. Every nonzero periodic state at `N ≥ 2` is
covered, using an exact whole-ring tree when the logarithmic accuracy scale exceeds `N`.

The input is an explicitly supplied canonical decomposition. This file does not assert
canonicalization or periodicity transport for an arbitrary original tensor.

## Inherited local corrections

**Local fix (unweighted support and common mixed rate):** the polar factors used for the
approximation belong to the unweighted direct sum of the
normal blocks. They are not the polar factors of the weighted repeated tensor: the source's
block-positive-part formula does not hold for overlapping or repeated blocks. The common
exponential rate bounds both the individual transfer maps and all mixed maps. These are the
existing corrections recorded in `docs/paper-gaps/mswc24_measurement_preparation_scope.tex` and
`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`; this theorem composes those corrected
estimates.

## References

* arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
  and Supplemental Material, eqs. (S2)--(S4) and proof of Theorem 1.

## Measurement preparation of arbitrary tensors after fixed blocking

Starting with an arbitrary translation-invariant tensor, derive its normal sectors,
stationary matrices and mixed gaps, then apply the overlapping-sector preparation theorems.
The blocking length and depth constants are chosen before the chain length and accuracy.
There is no supplied canonical form, period, transfer gap or injectivity assumption.

**Scope restriction (grouped sites):** circuits act on sites of dimension `d ^ p`.
The target is `Kraus.block A p` on `M` grouped sites, representing physical lengths `p * M`.
Preparation on the original sites at every length `N ≥ 2` is
`MPSPreparation.exists_isMeasurementConversion_le_log_log_arbitrary`. See
`docs/paper-gaps/mswc24_measurement_preparation_scope.tex`.

### References

* arXiv:2307.01696, "Long-range MPS using measurements", eqs. (S2)--(S4).
* arXiv:1606.00608, Section II.C and Appendix A, canonical reduction after blocking.
-/

@[expose] public section

open MPTensor

section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSPreparation

/-- All-length double-logarithmic preparation for a periodic vector expressed in a finite
canonical family. The coefficients may be arbitrary complex functions of length, and may
vanish separately. The mixed-transfer assumption is explicit; no finite-block orthogonality
is needed. -/
theorem exists_isMeasurementConversion_le_log_log_of_mpv_eq_sum
    {d D b : ℕ} (A : MPSTensor d D) {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ, Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ →
      ‖μ‖ < 1) (β : ℕ → Fin b → ℂ)
    (hφ : ∀ (N : ℕ) [NeZero N] (x : Fin N → Fin d), mpv A x = ∑ j, β N j * mpv (Aj j) x) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  classical
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · refine ⟨0, fun ε hε _ N _ _ h0 => ⟨_, 0, norm_normalizedMPVState h0, by simp, ?_, ?_⟩⟩
    · refine (isPreparedInDepth_zero_of_le_one (by omega) _).exists_isMeasurementConversion
        fun h => ?_
      have h1 := norm_normalizedMPVState h0
      rw [show normalizedMPVState A N = 0 from by ext x; exact congrFun h x] at h1
      simp at h1
    · rw [inner_self_eq_norm_sq_to_K, norm_normalizedMPVState h0]
      norm_num [hε.le]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨0, fun ε _ _ N _ _ h0 => absurd ?_ h0⟩
    ext x
    rw [mpvState_apply, hφ N x]
    simp
  have : NeZero b := ⟨hb.ne'⟩
  have hd : 0 < d := by omega
  have hDj : ∀ j, NeZero (Dj j) := fun j => Matrix.neZero_of_trace_eq_one (htr j)
  -- The direct sum of the blocks with unit weights, on the bond dimension `D' = ∑ⱼ Dⱼ`.
  set D' := ∑ j, Dj j
  set ι' : (j : Fin b) → Fin (Dj j) → Fin D' := flatCoord Dj
  have hι' : ∀ j, Function.Injective (ι' j) := fun j => flatCoord_injective j
  have hdisj' : ∀ j j', j ≠ j' → ∀ a a', ι' j a ≠ ι' j' a' := fun j j' h a a' =>
    flatCoord_ne h a a'
  set AJ := MPSTensor.blockSum Aj ι' fun _ => 1
  set ω : Fin b → Fin D' × Fin D' → ℂ := fun j => embedPair (ι' j) (fixedPointPair (σ j))
  have hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0 := fun j j' => by
    split_ifs with h
    · subst h
      rw [inner_embedPair_self (hι' j), fixedPointPair_norm_sq (hσ j).posSemidef, htr j]
    · exact inner_embedPair_eq_zero_of_disjoint (hdisj' j j' h) _ _
  have hωS : ∀ j {M : ℕ} (c : Fin M → Fin D' × Fin D'), pairProductState (ω j) c ≠ 0 →
      ∀ k, c k ∈ blockPairs ι' := fun j M c hc k =>
    mem_blockPairs_of_pairProductState_embedPair_ne_zero j _ hc k
  -- A common rate.
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ :=
    exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  -- The constants.
  obtain ⟨L₀, hL₀⟩ := exists_isInjectiveOn_block_blockSum hι' hdisj' hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle
  obtain ⟨K, hK, herr⟩ := exists_one_sub_norm_inner_sum_blockIsometryState_le hι' hdisj' hN hA hσ
    htr hfix hlam hmixle (γ := 1 / 4) (by norm_num) (by norm_num)
  set r := -(1 / 4 * Real.log t) with hr
  have hr0 : 0 < r := by
    have := Real.log_neg ht0 ht1
    rw [hr]; linarith
  have hexp : ∀ q : ℕ, Real.exp (-(1 / 4) * q / correlationLength (t : ℂ)) =
      Real.exp (-(r * q)) := fun q => by
    congr 1
    rw [mul_div_right_comm, neg_div_correlationLength, hnorm, hr]
    ring
  apply exists_log_log_preparation_of_supported_block_approximation hd2 AJ (blockPairs ι') L₀
    hL₀ ω hω hωS (fun N => normalizedMPVState A N) (fun N => mpvState A N ≠ 0)
    (fun _ h0 => norm_normalizedMPVState h0) K r hK hr0
  · intro N _ h0
    have hβ : β N ≠ 0 := by
      intro hβ0
      apply h0
      ext x
      rw [mpvState_apply, hφ N x, PiLp.zero_apply]
      simp [hβ0]
    refine ⟨ghzAmplitude (β N), ghzAmplitude_norm_sq hβ, fun M _ ℓ hsum q hLq hℓq => ?_⟩
    have hinjℓ : ∀ k, IsInjectiveOn (Kraus.block AJ (ℓ k)) (blockPairs ι' : Set _) :=
      fun k => hL₀ _ (hLq.trans (hℓq k))
    refine ⟨norm_sum_smul_blockIsometryState hι' hdisj' (fun j => (hσ j).posSemidef)
      htr (ghzAmplitude_norm_sq hβ) hsum hinjℓ, ?_⟩
    rw [← hexp]
    exact herr (β N) hβ M ℓ hsum q hℓq hinjℓ (mpvState A N)
      (fun x => by simpa only [mpvState_apply] using hφ N x)
  · intro N _ h0 hLN hsum
    obtain ⟨ω₁, hω₁, hω₁S, heq⟩ := exists_blockIsometryState_eq_smul hι' hdisj' hsum
      (hL₀ N hLN) (β N) (mpvState A N)
      (fun x => by simpa only [mpvState_apply] using hφ N x) h0
    exact ⟨ω₁, hω₁, hω₁S, heq⟩


/-- The canonical repeated-block form of eq. (S2), with arbitrary complex copy weights,
has an all-length double-logarithmic measurement preparation. Aggregate sector amplitudes
may vanish at individual lengths; only the total periodic vector must be nonzero. -/
theorem exists_isMeasurementConversion_repeatedBlockSum_le_log_log
    {d D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      mpvState (repeatedBlockSum Aj ι μ) N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState (repeatedBlockSum Aj ι μ) N⟫_ℂ‖ ≤ ε := by
  exact exists_isMeasurementConversion_le_log_log_of_mpv_eq_sum
    (repeatedBlockSum Aj ι μ) hN hA hσ htr hfix hmix (bntWeight μ)
    (fun N _ x => mpv_repeatedBlockSum hι hdisj μ (NeZero.ne N) x)

/-- The canonical repeated-block theorem stated directly for inequivalent normal blocks.
No separate mixed spectral hypothesis is needed. This covers all admissible lengths and
accuracies, finite-block overlaps, arbitrary complex phases, repetitions, and vanishing
individual sector amplitudes. Classical communication, measurement and onsite corrections
are free; nearest-neighbor unitary layers are counted, and no branch is postselected. -/
theorem exists_isMeasurementConversion_repeatedBlockSum_le_log_log_of_inequivalent
    {d D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hneq : ∀ j j', j ≠ j' → ∀ h : Dj j = Dj j',
      ¬ GaugePhaseEquiv (h ▸ Aj j) (Aj j')) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      mpvState (repeatedBlockSum Aj ι μ) N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState (repeatedBlockSum Aj ι μ) N⟫_ℂ‖ ≤ ε := by
  have hDj : ∀ j, NeZero (Dj j) := fun j => Matrix.neZero_of_trace_eq_one (htr j)
  exact exists_isMeasurementConversion_repeatedBlockSum_le_log_log
    hι hdisj μ hN hA hσ htr hfix (fun j j' hj μ' hμ' =>
      mixedMap_eigenvalue_norm_lt_one_of_normal_inequivalent (Aj j) (Aj j')
        (hN j) (hN j') (hA j) (hA j') (hneq j j' hj) hμ')

end MPSPreparation

end

section

open MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

open scoped Matrix ComplexOrder in
/-- The blocked normal sectors of `exists_block_normal_sectors_fixedPoints`, pushed onto a
`Fin`-indexed alphabet via an equivalence `e`. -/
private theorem exists_numbered_block_normal_sectors_fixedPoints {d D : ℕ} (A : MPSTensor d D) :
    ∃ p : ℕ, 0 < p ∧ ∃ n : ℕ, ∃ e : Fin n ≃ (Fin p → Fin d),
      ∃ b : ℕ, ∃ Dj : Fin b → ℕ,
      ∃ Aj : (j : Fin b) → MPSTensor n (Dj j),
      ∃ σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ, ∃ β : ℕ → Fin b → ℂ,
        (∀ j, Kraus.IsNormal (Aj j)) ∧ (∀ j, IsLeftCanonical (Aj j)) ∧ (∀ j, (σ j).PosDef) ∧
        (∀ j, (σ j).trace = 1) ∧ (∀ j, Kraus.mapLM (Aj j) (σ j) = σ j) ∧
        (∀ j j', j ≠ j' → ∀ μ,
          Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ → ‖μ‖ < 1) ∧
        ∀ (N : ℕ) [NeZero N] (x : Fin N → Fin n),
          mpv (fun i ↦ Kraus.block A p (e i)) x = ∑ j, β N j * mpv (Aj j) x := by
  classical
  obtain ⟨p, hp, P, σ, heq, hnormal, hleft, hpos, htr, hfix, hmix⟩ :=
    exists_block_normal_sectors_fixedPoints A
  let n := Fintype.card (Fin p → Fin d)
  let e : Fin n ≃ (Fin p → Fin d) := (Fintype.equivFin (Fin p → Fin d)).symm
  have heval : ∀ {D' : ℕ} (B : MPTensor (Fin p → Fin d) (Fin D')) (w : List (Fin n)),
      Kraus.evalWord (fun i ↦ B (e i)) w = Kraus.evalWord B (w.map e) := by
    intro D' B w
    induction w with
    | nil => simp
    | cons a ws ih => simp [Kraus.evalWord_cons, ih]
  refine ⟨p, hp, n, e, P.basisCount, P.basisDim, fun j i ↦ P.basis j (e i), σ, P.coeff,
    fun j ↦ ?_, fun j ↦ ?_, hpos, htr, fun j ↦ ?_, fun j j' hjj' μ hμ ↦ hmix j j' hjj' μ ?_,
    fun N _ x ↦ ?_⟩
  · obtain ⟨L, hL, hspan⟩ := hnormal j
    refine ⟨L, hL, ?_⟩
    have hrange : (Set.range fun σ : Fin L → Fin n ↦
          Kraus.evalWord (fun i ↦ P.basis j (e i)) (List.ofFn σ)) =
        Set.range fun σ : Fin L → Fin p → Fin d ↦ Kraus.evalWord (P.basis j) (List.ofFn σ) := by
      ext M
      constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨fun k ↦ e (σ k), by dsimp only; rw [heval, List.map_ofFn]; rfl⟩
      · rintro ⟨σ, rfl⟩
        refine ⟨fun k ↦ e.symm (σ k), ?_⟩
        dsimp only
        rw [heval, List.map_ofFn]
        congr 1
        refine List.ofFn_inj.mpr (funext fun k ↦ by simp)
    simpa only [Kraus.IsNBlkInjective, Kraus.wordSpan, hrange] using hspan
  · simpa only [IsLeftCanonical, Kraus.IsTP] using
      (e.sum_comp fun i ↦ (P.basis j i)ᴴ * P.basis j i).trans (hleft j)
  · simpa only [Kraus.transferMap_apply] using
      (e.sum_comp fun i ↦ P.basis j i * σ j * (P.basis j i)ᴴ).trans (hfix j)
  · have hmap : Kraus.mixedMapLM (fun i ↦ P.basis j (e i)) (fun i ↦ P.basis j' (e i)) =
        Kraus.mixedMapLM (P.basis j) (P.basis j') :=
      LinearMap.ext fun X ↦ by
        simp only [Kraus.mixedMapLM_apply]
        exact e.sum_comp fun i ↦ P.basis j i * X * (P.basis j' i)ᴴ
    rwa [hmap] at hμ
  · have hmpv : ∀ {D' : ℕ} (B : MPTensor (Fin p → Fin d) (Fin D')),
        mpv (fun i ↦ B (e i)) x = mpv B (fun k ↦ e (x k)) := fun B ↦ by
      simp only [mpv_eq, coeff_eq, heval, List.map_ofFn]
      rfl
    rw [hmpv (Kraus.block A p)]
    simp_rw [hmpv]
    exact (heq N (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (P.mpv_toTensor_eq_sum_coeff _)

/-- Transport a `Fin n`-indexed normalized MPV approximation along a site-alphabet equivalence
`e : Fin n ≃ α`. -/
private lemma mpvState_relabel_norm_inner {α : Type*} [Fintype α]
    {n D M : ℕ} (e : Fin n ≃ α) (B : MPTensor α (Fin D))
    (ψ₀ : MPVSpace (Fin n) M) :
    let B' : MPSTensor n D := fun i ↦ B (e i)
    let ψ : MPVSpace α M := WithLp.toLp 2 fun σ ↦ ψ₀ (fun k ↦ e.symm (σ k))
    (mpvState B M ≠ 0 → mpvState B' M ≠ 0) ∧
      ‖ψ‖ = ‖ψ₀‖ ∧
      ⟪ψ, normalizedMPVState B M⟫_ℂ = ⟪ψ₀, normalizedMPVState B' M⟫_ℂ := by
  classical
  intro B' ψ
  let E : (Fin M → Fin n) ≃ (Fin M → α) := Equiv.piCongrRight fun _ ↦ e
  have hB' : ∀ x : Fin M → Fin n, mpv B' x = mpv B (E x) := fun x ↦ by
    have heval : ∀ w : List (Fin n),
        Kraus.evalWord B' w = Kraus.evalWord B (w.map e) := fun w ↦ by
      induction w with
      | nil => simp
      | cons a ws ih => simp [Kraus.evalWord_cons, B', ih]
    simp only [mpv_eq, coeff_eq, heval, List.map_ofFn]
    rfl
  have hnorm_eq : ∀ (u : MPVSpace (Fin n) M) (v : MPVSpace α M),
      (∀ σ, v σ = u (E.symm σ)) → ‖v‖ = ‖u‖ := fun u v huv ↦ by
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [huv]
      exact E.symm.sum_comp fun x ↦ ‖u x‖ ^ 2
    nlinarith [norm_nonneg v, norm_nonneg u]
  have hmpv_pull : ∀ σ : Fin M → α, mpvState B M σ = mpvState B' M (E.symm σ) := fun σ ↦ by
    rw [mpvState_apply, mpvState_apply, hB', Equiv.apply_symm_apply]
  have hmpv_norm : ‖mpvState B M‖ = ‖mpvState B' M‖ :=
    hnorm_eq (mpvState B' M) (mpvState B M) hmpv_pull
  refine ⟨fun hne h0 ↦ hne ?_, hnorm_eq ψ₀ ψ (fun _ ↦ rfl), ?_⟩
  · ext σ
    rw [hmpv_pull σ, h0]
    rfl
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
      (E.symm.sum_comp fun x ↦ ⟪ψ₀ x, normalizedMPVState B' M x⟫_ℂ)
    simp only [ψ, normalizedMPVState, PiLp.smul_apply, hmpv_norm, hmpv_pull]
    rfl

/-- Every tensor admits a fixed positive blocking with logarithmic measurement preparation
at every nonzero blocked length at least two. Only the tensor is supplied; the normal
sectors, multiplicities, faithful fixed points and mixed spectral gaps are derived.
Circuits and depths are measured on the grouped sites.
Source: arXiv:2307.01696, "Long-range MPS using measurements" (fixed-blocking restriction). -/
theorem exists_isOneRoundConversion_block_le_log
    {d D : ℕ} (A : MPSTensor d D) :
    ∃ p : ℕ, 0 < p ∧ ∃ c : ℝ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
        mpvState (Kraus.block A p) M ≠ 0 →
        ∃ (ψ : MPVSpace (Fin p → Fin d) M) (T : ℕ), ‖ψ‖ = 1 ∧
          (T : ℝ) ≤ c * Real.log (M / ε) ∧
          (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin M → (Fin p → Fin d) → ℂ,
            IsOneRoundConversion (Geometry.ring M) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i))
              (fun s => ψ s)) ∧
          1 - ‖⟪ψ, normalizedMPVState (Kraus.block A p) M⟫_ℂ‖ ≤ ε := by
  obtain ⟨p, hp, n, e, b, Dj, Aj, σ, β, hN, hA, hσ, htr, hfix, hmix, hφ⟩ :=
    exists_numbered_block_normal_sectors_fixedPoints A
  obtain ⟨c, hc⟩ := exists_isOneRoundConversion_le_log_of_mpv_eq_sum
    (fun i ↦ Kraus.block A p (e i)) hN hA hσ htr hfix hmix β hφ
  refine ⟨p, hp, c, fun ε hε hε1 M _ hM hne ↦ ?_⟩
  have hne' : mpvState (fun i ↦ Kraus.block A p (e i)) M ≠ 0 :=
    (mpvState_relabel_norm_inner e (Kraus.block A p) 0).1 hne
  obtain ⟨ψ₀, T, hnorm₀, hT, ⟨T₁, T₂, hsum, v₀, hconv₀⟩, herr₀⟩ := hc ε hε hε1 M hM hne'
  let ψ : MPVSpace (Fin p → Fin d) M := WithLp.toLp 2 fun s ↦ ψ₀ (fun k ↦ e.symm (s k))
  have ⟨_, hnorm, hinner⟩ := mpvState_relabel_norm_inner e (Kraus.block A p) ψ₀
  refine ⟨ψ, T, hnorm.trans hnorm₀, hT,
    ⟨T₁, T₂, hsum, fun k a ↦ v₀ k (e.symm a), ?_⟩, hinner.symm ▸ herr₀⟩
  simpa only [ψ, PiLp.toLp_apply] using hconv₀.relabelBasis (fun _ ↦ e)

/-- Every tensor admits a fixed positive blocking with double-logarithmic preparation
using measurement rounds at every nonzero blocked length at least two. The constants
are uniform in length, accuracy and the resulting sector amplitudes; vanishing individual
power sums are allowed. Circuits act on grouped sites, not the original physical sites.
Source: arXiv:2307.01696, "Long-range MPS using measurements" (fixed-blocking restriction). -/
theorem exists_isMeasurementConversion_block_le_log_log
    {d D : ℕ} (A : MPSTensor d D) :
    ∃ p : ℕ, 0 < p ∧ ∃ c : ℝ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
        mpvState (Kraus.block A p) M ≠ 0 →
        ∃ (ψ : MPVSpace (Fin p → Fin d) M) (T : ℕ), ‖ψ‖ = 1 ∧
          (T : ℝ) ≤ c * Real.log (Real.log (M / ε) + 1) ∧
          (∃ v : Fin M → (Fin p → Fin d) → ℂ,
            IsMeasurementConversion (Geometry.ring M) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
          1 - ‖⟪ψ, normalizedMPVState (Kraus.block A p) M⟫_ℂ‖ ≤ ε := by
  obtain ⟨p, hp, n, e, b, Dj, Aj, σ, β, hN, hA, hσ, htr, hfix, hmix, hφ⟩ :=
    exists_numbered_block_normal_sectors_fixedPoints A
  obtain ⟨c, hc⟩ := exists_isMeasurementConversion_le_log_log_of_mpv_eq_sum
    (fun i ↦ Kraus.block A p (e i)) hN hA hσ htr hfix hmix β hφ
  refine ⟨p, hp, c, fun ε hε hε1 M _ hM hne ↦ ?_⟩
  have hne' : mpvState (fun i ↦ Kraus.block A p (e i)) M ≠ 0 :=
    (mpvState_relabel_norm_inner e (Kraus.block A p) 0).1 hne
  obtain ⟨ψ₀, T, hnorm₀, hT, ⟨v₀, hconv₀⟩, herr₀⟩ := hc ε hε hε1 M hM hne'
  let ψ : MPVSpace (Fin p → Fin d) M := WithLp.toLp 2 fun s ↦ ψ₀ (fun k ↦ e.symm (s k))
  have ⟨_, hnorm, hinner⟩ := mpvState_relabel_norm_inner e (Kraus.block A p) ψ₀
  refine ⟨ψ, T, hnorm.trans hnorm₀, hT,
    ⟨fun k a ↦ v₀ k (e.symm a), ?_⟩, hinner.symm ▸ herr₀⟩
  simpa only [ψ, PiLp.toLp_apply] using hconv₀.relabelBasis (fun _ ↦ e) (fun _ ↦ e)

end MPSPreparation

end
