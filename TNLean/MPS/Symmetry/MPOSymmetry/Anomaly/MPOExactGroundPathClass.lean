/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.GroundPath.ExactGroundPathWindowClustering
import TNLean.MPS.Symmetry.GroundPath.FixedBondPhysicalPathInvariance
import TNLean.MPS.Symmetry.ContinuousFamily.CompactMinimalClassStability
import TNLean.MPS.Symmetry.ContinuousFamily.SupportPeriodicDecomposition
import TNLean.MPS.Symmetry.ContinuousFamily.StationarySupportedDensityPhaseInvariance
import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
import TNLean.MPS.CanonicalForm.Correlation.FiniteRingCorrelationLimit
import TNLean.MPS.Transfer.Irreducible.PerronGauge
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.FundamentalTheorem.SectorBNT.NormalGauge
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSequenceStability
import QICLean.Analysis.Topology.ContinuousEigenline

/-!
# Path invariance of relative action `L`-symbols along exact MPO-symmetric ground paths

For a finite-group normal MPO representation `F` on `Fin d`, a continuous path of bounded
nearest-neighbor translation-invariant Hamiltonians commuting with `mpo (F.tensor g) N` on every
ring of length `N ≥ 2` and having a uniform spectral gap above a unique exact periodic MPS ground
line preserves the relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of its pointwise
normal minimal representatives.

The proof combines:
1. Hastings–Koma exponential clustering for `GappedMPSGroundLinePath` to obtain a uniform bound
   `r < 1` on the non-unit transfer spectrum of every unital normal representative along the path;
2. Continuity of the unique ground eigenline and discreteness of the finite-ring spectrum of each
   fixed symmetry operator `mpo (F.tensor g) N` to propagate `FixesMPV (F.tensor g)` along the
   entire path from the initial endpoint;
3. Compactness of unital tensors and stationary densities
   (`exists_subsequence_unital_stationary_limit`) together with spectral-projection reduction
   stability (`LSymbolSequenceStability`) across changing minimal bond dimensions to establish
   local constancy on `[0, 1]`;
4. Connectedness of the unit interval (`isMulCoboundary₂_div_of_eventually_at_all_points`) to
   conclude that the endpoint relative `L`-symbol is a two-coboundary.

**Scope restriction (continuous tensor realization):** `MPOExactMPSGroundPath` assumes a
continuous ambient MPS tensor family whose periodic vectors span the unique ground line on every
ring `N ≥ 2`, with pointwise normal representatives of bounded bond dimension. The continuous
ambient-tensor and `N = 1` hypotheses are removed in `MPOPointwiseGroundPathClass.lean` (just as
`PointwiseExactMPSPhase.lean` resolves
`docs/paper-gaps/spc11_spt_classification_continuous_realization.tex` for on-site symmetries);
see `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex` for the remaining beyond-MPS
gap.

## References

* Schuch–Pérez-García–Cirac, arXiv:1010.3732, Section II.F and Appendix C, lines 929–993,
  2653–2717.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 4, lines 1361–1390.
* Fechisin–Bultinck–Cirac, arXiv:2502.20257, Section `sec:CZ`, line 3970.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology ScalarCohomology

namespace TNLean.MPS.MPOExactGroundPathClass

/-! ### Path structures -/

section PathDefs

open scoped Matrix.Norms.L2Operator

/-- A nearest-neighbor translation-invariant gapped interaction path commuting with the periodic
MPO operators of a group family `F` on every ring of length `N ≥ 2`.
Source context: arXiv:1010.3732, Section II.C.2; arXiv:2502.20257, Section `sec:CZ`. -/
structure MPOSymmetricGappedInteractionPath {G : Type} [Group G] {d : ℕ}
    (F : GroupFamily G (Fin d)) (h₀ h₁ : MPOTensor.ChainOperator d 2) where
  /-- The two-site nearest-neighbor interaction along the path. -/
  interaction : ℝ → MPOTensor.ChainOperator d 2
  /-- Initial two-site interaction. -/
  interaction_zero : interaction 0 = h₀
  /-- Final two-site interaction. -/
  interaction_one : interaction 1 = h₁
  /-- Hermiticity of the two-site interaction. -/
  hermitian : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).IsHermitian
  /-- Uniform operator-norm bound on the two-site interaction. -/
  norm_le_one : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ‖interaction γ‖ ≤ 1
  /-- Continuity of the local interaction on `[0, 1]`. -/
  continuous : ContinuousOn interaction (Set.Icc (0 : ℝ) 1)
  /-- Uniform lower spectral-gap bound over all parameters and rings `N ≥ 2`. -/
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
      IsGapped (Interaction.translationInvariant N (interaction γ)).hamiltonian E δ
  /-- Commutation of the full periodic Hamiltonian with every MPO symmetry operator
  `mpo (F.tensor g) N` on every ring of length `N ≥ 2`. -/
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ g : G,
    ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (Interaction.translationInvariant N (interaction γ)).hamiltonian
        (mpo (F.tensor g) N)

/-- A continuous exact MPS realization of the unique ground lines of an MPO-symmetric gapped
interaction path, admitting a pointwise normal representative of bounded bond dimension at every
parameter. Unlike `ExactMPSGroundPath`, the pointwise minimal representatives need only be normal
rather than one-site injective, and their bond dimensions may vary along `[0, 1]`.
Source context: arXiv:1010.3732, Section II.F.2 and Appendix C; arXiv:2502.20257, line 3970. -/
structure MPOExactMPSGroundPath {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedInteractionPath F h₀ h₁) where
  /-- Common finite ambient bond dimension along the path. -/
  bondDimension : ℕ
  /-- The ambient bond dimension is positive. -/
  bondDimension_pos : 0 < bondDimension
  /-- Ambient MPS tensors representing the ground-state rays. -/
  tensor : ℝ → MPSTensor d bondDimension
  /-- Continuity of the ambient MPS tensor family on `[0, 1]`. -/
  continuous : ContinuousOn tensor (Set.Icc (0 : ℝ) 1)
  /-- Pointwise normal representative of each periodic ray with bond dimension at most the ambient
  bound. -/
  normal_representative : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : ℕ, 0 < D ∧ D ≤ bondDimension ∧ ∃ A : MPSTensor d D,
      Kraus.IsNormal A ∧ SamePositiveMpvRay (tensor γ) A
  /-- Nonvanishing of the periodic MPS vectors at every positive ring length. -/
  nonzero : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
    (mpv (tensor γ) : (Fin N → Fin d) → ℂ) ≠ 0
  /-- At every ring length `N ≥ 2`, the least-energy eigenspace is spanned by `mpv (tensor γ)`. -/
  ground_line : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (_hN : 2 ≤ N),
    haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
      (E : ℂ) ∈
          spectrum ℂ (Interaction.translationInvariant N (P.interaction γ)).hamiltonian ∧
      (∀ z ∈ spectrum ℂ
          (Interaction.translationInvariant N (P.interaction γ)).hamiltonian,
        E ≤ z.re) ∧
      LinearMap.ker (Matrix.toEuclideanLin
        ((Interaction.translationInvariant N (P.interaction γ)).hamiltonian -
          (E : ℂ) • 1)) =
        Submodule.span ℂ
          {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (tensor γ))}

/-- Forget the MPO symmetry, continuity, and normality data of an `MPOExactMPSGroundPath` to
obtain a `GappedMPSGroundLinePath` for Hastings–Koma exponential clustering. -/
def MPOExactMPSGroundPath.toGappedMPSGroundLinePath {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedInteractionPath F h₀ h₁}
    (Q : MPOExactMPSGroundPath P) : GappedMPSGroundLinePath d where
  interaction := P.interaction
  hermitian := P.hermitian
  norm_le_one := P.norm_le_one
  gap := P.gap
  bondDimension := Q.bondDimension
  tensor := Q.tensor
  nonzero γ hγ N hN := Q.nonzero γ hγ N (by omega)
  ground_line := Q.ground_line

end PathDefs

/-! ### Uniform transfer spectral bound for normal representatives -/

section TransferBound

open scoped Matrix.Norms.L2Operator

private theorem exists_faithful_adjoint_density_of_isNormal_unital
    {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧ σ.trace = 1 ∧ Kraus.adjointMap A σ = σ := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero
    have hOne := Kraus.map_one_of_isUnital A hAU
    simp only [Kraus.map_apply, hZero, Matrix.zero_mul, Finset.sum_const_zero] at hOne
    exact one_ne_zero hOne.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr) hLetter
  have hTrace := Kraus.trace_mul_mapLM_adjoint A rfl Λ 1
  have hNorm : Kraus.transferMap A 1 = 1 := Kraus.map_one_of_isUnital A hAU
  have hPos : 0 < Λ.trace := hΛ.trace_pos
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ hPos.ne' (by
    simpa [hNorm, hEig, Matrix.trace_smul, smul_eq_mul] using hTrace.symm)
  have hFix : Kraus.adjointMap A Λ = Λ := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
      Matrix.conjTranspose_conjTranspose, hr, one_smul] using hEig
  refine ⟨(Λ.trace)⁻¹ • Λ, hΛ.smul (inv_pos.mpr hPos), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hPos.ne']
  · rw [Kraus.adjointMap_smul, hFix]

private theorem exists_tpGauge_of_isNormal_unital
    {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ (B : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ) (L : ℕ),
      0 < L ∧ Kraus.IsNBlkInjective B L ∧ (∑ i, (B i)ᴴ * B i = 1) ∧
      ρ.PosDef ∧ Kraus.transferMap B ρ = ρ ∧ Matrix.trace ρ = 1 ∧
      SamePositiveMpvRay A B ∧
      spectrum ℂ (Kraus.transferMap A) = spectrum ℂ (Kraus.transferMap B) := by
  obtain ⟨Λ, hΛ, _, hΛfix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA hAU
  have hΛfix' : Kraus.map (fun i ↦ (A i)ᴴ) Λ = Λ := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hΛfix
  let B := Kraus.tpGauge A Λ
  have hTP : ∑ i, (B i)ᴴ * B i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A Λ hΛ hΛfix'
  have hGauge : GaugeEquiv A B := gaugeEquiv_tpGauge A Λ hΛ
  have hB : Kraus.IsNormal B := isNormal_of_gaugeEquiv hA hGauge
  obtain ⟨L, hL, hBInj⟩ : ∃ L, 0 < L ∧ Kraus.IsNBlkInjective B L := by
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp ((Kraus.isNormal_iff_eventually_isNBlkInjective B).mp hB)
    exact ⟨N₀ + 1, Nat.succ_pos N₀, hN₀ (N₀ + 1) (Nat.le_succ N₀)⟩
  obtain ⟨ρ, hρ, hfix⟩ := exists_posDef_fixedPoint_of_isNormal B hTP hB
  have htr : 0 < Matrix.trace ρ := hρ.trace_pos
  refine ⟨B, (Matrix.trace ρ)⁻¹ • ρ, L, hL, hBInj, hTP, hρ.smul (inv_pos.mpr htr), ?_, ?_, ?_, ?_⟩
  · rw [map_smul, hfix]
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · intro N _hN
    have hmpv : (mpv A : Cfg d N → ℂ) = mpv B := funext fun σ ↦ hGauge.sameMPV N σ
    rw [hmpv]
  · ext μ
    simpa only [Module.End.hasEigenvalue_iff_mem_spectrum] using
      hasEigenvalue_transferMap_iff_of_gaugeEquiv hGauge μ

/-- The uniform physical Hamiltonian gap along an `MPOExactMPSGroundPath` yields a single bound
`r < 1` on the non-unit transfer spectrum of every unital normal representative of its periodic
rays. Source context: Hastings–Koma, arXiv:math-ph/0507008, Section 3;
SPC11, arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem MPOExactMPSGroundPath.exists_uniform_unital_normal_transfer_bound
    {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedInteractionPath F h₀ h₁} (Q : MPOExactMPSGroundPath P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      SamePositiveMpvRay (Q.tensor γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ r := by
  obtain ⟨K, κ, hK, hκ, hEst⟩ :=
    Q.toGappedMPSGroundLinePath.exists_uniform_ray_window_correlation_bound
  refine ⟨Real.exp (-κ), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ), ?_⟩
  intro γ hγ D hD A hA hAU hRay z hz hzne
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, ρ, L, hL, hBInj, hTP, hρ, hfix, htr, hAB, hSpec⟩ :=
    exists_tpGauge_of_isNormal_unital hA hAU
  rw [hSpec] at hz
  apply norm_transfer_spectrum_le_of_finite_mpvConnectedCorrelator_bound
    hL hBInj hTP hρ hfix htr (Real.exp_pos _) ?_ hz hzne
  intro X Y
  refine ⟨K * ((L : ℝ) + 1) * ‖X‖ * ‖Y‖, 1, fun t ht ↦ ?_⟩
  filter_upwards [eventually_ge_atTop t] with n hn
  have h := hEst γ hγ D B (hRay.trans hAB) L hL X Y t ht n hn
  simpa only [← Real.exp_natCast_mul, mul_comm (t : ℝ) (-κ)] using h

end TransferBound

/-! ### Propagation of `FixesMPV` along the ground path -/

section InvariancePropagation

private theorem mulVec_eq_self_of_toEuclideanLin_eq_self {d N : ℕ}
    (W : MPOTensor.ChainOperator d N) (u : (Fin N → Fin d) → ℂ)
    (h : Matrix.toEuclideanLin W ((WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm u) =
      (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm u) :
    W *ᵥ u = u := by
  have h' := congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) h
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h'

private theorem toEuclideanLin_eq_self_of_mulVec_eq_self {d N : ℕ}
    (W : MPOTensor.ChainOperator d N) (u : (Fin N → Fin d) → ℂ) (h : W *ᵥ u = u) :
    Matrix.toEuclideanLin W ((WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm u) =
      (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm u := by
  apply (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).injective
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h

/-- If the initial endpoint ray of an `MPOExactMPSGroundPath` is fixed by the MPO symmetry `F`,
then every representative of every ground-state ray along `[0, 1]` is fixed by `F` at all positive
ring lengths.
Source context: arXiv:1010.3732, Section II.F.2, lines 930–954;
arXiv:2502.20257, Section `sec:CZ`. -/
theorem MPOExactMPSGroundPath.fixesMPV_of_zero
    {G : Type} [Group G] {d D₀ : ℕ}
    {F : GroupFamily G (Fin d)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedInteractionPath F h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (t : unitInterval) {D : ℕ} {A : MPSTensor d D}
    (hRay : SamePositiveMpvRay (Q.tensor t) A) (g : G) :
    FixesMPV (F.tensor g) A := by
  apply TNLean.MPS.MixedTransferSpectrum.fixesMPV_of_forall_ge_two (F.tensor g) A
  intro N hN
  let : NeZero N := ⟨by omega⟩
  let W : MPOTensor.ChainOperator d N := mpo (F.tensor g) N
  let v : unitInterval → EuclideanSpace ℂ (Fin N → Fin d) := fun s ↦
    (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Q.tensor s))
  have hv : Continuous v := continuous_mpvES_family (fun s : unitInterval ↦ Q.tensor s)
    (Q.continuous.comp_continuous continuous_subtypeVal (fun s ↦ s.property)) N
  have hne : ∀ s, v s ≠ 0 := by
    intro s hzero
    apply Q.nonzero s s.property N (by omega)
    simpa only [v, map_zero, LinearEquiv.apply_symm_apply] using
      congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hzero
  have hline : ∀ s, Matrix.toEuclideanLin W (v s) ∈ Submodule.span ℂ {v s} := by
    intro s
    obtain ⟨E, _, _, hgl⟩ := Q.ground_line s s.property N hN
    exact mem_span_mpv_of_commute_ground_line (Q.tensor s)
      (Interaction.translationInvariant N (P.interaction s)).hamiltonian W E
      (P.symmetric s s.property g N hN) hgl
  have hQ0_mul : W *ᵥ (mpv (Q.tensor 0) : (Fin N → Fin d) → ℂ) = mpv (Q.tensor 0) := by
    have hA0 : Matrix.toLin' W (mpv A₀ : (Fin N → Fin d) → ℂ) = (1 : ℂ) • mpv A₀ := by
      simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hinv₀ g N (by omega)
    simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
      LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W) (mpv A₀) (mpv (Q.tensor 0)) 1
        (hRay₀ N (by omega)).symm hA0
  have hv0 : Matrix.toEuclideanLin W (v 0) = v 0 :=
    toEuclideanLin_eq_self_of_mulVec_eq_self W (mpv (Q.tensor 0)) hQ0_mul
  have heig : inner ℂ (v t) (Matrix.toEuclideanLin W (v t)) / inner ℂ (v t) (v t) = 1 := by
    rw [Matrix.eigenvalue_constant_of_continuous_invariant_line W v hv hne hline t 0, hv0,
      div_self (inner_self_ne_zero.mpr (hne 0))]
  have hvt : Matrix.toEuclideanLin W (v t) = v t := by
    simpa only [heig, one_smul] using
      Matrix.eigenvector_of_mem_span_singleton W (v t) (hne t) (hline t)
  have hQt_mul : Matrix.toLin' W (mpv (Q.tensor t) : (Fin N → Fin d) → ℂ) =
      (1 : ℂ) • mpv (Q.tensor t) := by
    simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
      mulVec_eq_self_of_toEuclideanLin_eq_self W (mpv (Q.tensor t)) hvt
  simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
    LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W) (mpv (Q.tensor t)) (mpv A) 1
      (hRay N (by omega)) hQt_mul

end InvariancePropagation

/-! ### Scoped Frobenius-norm spectral limit -/

section SpectralLimit

open scoped Matrix.Norms.Frobenius

private theorem transfer_limit_eigenspace_and_spectrum {d k : ℕ} [NeZero k]
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k)
    (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    (q : ℝ) (hqOne : q < 1)
    (hSpecB : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B n)), z ≠ 1 → ‖z‖ ≤ q) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 ∧
      ∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ ≤ q := by
  let f : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ (Kraus.transferMap (B n)).toContinuousLinearMap
  let f₀ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (Kraus.transferMap b).toContinuousLinearMap
  have hcont : Continuous (fun A : MPSTensor d k ↦
      (Kraus.transferMap A).toContinuousLinearMap) := by
    refine continuous_clm_apply.mpr fun X ↦ ?_
    change Continuous (fun A : MPSTensor d k ↦ ∑ i : Fin d, A i * X * (A i)ᴴ)
    fun_prop
  have hf : Tendsto f atTop (𝓝 f₀) := hcont.continuousAt.tendsto.comp hB
  have hFix : ∀ n, f n 1 = 1 := fun n ↦ Kraus.map_one_of_isUnital _ (hBU n)
  have hSimple : ∀ n, (f n : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)).charpoly.rootMultiplicity
      1 = 1 := fun n ↦ by
    have hdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap (B n)) 1) = 1 :=
      finrank_eigenspace_eq_one_of_irreducible_positive
        (Kraus.mapLM (B n)) (Kraus.isPositiveMap_mapLM (B n))
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily (B n)
          (isIrreducibleFamily_of_isNormal (B n) (hBnorm n)))
        (r := 1) zero_le_one Matrix.PosDef.one
        (by simpa only [Kraus.mapLM_apply, Complex.ofReal_one, one_smul]
          using Kraus.map_one_of_isUnital (B n) (hBU n))
    exact simple_fixedEigenvalue_of_unital_positive _
      (Kraus.isPositiveMap_mapLM _) (Kraus.map_one_of_isUnital _ (hBU n)) hdim
  have hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 := by
    have hEq := ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
      f f₀ hf (1 : Matrix (Fin k) (Fin k) ℂ) one_ne_zero hFix hSimple q hqOne hSpecB
    change Module.End.eigenspace (Kraus.transferMap b) 1 =
      Submodule.span ℂ {(1 : Matrix (Fin k) (Fin k) ℂ)} at hEq
    rw [hEq]
    exact finrank_span_singleton one_ne_zero
  have hSpecb := ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    f f₀ hf 1 one_ne_zero hFix hSimple q hSpecB
  exact ⟨hDim, hSpecb⟩

end SpectralLimit

/-! ### Unital normalization and local-to-global constancy of relative `L`-symbols -/

section LSymbolPathInvariance

private theorem fixesMPV_of_smul {d D K : ℕ} (M : MPOTensor d K) {A : MPSTensor d D}
    (c : ℂ) (hinv : FixesMPV M A) : FixesMPV M (fun i ↦ c • A i) := by
  intro N hN
  have hmpv : (mpv (fun i ↦ c • A i) : (Fin N → Fin d) → ℂ) = (c ^ N) • mpv A := by
    funext s
    change (Kraus.evalWord (fun i ↦ c • A i) (List.ofFn s)).trace =
      c ^ N * (Kraus.evalWord A (List.ofFn s)).trace
    rw [Kraus.evalWord_smul, List.length_ofFn, Matrix.trace_smul, smul_eq_mul]
  rw [hmpv, Matrix.mulVec_smul, hinv N hN]

private theorem exists_actionData_lSymbol_eq_of_smul {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ ad' : ActionData F (fun i ↦ c • A i), ∀ g h : G,
      PermutationCochains.twoCochainEquiv.symm (ad'.lSymbol fd) () g h =
        PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  let A' : MPSTensor d D := fun i ↦ c • A i
  have hA' : Kraus.IsNormal A' := (isNormal_smul_iff hc A).2 hA
  have hinv' : ∀ g, FixesMPV (F.tensor g) A' := fun g ↦ fixesMPV_of_smul (F.tensor g) c (hinv g)
  have hact_smul : ∀ (K : ℕ) (M : MPOTensor d K) (w : List (Fin d)),
      Kraus.evalWord (actTensor M A') w = c ^ w.length • Kraus.evalWord (actTensor M A) w := by
    intro K M w
    have hact_letter : actTensor M A' = fun i ↦ c • actTensor M A i := by
      funext i
      ext p q
      simp only [actTensor_apply, A', Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    rw [hact_letter, Kraus.evalWord_smul]
  let ad' : ActionData F A' :=
    { V := ad.V
      W := ad.W
      isReduction := fun g ↦ by
        refine MPTensor.IsReduction.iff_forall_evalWord.mpr fun w ↦ ?_
        have hAw : Kraus.evalWord A' w = c ^ w.length • Kraus.evalWord A w := by
          simpa only [A', ← Pi.smul_def] using Kraus.evalWord_smul c A w
        rw [hact_smul _ (F.tensor g) w, hAw, Matrix.mul_smul, Matrix.smul_mul,
          (ad.isReduction g).evalWord w] }
  refine ⟨ad', fun g h ↦ Units.ext ?_⟩
  symm
  apply ActionData.eq_lSymbol_of_isDressedProportional fd ad' hA' hD hinv' g h
  obtain ⟨N₀, hN₀⟩ := ad.isDressedProportional_lSymbol (fd := fd) hA hinv () g h
  refine ⟨N₀, fun w hw ↦ ?_⟩
  have hactV : ad'.actV g h = ad.actV g h := rfl
  have hfuseV : ad'.fuseV fd g h = ad.fuseV fd g h := rfl
  rw [hactV, hfuseV, hact_smul _ (mulTensor (F.tensor g) (F.tensor h)) w,
    Matrix.mul_smul, Matrix.mul_smul, smul_comm, hN₀ w hw]

private theorem exists_unital_normal_representative
    {G : Type} [Group G] {d D : ℕ} [NeZero D]
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A) :
    ∃ (B : MPSTensor d D) (bd : ActionData F B),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ SamePositiveMpvRay A B ∧
      (∀ g, FixesMPV (F.tensor g) B) ∧ ∀ g h : G,
        PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () g h =
          PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero
    obtain ⟨L, hL, hInj⟩ : ∃ L, 0 < L ∧ Kraus.IsNBlkInjective A L := by
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp ((Kraus.isNormal_iff_eventually_isNBlkInjective A).mp hA)
      exact ⟨N₀ + 1, Nat.succ_pos N₀, hN₀ (N₀ + 1) (Nat.le_succ N₀)⟩
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈
        Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) := by
      rw [show Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) = ⊤
        from hInj]
      trivial
    have hrange_zero : Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _) ⊆ {0} := by
      rintro _ ⟨s, rfl⟩
      simp only [Set.mem_singleton_iff, Function.comp_apply]
      obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := Nat.exists_eq_succ_of_ne_zero hL.ne'
      subst hk
      simp [List.ofFn_succ, Kraus.evalWord_cons, hZero]
    have hbot : Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) =
        ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      exact hrange_zero.trans (by simp)
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨B, r, _, _, hr, _, hBU, hGauge⟩ := exists_unital_data_of_irreducible A hIrr hLetter
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hr).ne')
  let A' : MPSTensor d D := fun i ↦ c • A i
  have hA' : Kraus.IsNormal A' := (isNormal_smul_iff hc A).2 hA
  have hB : Kraus.IsNormal B := isNormal_of_gaugeEquiv hA' hGauge
  have hRay : SamePositiveMpvRay A B := samePositiveMpvRay_of_smul_gaugeEquiv c hc hGauge
  obtain ⟨ad', had'⟩ := exists_actionData_lSymbol_eq_of_smul fd hA (NeZero.pos D) hinv ad hc
  obtain ⟨X, hX⟩ := hGauge
  have hGP : GaugePhaseEquiv A' B :=
    ⟨X, 1, by simp, fun i ↦ by
      simpa only [A', c, one_smul, Matrix.mul_smul, Matrix.smul_mul] using hX i⟩
  have hinv' : ∀ g, FixesMPV (F.tensor g) A' := fun g ↦ fixesMPV_of_smul (F.tensor g) c (hinv g)
  have hinvB : ∀ g, FixesMPV (F.tensor g) B := fun g ↦
    TNLean.MPS.LSymbolSpectralReduction.fixesMPV_of_gaugePhaseEquiv (F.tensor g) hGP (hinv' g)
  obtain ⟨bd, hbd⟩ :=
    TNLean.MPS.LSymbolSpectralReduction.exists_actionData_lSymbol_eq_of_gaugePhaseEquiv
      hA' (NeZero.pos D) hinv' hGP fd ad'
  refine ⟨B, bd, hB, hBU, hRay, hinvB, fun g h ↦ (hbd g h).trans (had' g h)⟩

private theorem normal_unital_simple_fixed {d D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap A) 1) = 1 ∧
      (Kraus.transferMap A).charpoly.rootMultiplicity 1 = 1 := by
  have hdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap A) 1) = 1 :=
    finrank_eigenspace_eq_one_of_irreducible_positive
      (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA))
      (r := 1) zero_le_one Matrix.PosDef.one
      (by simpa only [Kraus.mapLM_apply, Complex.ofReal_one, one_smul]
        using Kraus.map_one_of_isUnital A hAU)
  exact ⟨hdim, simple_fixedEigenvalue_of_unital_positive _
    (Kraus.isPositiveMap_mapLM _) (Kraus.map_one_of_isUnital _ hAU) hdim⟩

private theorem eventually_relative_lSymbol_isMulCoboundary₂_of_tendsto_normal_ray_sequence
    {G : Type} [Group G] [Finite G] {d D k r : ℕ} [NeZero D] [NeZero k]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (A : MPSTensor d D) (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A)
    (hinvA : ∀ g, FixesMPV (F.tensor g) A) (ad₀ : ActionData F A)
    (B : ℕ → MPSTensor d k) (hBnorm : ∀ n, Kraus.IsNormal (B n))
    (hBU : ∀ n, Kraus.IsUnital (B n)) (hinvB : ∀ n g, FixesMPV (F.tensor g) (B n))
    (ad : ∀ n, ActionData F (B n))
    (Q : ℕ → MPSTensor d r) (a : MPSTensor d r) (hQ : Tendsto Q atTop (𝓝 a))
    (hanz : ∀ N : ℕ, 0 < N → (mpv a : (Fin N → Fin d) → ℂ) ≠ 0)
    (hRay : ∀ n, SamePositiveMpvRay (Q n) (B n)) (hRay₀ : SamePositiveMpvRay a A)
    (q : ℝ) (hq : 0 ≤ q) (hqOne : q < 1)
    (hSpecA : ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ q)
    (hSpecB : ∀ n z, z ∈ spectrum ℂ (Kraus.transferMap (B n)) → z ≠ 1 → ‖z‖ ≤ q) :
    ∀ᶠ n in atTop, groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2)) := by
  classical
  by_contra hClass
  obtain ⟨ψ, hψ, hBad⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ n in atTop, ¬ groupCohomology.IsMulCoboundary₂
        ((fun p : G × G ↦
            PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2) /
          (fun p : G × G ↦
            PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2))
      from not_eventually.mp hClass)
  choose σ hσ hσTrace hσFix using
    fun n ↦ exists_faithful_adjoint_density_of_isNormal_unital (hBnorm n) (hBU n)
  obtain ⟨b, τ, hbU, hτ, hτFix, φ, hφ, hConv, hσConv⟩ :=
    exists_subsequence_unital_stationary_limit (B ∘ ψ) (σ ∘ ψ)
      (fun n ↦ hBU (ψ n)) (fun n ↦ ⟨(hσ (ψ n)).posSemidef, hσTrace (ψ n)⟩)
      (fun n ↦ hσFix (ψ n))
  let η := ψ ∘ φ
  have hη : Tendsto η atTop atTop := hψ.comp hφ.tendsto_atTop
  obtain ⟨hbDim, hbSpec⟩ := transfer_limit_eigenspace_and_spectrum
    (B ∘ η) b hConv (fun n ↦ hBnorm (η n)) (fun n ↦ hBU (η n)) q hqOne (fun n ↦ hSpecB (η n))
  obtain ⟨E, K, hK, hSupport⟩ := hτ.1.isOrthogonalProjection_supportProj.exists_range_isometry
  let C : MPSTensor d E := fun i ↦ Kᴴ * b i * K
  have hAdim := (normal_unital_simple_fixed hA hAU).1
  have hAnorm := norm_mpvState_tendsto_one_of_transfer_spectrum A hAU hAdim q hq hqOne hSpecA
  have hbnorm := norm_mpvState_tendsto_one_of_transfer_spectrum b hbU hbDim q hq hqOne hbSpec
  have hbnz : ∀ᶠ N in atTop, (mpv b : (Fin N → Fin d) → ℂ) ≠ 0 := by
    filter_upwards [(tendsto_order.mp hbnorm).1 0 zero_lt_one] with N hN hzero
    have hs : mpvState b N = 0 := by
      ext s
      simp only [mpvState_apply, hzero, Pi.zero_apply, PiLp.zero_apply]
    simp only [hs, norm_zero, lt_self_iff_false] at hN
  have hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv b : (Fin N → Fin d) → ℂ)} := by
    filter_upwards [hbnz, eventually_gt_atTop 0] with N hbN hN
    exact (hRay₀ N hN).symm.trans (mpv_span_eq_of_tendsto
      (Q ∘ η) (B ∘ η) a b (hQ.comp hη) hConv
      (Eventually.of_forall fun n ↦ hRay (η n) N hN) (hanz N hN) hbN)
  have hBound : ∀ᶠ N in atTop, ‖mpvState A N‖ ≤ (2 : ℝ) :=
    ((tendsto_order.mp hAnorm).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq A b hSpan hAnorm hbnorm
  obtain ⟨Λ, hΛ, _, hΛfix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA hAU
  obtain ⟨_, hDE, hGauge⟩ := exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap
    A b C (isIrreducibleFamily_of_isNormal A hA)
    Λ hΛ hΛfix hbU hbDim τ hτ.1 hτFix hτ.2 K hK hSupport (fun _ ↦ rfl)
    q hq hqOne hbSpec 2 hBound hOverlap
  have hGauge' : GaugePhaseEquiv A (hDE ▸ C) := by
    subst hDE
    simpa using hGauge
  have hGood :=
    LSymbolSequenceStability.eventually_relative_lSymbol_isMulCoboundary₂_of_tendsto_unital
      hF fd A hA hinvA ad₀ (B ∘ η) b hConv
      (fun n ↦ hBnorm (η n)) (fun n ↦ hBU (η n))
      (fun n ↦ (normal_unital_simple_fixed (hBnorm (η n)) (hBU (η n))).2)
      (fun n z hz h1 ↦ lt_of_le_of_lt (hSpecB (η n) z hz h1) hqOne)
      (fun n ↦ hinvB (η n)) (fun n ↦ ad (η n))
      hbU hbDim (fun z hz h1 ↦ lt_of_le_of_lt (hbSpec z hz h1) hqOne)
      (σ ∘ η) (fun n ↦ hσ (η n)) (fun n ↦ hσTrace (η n)) (fun n ↦ hσFix (η n))
      τ hτ.1 hτ.2 hτFix hσConv K hK hSupport C (fun _ ↦ rfl) hDE hGauge'
  obtain ⟨n, hn⟩ := hGood.exists
  exact hBad (φ n) hn

private theorem exists_reindexed_normal_mpo_tensor {G : Type} [Group G] {d D E r : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    (hDim : D = E) (A : MPSTensor d D) (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A)
    (Q : MPSTensor d r) (hRay : SamePositiveMpvRay Q A)
    (q : ℝ) (hSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ q)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A) :
    ∃ (B : MPSTensor d E) (bd : ActionData F B),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ SamePositiveMpvRay Q B ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap B), z ≠ 1 → ‖z‖ ≤ q) ∧
      (∀ g, FixesMPV (F.tensor g) B) ∧
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () p.1 p.2) =
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () p.1 p.2) := by
  subst hDim
  exact ⟨A, ad, hA, hAU, hRay, hSpec, hinv, rfl⟩

private theorem relative_lSymbol_isMulCoboundary₂_of_samePositiveMpvRay_unital_normal
    {G : Type} [Group G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hA₀U : Kraus.IsUnital A₀) (hA₁U : Kraus.IsUnital A₁)
    (hRay : SamePositiveMpvRay A₀ A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀) (hinv₁ : ∀ g, FixesMPV (F.tensor g) A₁)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁)
    (q : ℝ) (hq : 0 ≤ q) (hqOne : q < 1)
    (hSpec₀ : ∀ z ∈ spectrum ℂ (Kraus.transferMap A₀), z ≠ 1 → ‖z‖ ≤ q)
    (hSpec₁ : ∀ z ∈ spectrum ℂ (Kraus.transferMap A₁), z ≠ 1 → ‖z‖ ≤ q) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
  have hDim₀ := (normal_unital_simple_fixed hA₀ hA₀U).1
  have hDim₁ := (normal_unital_simple_fixed hA₁ hA₁U).1
  have hNorm₀ := norm_mpvState_tendsto_one_of_transfer_spectrum A₀ hA₀U hDim₀ q hq hqOne hSpec₀
  have hNorm₁ := norm_mpvState_tendsto_one_of_transfer_spectrum A₁ hA₁U hDim₁ q hq hqOne hSpec₁
  have hBound : ∀ᶠ N in atTop, ‖mpvState A₀ N‖ ≤ (2 : ℝ) :=
    ((tendsto_order.mp hNorm₀).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv A₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv A₁ : (Fin N → Fin d) → ℂ)} :=
    (eventually_gt_atTop 0).mono fun N hN ↦ hRay N hN
  have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq A₀ A₁ hSpan hNorm₀ hNorm₁
  obtain ⟨τ₀, hτ₀, _, hτ₀fix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA₀ hA₀U
  obtain ⟨τ₁, hτ₁, hτ₁tr, hτ₁fix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA₁ hA₁U
  have hSupp1 : (1 : Matrix (Fin D₁) (Fin D₁) ℂ) * (1 : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ =
      hτ₁.posSemidef.supportProj := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, hτ₁.supportProj_eq_one]
  obtain ⟨_, hDE, hGauge⟩ := exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap
    A₀ A₁ A₁ (isIrreducibleFamily_of_isNormal A₀ hA₀)
    τ₀ hτ₀ hτ₀fix hA₁U hDim₁ τ₁ hτ₁.posSemidef hτ₁fix hτ₁tr
    (1 : Matrix (Fin D₁) (Fin D₁) ℂ) (by simp [Matrix.IsIsometry]) hSupp1
    (fun i ↦ by simp) q hq hqOne hSpec₁ 2 hBound hOverlap
  subst hDE
  have hGP : GaugePhaseEquiv A₀ A₁ := by simpa using hGauge
  obtain ⟨ad₁', had₁'⟩ :=
    TNLean.MPS.LSymbolSpectralReduction.exists_actionData_lSymbol_eq_of_gaugePhaseEquiv
      hA₀ (NeZero.pos D₀) hinv₀ hGP fd ad₀
  have hcob := ActionData.relative_lSymbol_isMulCoboundary₂_div hF hA₁ hA₁
    (NeZero.pos D₀) (NeZero.pos D₀) hinv₁ hinv₁ fd fd ad₁ ad₁' ad₁ ad₁
  have hEq :
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁'.lSymbol fd) () p.1 p.2 /
            PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2 /
            PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) =
      ((fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
    funext p
    simp only [Pi.div_apply, had₁' p.1 p.2, div_self', div_one]
  rwa [hEq] at hcob

/-- **Path invariance of relative action `L`-symbols along an `MPOExactMPSGroundPath`:**
if a finite-group normal MPO representation `F` commutes with every finite-ring Hamiltonian of a
gapped nearest-neighbor interaction path whose unique ground lines are realized by a continuous
ambient MPS family with pointwise normal representatives, and the initial normal endpoint `A₀` is
`F`-invariant, then the final normal endpoint `A₁` is automatically `F`-invariant and the relative
action `L`-symbol of `A₀` and `A₁` is a two-coboundary.
Source context: arXiv:1010.3732, Section II.F and Appendix C; arXiv:2203.12563, Section 4;
arXiv:2502.20257, Section `sec:CZ`, line 3970. -/
theorem MPOExactMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedInteractionPath F h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hRay₁ : SamePositiveMpvRay (Q.tensor 1) A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
  classical
  obtain ⟨r, hr, hrOne, hTransfer⟩ := Q.exists_uniform_unital_normal_transfer_bound
  have hPointData : ∀ t : unitInterval, ∃ D : ℕ, 0 < D ∧ D ≤ Q.bondDimension ∧
      ∃ (B : MPSTensor d D) (bd : ActionData F B),
        Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ SamePositiveMpvRay (Q.tensor t) B ∧
        (∀ g, FixesMPV (F.tensor g) B) := by
    intro t
    obtain ⟨D, hD, hBound, A, hA, hRay⟩ := Q.normal_representative t t.property
    let : NeZero D := ⟨hD.ne'⟩
    have hinvA : ∀ g, FixesMPV (F.tensor g) A := Q.fixesMPV_of_zero hRay₀ hinv₀ t hRay
    obtain ⟨adA⟩ := GroupFamily.nonempty_actionData hA hD hinvA
    obtain ⟨B, bd, hB, hBU, hAB, hinvB, _⟩ := exists_unital_normal_representative fd A hA hinvA adA
    exact ⟨D, hD, hBound, B, bd, hB, hBU, hRay.trans hAB, hinvB⟩
  choose D hD hBound B bd hBnorm hBU hBRay hBinv using hPointData
  let ω : unitInterval → ScalarCocycle G :=
    fun t p ↦ PermutationCochains.twoCochainEquiv.symm ((bd t).lSymbol fd) () p.1 p.2
  have hLocal : ∀ t₀ : unitInterval, ∀ᶠ t in 𝓝 t₀,
      groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) := by
    intro t₀
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently
      (show ∃ᶠ t in 𝓝 t₀, ¬ groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) from
        not_eventually.mp hNot)
    let dim : ℕ → Fin (Q.bondDimension + 1) :=
      fun n ↦ ⟨D (x n), Nat.lt_succ_of_le (hBound (x n))⟩
    obtain ⟨⟨k, hkBound⟩, hInfinite⟩ := Finite.exists_infinite_fiber dim
    have hInfinite' : {n | dim n = ⟨k, hkBound⟩}.Infinite := Set.infinite_coe_iff.mp hInfinite
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ dim n = ⟨k, hkBound⟩)
    have hφ : StrictMono φ := Nat.nth_strictMono hInfinite'
    let s := x ∘ φ
    have hs : Tendsto s atTop (𝓝 t₀) := hx.comp hφ.tendsto_atTop
    have hDim : ∀ n, D (s n) = k := fun n ↦
      congrArg Fin.val (Nat.nth_mem_of_infinite hInfinite' n)
    have hkPos : 0 < k := by rw [← hDim 0]; exact hD (s 0)
    let : NeZero k := ⟨hkPos.ne'⟩
    let : NeZero (D t₀) := ⟨(hD t₀).ne'⟩
    have hReidx : ∀ n, ∃ (C : MPSTensor d k) (cd : ActionData F C),
        Kraus.IsNormal C ∧ Kraus.IsUnital C ∧ SamePositiveMpvRay (Q.tensor (s n)) C ∧
        (∀ z ∈ spectrum ℂ (Kraus.transferMap C), z ≠ 1 → ‖z‖ ≤ r) ∧
        (∀ g, FixesMPV (F.tensor g) C) ∧
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (cd.lSymbol fd) () p.1 p.2) =
          ω (s n) := fun n ↦
      exists_reindexed_normal_mpo_tensor fd (hDim n) (B (s n)) (hBnorm (s n)) (hBU (s n))
        (Q.tensor (s n)) (hBRay (s n)) r
        (hTransfer (s n) (s n).property (D (s n)) (hD (s n)) (B (s n))
          (hBnorm (s n)) (hBU (s n)) (hBRay (s n)))
        (hBinv (s n)) (bd (s n))
    choose C cd hCnorm hCU hCRay hCSpec hCinv hClSym using hReidx
    have hQcont : Continuous (fun t : unitInterval ↦ Q.tensor t) := Q.continuous.domRestrict
    have hGood := eventually_relative_lSymbol_isMulCoboundary₂_of_tendsto_normal_ray_sequence
      hF fd (B t₀) (hBnorm t₀) (hBU t₀) (hBinv t₀) (bd t₀)
      C hCnorm hCU hCinv cd
      (fun n ↦ Q.tensor (s n)) (Q.tensor t₀) (hQcont.continuousAt.tendsto.comp hs)
      (fun N hN ↦ Q.nonzero t₀ t₀.property N hN)
      hCRay (hBRay t₀) r hr.le hrOne
      (hTransfer t₀ t₀.property (D t₀) (hD t₀) (B t₀) (hBnorm t₀) (hBU t₀) (hBRay t₀))
      hCSpec
    obtain ⟨n, hn⟩ := hGood.exists
    rw [hClSym n] at hn
    exact hBad (φ n) hn
  have hPath : groupCohomology.IsMulCoboundary₂ (ω 0 / ω 1) :=
    TNLean.Algebra.isMulCoboundary₂_div_of_eventually_at_all_points ω hLocal 0 1
  have hinv₁ : ∀ g, FixesMPV (F.tensor g) A₁ := Q.fixesMPV_of_zero hRay₀ hinv₀ 1 hRay₁
  obtain ⟨B₀, bd₀, hB₀norm, hB₀U, hB₀Ray, hB₀inv, hB₀l⟩ :=
    exists_unital_normal_representative fd A₀ hA₀ hinv₀ ad₀
  obtain ⟨B₁, bd₁, hB₁norm, hB₁U, hB₁Ray, hB₁inv, hB₁l⟩ :=
    exists_unital_normal_representative fd A₁ hA₁ hinv₁ ad₁
  let : NeZero (D 0) := ⟨(hD 0).ne'⟩
  let : NeZero (D 1) := ⟨(hD 1).ne'⟩
  have hEnd₀ : groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₀.lSymbol fd) () p.1 p.2) /
        ω 0) :=
    relative_lSymbol_isMulCoboundary₂_of_samePositiveMpvRay_unital_normal hF fd
      hB₀norm (hBnorm 0) hB₀U (hBU 0) (hB₀Ray.symm.trans (hRay₀.symm.trans (hBRay 0)))
      hB₀inv (hBinv 0) bd₀ (bd 0) r hr.le hrOne
      (hTransfer 0 (by simp) D₀ (NeZero.pos D₀) B₀ hB₀norm hB₀U (hRay₀.trans hB₀Ray))
      (hTransfer 0 (by simp) (D 0) (hD 0) (B 0) (hBnorm 0) (hBU 0) (hBRay 0))
  have hEnd₁ : groupCohomology.IsMulCoboundary₂
      (ω 1 /
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₁.lSymbol fd) () p.1 p.2)) :=
    relative_lSymbol_isMulCoboundary₂_of_samePositiveMpvRay_unital_normal hF fd
      (hBnorm 1) hB₁norm (hBU 1) hB₁U ((hBRay 1).symm.trans (hRay₁.trans hB₁Ray))
      (hBinv 1) hB₁inv (bd 1) bd₁ r hr.le hrOne
      (hTransfer 1 (by simp) (D 1) (hD 1) (B 1) (hBnorm 1) (hBU 1) (hBRay 1))
      (hTransfer 1 (by simp) D₁ (NeZero.pos D₁) B₁ hB₁norm hB₁U (hRay₁.trans hB₁Ray))
  have hEq₀ :
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₀.lSymbol fd) () p.1 p.2) =
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) :=
    funext fun p ↦ hB₀l p.1 p.2
  have hEq₁ :
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₁.lSymbol fd) () p.1 p.2) =
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) :=
    funext fun p ↦ hB₁l p.1 p.2
  rw [hEq₀] at hEnd₀
  rw [hEq₁] at hEnd₁
  obtain ⟨x₀, hx₀⟩ := hEnd₀
  obtain ⟨xP, hxP⟩ := hPath
  obtain ⟨x₁, hx₁⟩ := hEnd₁
  refine ⟨fun g ↦ x₀ g * xP g * x₁ g, fun g h ↦ ?_⟩
  let l0 : ℂˣ := PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () g h
  let l1 : ℂˣ := PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () g h
  have h0 : x₀ h / x₀ (g * h) * x₀ g = l0 / ω 0 (g, h) := hx₀ g h
  have hP : xP h / xP (g * h) * xP g = ω 0 (g, h) / ω 1 (g, h) := hxP g h
  have h1 : x₁ h / x₁ (g * h) * x₁ g = ω 1 (g, h) / l1 := hx₁ g h
  change (x₀ h * xP h * x₁ h) / (x₀ (g * h) * xP (g * h) * x₁ (g * h)) *
      (x₀ g * xP g * x₁ g) = l0 / l1
  apply Units.ext
  have h0v := congrArg Units.val h0
  have hPv := congrArg Units.val hP
  have h1v := congrArg Units.val h1
  simp only [Units.val_mul, Units.val_div_eq_div_val] at h0v hPv h1v ⊢
  have hω0 := (ω 0 (g, h)).ne_zero
  have hω1 := (ω 1 (g, h)).ne_zero
  have ha1 := l1.ne_zero
  have hx0 := (x₀ (g * h)).ne_zero
  have hxP := (xP (g * h)).ne_zero
  have hx1 := (x₁ (g * h)).ne_zero
  calc (x₀ h : ℂ) * xP h * x₁ h / ((x₀ (g * h) : ℂ) * xP (g * h) * x₁ (g * h)) *
        ((x₀ g : ℂ) * xP g * x₁ g)
      = ((x₀ h : ℂ) / x₀ (g * h) * x₀ g) * ((xP h : ℂ) / xP (g * h) * xP g) *
          ((x₁ h : ℂ) / x₁ (g * h) * x₁ g) := by field_simp
    _ = ((l0 : ℂ) / ω 0 (g, h)) * ((ω 0 (g, h) : ℂ) / ω 1 (g, h)) *
          ((ω 1 (g, h) : ℂ) / l1) := by rw [h0v, hPv, h1v]
    _ = (l0 : ℂ) / l1 := by field_simp

/-- Cohomological form of `MPOExactMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂`:
the relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of the two normal endpoints
vanishes.
Source context: arXiv:1010.3732, Section II.F and Appendix C; arXiv:2203.12563, Section 4;
arXiv:2502.20257, Section `sec:CZ`, line 3970. -/
theorem MPOExactMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedInteractionPath F h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hRay₁ : SamePositiveMpvRay (Q.tensor 1) A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF hA₀ hA₁ (NeZero.pos D₀) (NeZero.pos D₁)
          hinv₀ (Q.fixesMPV_of_zero hRay₀ hinv₀ 1 hRay₁) fd ad₀ ad₁)) = 0 := by
  have hcob := Q.relative_lSymbol_endpoints_isMulCoboundary₂ hF fd hA₀ hA₁ hRay₀ hRay₁ hinv₀ ad₀ ad₁
  have h1 : groupCohomology.IsMulCocycle₂ (1 : ScalarCocycle G) :=
    (isMulCocycle₂_iff (1 : ScalarCocycle G)).2 fun _ _ _ ↦ by simp
  have hzero : groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂ h1) = 0 := by
    have : groupCohomology.cocyclesOfIsMulCocycle₂ h1 = 0 := by
      ext p; rfl
    rw [this, map_zero]
  rw [← hzero]
  apply (H2π_eq_iff_isMulCoboundary₂_div _ h1).2
  have hEq :
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) / 1 =
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) := by
    funext p
    simp [Pi.div_apply]
  rw [hEq]
  exact hcob

end LSymbolPathInvariance

end TNLean.MPS.MPOExactGroundPathClass
