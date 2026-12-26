/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.PeriodicBondPadding
public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
import TNLean.MPS.Symmetry.GroundPath.ExactGroundPathWindowClustering
import TNLean.MPS.CanonicalForm.Correlation.FiniteRingCorrelationLimit
import TNLean.MPS.Symmetry.GroundPath.InjectiveTracePreservingGauge
import TNLean.MPS.Symmetry.PeriodicRay.PositiveRayExpectations
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Common transfer spectral bounds from a physical Hamiltonian gap

The physical path supplies a common finite-ring correlation rate via
Hastings–Koma exponential clustering. Actual window geometry transfers it to
each trace-preserving block-injective representative of the periodic ground
lines, and pointwise primitivity yields the finite-to-limiting correlation
passage, giving a single bound `r < 1` on the nonunit transfer spectrum.

Passing to a trace-preserving gauge with a faithful stationary density then
removes those auxiliary choices and produces a common unital transfer bound for
both continuous `ExactMPSGroundPath` families and symmetry-free pointwise
`GappedInteractionPath` ground-line families.

Source: SPC11, arXiv:1010.3732, Section II.F, lines 929–953, and
Hastings–Koma, arXiv:math-ph/0507008, Section 3.
-/

@[expose] public section

noncomputable section

open Filter MPTensor
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor

section ExactGroundPathTransferBound

variable {G : Type} [Group G] {d : ℕ}
  {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
  {h₀ h₁ : MPOTensor.ChainOperator d 2}
  {P : SymmetricGappedInteractionPath U h₀ h₁}

/-- The actual physical gap gives a common bound below one on the
nonunit transfer spectrum of every trace-preserving block-injective
representative of the periodic rays with a faithful trace-one fixed
density. Its finite-ring convergence is derived pointwise; no uniform
transfer-gap or correlation conclusion is an extra premise.
Source: SPC11, arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem ExactMPSGroundPath.exists_uniform_tracePreserving_transfer_bound
    (Q : ExactMPSGroundPath P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, ∀ _ : NeZero D,
      ∀ A : MPSTensor d D, SamePositiveMpvRay (Q.tensor γ) A →
      ∀ L : ℕ, 0 < L → Kraus.IsNBlkInjective A L →
      (∑ i, (A i)ᴴ * A i = 1) →
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, ρ.PosDef →
      Kraus.mapLM A ρ = ρ → Matrix.trace ρ = 1 →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ r := by
  obtain ⟨K, κ, hK, hκ, hEst⟩ :=
    Q.toGappedMPSGroundLinePath.exists_uniform_ray_window_correlation_bound
  refine ⟨Real.exp (-κ), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  intro γ hγ D hD A hRay L hL hInj hTP ρ hρ hfix htr z hz hzne
  let : NeZero D := hD
  apply norm_transfer_spectrum_le_of_finite_mpvConnectedCorrelator_bound
    hL hInj hTP hρ hfix htr (Real.exp_pos _) ?_ hz hzne
  intro X Y
  refine ⟨K * ((L : ℝ) + 1) * ‖X‖ * ‖Y‖, 1, fun t ht ↦ ?_⟩
  filter_upwards [eventually_ge_atTop t] with n hn
  have h := hEst γ hγ D A hRay L hL X Y t ht n hn
  simpa only [← Real.exp_natCast_mul, mul_comm (t : ℝ) (-κ)] using h

/-- The actual physical gap gives one common bound below one for all
unital injective representatives of its periodic rays. Trace-preserving
normalization, the faithful stationary density, finite-ring convergence
and the spectral comparison are all derived. No transfer-bound or
continuous minimal-gauge choice is assumed.
Source: SPC11, arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem ExactMPSGroundPath.exists_uniform_unital_transfer_bound
    (Q : ExactMPSGroundPath P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsInjective A → Kraus.IsUnital A →
      SamePositiveMpvRay (Q.tensor γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ r := by
  obtain ⟨r, hr, hrOne, hEst⟩ := Q.exists_uniform_tracePreserving_transfer_bound
  refine ⟨r, hr, hrOne, ?_⟩
  intro γ hγ D hD A hA hUnital hRay z hz hzne
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, ρ, _, hB, hTP, hρ, hfix, htr, hAB, hSpec⟩ :=
    exists_tpGauge_of_isInjective_unital hA hUnital
  rw [hSpec] at hz
  exact hEst γ hγ D inferInstance B (hRay.trans hAB) 1 zero_lt_one
    (Kraus.isNBlkInjective_one_of_isInjective hB) hTP ρ hρ hfix htr z hz hzne

end ExactGroundPathTransferBound

/-- Along any uniformly gapped nearest-neighbor interaction path admitting pointwise
unique-ground-line MPS representatives of bounded bond dimension `≤ M`, Hastings–Koma
exponential clustering gives a single bound `r < 1` on the nonunit transfer spectrum of
every unital normal tensor spanning its ground lines for `N ≥ 2`.
Source context: arXiv:1010.3732, Section II.F.2. -/
theorem GappedInteractionPath.exists_uniform_unital_normal_transfer_bound
    {d : ℕ} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : GappedInteractionPath h₀ h₁) (M : ℕ)
    (hGL : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      ∃ D : ℕ, D ≤ M ∧ ∃ A : MPSTensor d D, IsUniqueGroundLine (P.interaction γ) A) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      IsUniqueGroundLine (P.interaction γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ r := by
  classical
  choose Dγ hBoundγ Aγ hAγGL using fun t : unitInterval ↦ hGL t t.property
  let Qgapped : GappedMPSGroundLinePath d :=
    { interaction := P.interaction
      hermitian := P.hermitian
      norm_le_one := P.norm_le_one
      gap := P.gap
      bondDimension := M
      tensor := fun γ ↦ if hγ : γ ∈ Set.Icc (0 : ℝ) 1 then
        padBond (Aγ ⟨γ, hγ⟩) M else 0
      nonzero := fun γ hγ N hN ↦ by
        simp only [dite_eq_left hγ]
        rw [funext (mpv_padBond (Aγ ⟨γ, hγ⟩) (hBoundγ ⟨γ, hγ⟩) (by omega))]
        exact fun h0 ↦ (hAγGL ⟨γ, hγ⟩).mpvState_ne_zero hN (congrArg (WithLp.toLp 2) h0)
      ground_line := fun γ hγ ↦ by
        simp only [dite_eq_left hγ]
        exact (hAγGL ⟨γ, hγ⟩).of_samePositiveMpvRay fun N hN ↦ by
          rw [funext (mpv_padBond (Aγ ⟨γ, hγ⟩) (hBoundγ ⟨γ, hγ⟩) hN)] }
  obtain ⟨K, κ, _, hκ, hEst⟩ := Qgapped.exists_uniform_window_correlation_bound
  refine ⟨Real.exp (-κ), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ), ?_⟩
  intro γ hγ D hD A hA hAU hAGL z hz hzne
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, ρ, L, hL, hBInj, hTP, hρ, hfix, htr, hAB, hSpec⟩ :=
    exists_tpGauge_of_isNormal_unital hA hAU
  rw [hSpec] at hz
  apply norm_transfer_spectrum_le_of_finite_mpvConnectedCorrelator_bound
    hL hBInj hTP hρ hfix htr (Real.exp_pos _) ?_ hz hzne
  intro X Y
  refine ⟨K * ((L : ℝ) + 1) * ‖X‖ * ‖Y‖, 1, fun s hs ↦ ?_⟩
  filter_upwards [Filter.eventually_ge_atTop s] with n hn
  let N := L + s + L + n
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hQeq : Qgapped.tensor γ = padBond (Aγ ⟨γ, hγ⟩) M := by
    dsimp only [Qgapped]; exact dite_eq_left hγ
  have hSpanN : Submodule.span ℂ {(mpv (Qgapped.tensor γ) : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)} := by
    rw [hQeq, funext (mpv_padBond (Aγ ⟨γ, hγ⟩) (hBoundγ ⟨γ, hγ⟩) (by omega))]
    exact ((hAγGL ⟨γ, hγ⟩).span_mpv_eq hN2 hAGL).trans (hAB N (by omega))
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.mp hSpanN
  have hstate : mpvState B N = (c : ℂ) • mpvState (Qgapped.tensor γ) N := by
    unfold mpvState
    rw [← map_smul]
    exact congrArg (EuclideanSpace.equiv (ι := Cfg d N) (𝕜 := ℂ)).symm hc.symm
  have hExpEq : ∀ O : MPOTensor.ChainOperator d N,
      mpvExpectation B N O = mpvExpectation (Qgapped.tensor γ) N O := fun O ↦ by
    rw [mpvExpectation_eq_inner_div_norm_sq, mpvExpectation_eq_inner_div_norm_sq, hstate,
      Matrix.inner_toEuclideanCLM_div_norm_sq_smul _ _ c.ne_zero]
  have hCorrEq : mpvConnectedCorrelator B N 0 (L + s) X Y =
      mpvConnectedCorrelator (Qgapped.tensor γ) N 0 (L + s) X Y := by
    simp only [mpvConnectedCorrelator, hExpEq]
  rw [hCorrEq]
  have h := hEst γ hγ L hL X Y s hs n hn
  simpa only [← Real.exp_natCast_mul, mul_comm (s : ℝ) (-κ)] using h

end MPSTensor

end
