/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.DecayingCorrelations
public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
import TNLean.MPS.CanonicalForm.Correlation.WindowClustering
import TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximationError

/-!
# Passing actual finite-ring correlations to limiting contractions

Block injectivity and trace preservation give pointwise primitivity, so the
transfer eigenvalues other than one have modulus at most some `s < 1`. For
`s < r < 1` the connected correlator with return interval `n` differs from its
limiting contraction by at most `C r^n`. The rate depends on the tensor.

An eventual finite-ring correlation bound therefore bounds the limiting
contraction. The existing eigenvalue observables then transfer any common
finite-ring rate to the nonunit transfer spectrum, with no convergence or
limiting-correlation estimate supplied as a premise.

Source: arXiv:2307.01696, Supplemental Material, proof of Lemma 2;
SPC11, arXiv:1010.3732, Section II.F, lines 929–953.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.Operator

namespace MPSTensor

variable {d D L : ℕ}

/-- The actual finite periodic connected correlator converges to its
fixed-point contraction as the unobserved return interval grows. Only
pointwise block injectivity is used: no uniform transfer gap or assumed
convergence is required. Source: arXiv:2307.01696, Supplemental Material,
proof of Lemma 2, expansion of the final transfer power. -/
theorem tendsto_mpvConnectedCorrelator_limitCorrelator [NeZero D]
    {A : MPSTensor d D} (hL0 : 0 < L) (hL : Kraus.IsNBlkInjective A L)
    (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hρfix : Kraus.mapLM A ρ = ρ) (hρtr : Matrix.trace ρ = 1)
    (X Y : Matrix (Cfg d L) (Cfg d L) ℂ) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦ mpvConnectedCorrelator A (L + t + L + n) 0 (L + t) X Y)
      atTop (nhds (limitCorrelator A ρ (by rw [hρtr]; exact one_ne_zero) L X Y t)) := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_eigenvalue_norm_le_of_isNormal A ⟨L, hL0, hL⟩ hA
  have hs' : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  obtain ⟨r, hsr, hr1⟩ := exists_between hs1
  obtain ⟨C, -, hC⟩ := exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le hL0 hL hA hρ
    hρfix hρtr (by rw [hρtr]; exact one_ne_zero) (lam₂ := s)
    (fun μ hμ hne ↦ (hs μ hμ hne).trans_eq hs'.symm) (hs'.trans_lt hsr) hr1.le
    (M := max ‖Matrix.toEuclideanCLM (n := Cfg d L) (𝕜 := ℂ) X‖
      ‖Matrix.toEuclideanCLM (n := Cfg d L) (𝕜 := ℂ) Y‖) (by positivity)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦
      (hC L X Y (le_max_left _ _) (le_max_right _ _) t n ht hn).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hs0.trans hsr).le hr1).const_mul C

/-- An eventual bound on the actual finite-ring correlators survives the
thermodynamic limit. The convergence is derived from block injectivity,
not supplied. Source: arXiv:2307.01696, Supplemental Material, proof of
Lemma 2, finite-size correction to the fixed-point contraction. -/
theorem norm_limitCorrelator_le_of_eventually_mpvConnectedCorrelator_le [NeZero D]
    {A : MPSTensor d D} (hL0 : 0 < L) (hL : Kraus.IsNBlkInjective A L)
    (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hρfix : Kraus.mapLM A ρ = ρ) (hρtr : Matrix.trace ρ = 1)
    (X Y : Matrix (Cfg d L) (Cfg d L) ℂ) {t : ℕ} (ht : 1 ≤ t) {B : ℝ}
    (hFinite : ∀ᶠ n : ℕ in atTop,
      ‖mpvConnectedCorrelator A (L + t + L + n) 0 (L + t) X Y‖ ≤ B) :
    ‖limitCorrelator A ρ (by rw [hρtr]; exact one_ne_zero) L X Y t‖ ≤ B :=
  le_of_tendsto (tendsto_mpvConnectedCorrelator_limitCorrelator
    hL0 hL hA hρ hρfix hρtr X Y ht).norm hFinite

/-- A common eventual finite-ring correlation rate bounds the actual
nonunit transfer spectrum. Pointwise convergence is proved above and the
eigenvalue observables are reused; no limiting-correlation or uniform
transfer-gap premise is introduced. The finite-ring bound is explicit,
so this is a bridge for the physical clustering theorem, rather than the
physical-gap implication itself. Source: SPC11, arXiv:1010.3732,
Section II.F, lines 929–953; arXiv:2307.01696, proof of Lemma 2. -/
theorem norm_transfer_spectrum_le_of_finite_mpvConnectedCorrelator_bound [NeZero D]
    {A : MPSTensor d D} (hL0 : 0 < L) (hL : Kraus.IsNBlkInjective A L)
    (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hρfix : Kraus.mapLM A ρ = ρ) (hρtr : Matrix.trace ρ = 1)
    {r : ℝ} (hr : 0 < r)
    (hFinite : ∀ X Y : Matrix (Cfg d L) (Cfg d L) ℂ,
      ∃ C : ℝ, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ᶠ n : ℕ in atTop,
          ‖mpvConnectedCorrelator A (L + t + L + n) 0 (L + t) X Y‖ ≤ C * r ^ t)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ (Kraus.mapLM A)) (hlamOne : lam ≠ 1) :
    ‖lam‖ ≤ r := by
  apply norm_transfer_spectrum_le_of_limitCorrelator_bound hL hA hρtr hr ?_ hlam hlamOne
  intro X Y
  obtain ⟨C, t₀, hC⟩ := hFinite X Y
  refine ⟨C, max t₀ 1, fun t ht ↦ ?_⟩
  exact norm_limitCorrelator_le_of_eventually_mpvConnectedCorrelator_le
    hL0 hL hA hρ hρfix hρtr X Y (le_trans (le_max_right _ _) ht)
      (hC t (le_trans (le_max_left _ _) ht))

end MPSTensor
