/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import QICLean.ManyBody.Hamiltonian.NegativeFrequency
public import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Normalized correlations depend only on the periodic MPS rays

Equality of the actual positive-length periodic lines preserves every
normalized expectation and connected window correlator. Mathlib's
singleton-span criterion gives a unit scalar, including when both vectors
vanish. There is no chosen normalization or tensor gauge.

Source: SPC11, arXiv:1010.3732, Section II.F, lines 929–953, where physical
states are rays and the minimal tensor representative may change.

It also contains the periodic-line limit lemma `MPSTensor.mpv_span_eq_of_tendsto`.
-/

@[expose] public section

open MPTensor

open scoped InnerProductSpace

namespace MPSTensor

/-- The window-correlator normalization is the squared-norm expectation
of the actual unnormalized periodic vector. Source: arXiv:2307.01696,
Supplemental Material, Lemma 2; SPC11 Section II.F. -/
theorem mpvExpectation_eq_inner_div_norm_sq
    {d D : ℕ} (A : MPSTensor d D) (N : ℕ) (O : MPOTensor.ChainOperator d N) :
    mpvExpectation A N O =
      ⟪mpvState A N, Matrix.toEuclideanCLM (𝕜 := ℂ) O (mpvState A N)⟫_ℂ /
        ((‖mpvState A N‖ ^ 2 : ℝ) : ℂ) := by
  rw [mpvExpectation_eq_div, inner_self_eq_norm_sq_to_K]
  rw [Complex.ofReal_pow]
  rfl

/-- Every normalized finite expectation is invariant under equality of
the actual positive-length MPS rays. Source: SPC11, arXiv:1010.3732,
Section II.F, lines 929–953. -/
theorem SamePositiveMpvRay.mpvExpectation_eq
    {d D E N : ℕ} {A : MPSTensor d D} {B : MPSTensor d E}
    (hRay : SamePositiveMpvRay A B) (hN : 0 < N) (O : MPOTensor.ChainOperator d N) :
    mpvExpectation A N O = mpvExpectation B N O := by
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.mp (hRay N hN)
  change (c : ℂ) • (mpv A : Cfg d N → ℂ) = mpv B at hc
  have hstate : mpvState B N = (c : ℂ) • mpvState A N := by
    unfold mpvState
    rw [← map_smul]
    exact congrArg (EuclideanSpace.equiv (ι := Cfg d N) (𝕜 := ℂ)).symm hc.symm
  rw [mpvExpectation_eq_inner_div_norm_sq,
    mpvExpectation_eq_inner_div_norm_sq, hstate,
    Matrix.inner_toEuclideanCLM_div_norm_sq_smul _ _ c.ne_zero]

/-- Connected window correlations are invariant under equality of the
actual periodic rays. No injectivity, canonical gauge or nonzero-vector
condition is needed for this algebraic identity.
Source: SPC11, arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem SamePositiveMpvRay.mpvConnectedCorrelator_eq
    {d D E N L : ℕ} {A : MPSTensor d D} {B : MPSTensor d E}
    (hRay : SamePositiveMpvRay A B) (hN : 0 < N) (a b : ℕ)
    (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (ha : a + L ≤ N) (hb : b + L ≤ N) :
    mpvConnectedCorrelator A N a b X Y ha hb = mpvConnectedCorrelator B N a b X Y ha hb := by
  simp only [mpvConnectedCorrelator, hRay.mpvExpectation_eq hN]

end MPSTensor

section MpvRayLimit

/-!
## Periodic ground-state lines under tensor limits

Equality of two nonzero limiting periodic lines follows from eventual line
equality along a convergent family. The proof passes the vanishing two by two
coordinate minors to the limit and uses a nonzero coordinate to recover the
scalar of proportionality. No choice of proportionality scalars is needed
along the family. Nonvanishing of both limiting vectors is essential.

This is an auxiliary limit result for the exact MPS families of
arXiv:1010.3732, Section II.F.2 and Appendix C, lines 2653–2717.
-/

open scoped Topology
open Filter

private theorem span_singleton_eq_of_tendsto
    {X I : Type*} {l : Filter X} [NeBot l]
    (a b : X → I → ℂ) (v w : I → ℂ)
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 w))
    (hspan : ∀ᶠ x in l, Submodule.span ℂ {a x} = Submodule.span ℂ {b x})
    (hv : v ≠ 0) (hw : w ≠ 0) :
    Submodule.span ℂ {v} = Submodule.span ℂ {w} := by
  classical
  have hcross : ∀ i j, v i * w j = w i * v j := by
    intro i j
    have hevent : ∀ᶠ x in l, a x i * b x j = b x i * a x j := by
      filter_upwards [hspan] with x hx
      have hm : b x ∈ Submodule.span ℂ {a x} := by
        rw [hx]
        exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      rw [← hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_pi_nhds.mp ha i).mul (tendsto_pi_nhds.mp hb j))
      ((tendsto_pi_nhds.mp hb i).mul (tendsto_pi_nhds.mp ha j)) hevent
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let c : ℂ := w i / v i
  have hcw : c • v = w := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, c]
    apply (div_mul_eq_mul_div ..).trans
    exact (div_eq_iff hi).mpr (by simpa only [mul_comm] using (hcross i j).symm)
  have hc : c ≠ 0 := by
    intro h
    apply hw
    rw [← hcw, h, zero_smul]
  rw [← hcw, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

/-- Nonzero limiting periodic vectors retain equality of their lines. The
nonvanishing requirement excludes collapse of a line to the zero vector. -/
theorem MPSTensor.mpv_span_eq_of_tendsto
    {X : Type*} {l : Filter X} [NeBot l] {α : Type*} [Finite α] {D E N : ℕ}
    (A : X → MPTensor α (Fin D)) (B : X → MPTensor α (Fin E))
    (a : MPTensor α (Fin D)) (b : MPTensor α (Fin E))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hRay : ∀ᶠ x in l, Submodule.span ℂ {(mpv (A x) : (Fin N → α) → ℂ)} =
      Submodule.span ℂ {(mpv (B x) : (Fin N → α) → ℂ)})
    (ha : (mpv a : (Fin N → α) → ℂ) ≠ 0)
    (hb : (mpv b : (Fin N → α) → ℂ) ≠ 0) :
    Submodule.span ℂ {(mpv a : (Fin N → α) → ℂ)} =
      Submodule.span ℂ {(mpv b : (Fin N → α) → ℂ)} := by
  apply span_singleton_eq_of_tendsto _ _ _ _ ?_ ?_ hRay ha hb
  · apply tendsto_pi_nhds.mpr
    intro σ
    have h := (continuous_evalWord_family (D := D) id continuous_id (List.ofFn σ)).matrix_trace
    exact (h.tendsto a).comp hA
  · apply tendsto_pi_nhds.mpr
    intro σ
    have h := (continuous_evalWord_family (D := E) id continuous_id (List.ofFn σ)).matrix_trace
    exact (h.tendsto b).comp hB

end MpvRayLimit
