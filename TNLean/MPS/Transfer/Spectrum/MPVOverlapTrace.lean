/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.TransferMatrix.Basic
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Kraus.MixedMap.Basic
import QICLean.Spectral.Radius.PowerDecay
import TNLean.Algebra.TracePowers
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# MPV overlaps as traces of mixed transfer operators

This module proves the key identity (standard in the MPS literature) expressing the overlap
\[
  \sum_{\sigma : \mathrm{Fin}\,N \to \mathrm{Fin}\,d}
    \mathrm{mpv}(A,\sigma)\,\overline{\mathrm{mpv}(B,\sigma)}
\]
as the trace of the $N$-th power of the mixed transfer operator.

The operator trace is expanded in the standard matrix-unit basis, using
$(M E_{pq} N)_{pq}=M_{pp}N_{qq}$ to evaluate each summand.

## Rectangular overlaps for different bond dimensions

`trace_mixedMapLM_rect_pow_eq_mpvOverlap` is the rectangular analogue, where
`A : MPTensor α (Fin D₁)` and `B : MPTensor α (Fin D₂)` may have different bond dimensions and the
mixed transfer map acts on `Matrix (Fin D₁) (Fin D₂) ℂ`.

The same matrix-unit expansion applies to this rectangular matrix space.

## Rectangular MPV overlap decay from a spectral-radius gap

This lower-layer module converts a spectral-radius bound for a rectangular mixed
transfer map into decay of the corresponding MPV overlap.

## Asymptotic overlaps under periodic decompositions

If a periodic vector is eventually decomposed into a retained component and a
remainder whose norm tends to zero, the remainder contributes vanishing overlap
against any eventually bounded periodic family, so removing it preserves an
overlap modulus tending to one (arXiv:1010.3732, Appendix C, lines 2653–2717).
-/

@[expose] public section

open MPTensor

section

namespace MPSTensor

open scoped Matrix BigOperators

/-! ## Rectangular overlaps for different bond dimensions -/

section MainRect

/-- The operator trace of the rectangular mixed transfer operator power encodes the MPV overlap. -/
theorem trace_mixedMapLM_rect_pow_eq_mpvOverlap
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (N : ℕ) :
    (LinearMap.trace ℂ (Matrix (Fin D₁) (Fin D₂) ℂ)) ((Kraus.mixedMapLM A B) ^ N)
      = mpvOverlap (α := α) A B N := by
  classical
  -- Expand the operator trace as a sum over matrix units.
  rw [Matrix.linearMap_trace_eq_sum_apply_single (T := ((Kraus.mixedMapLM A B) ^ N))]
  -- Expand the iterated mixed transfer map on each matrix unit.
  simp only [Kraus.mixedMapLM_pow_apply (A := A) (B := B) (N := N)]
  -- Push the `(p,q)` entry inside the σ-sum, then use the matrix-unit identity
  -- `(M E_pq N)_{pq} = M_{pp} N_{qq}` on each summand.
  have h1 :
      (∑ p : Fin D₁, ∑ q : Fin D₂,
          (∑ σ : Fin N → α,
              Kraus.evalWord A (List.ofFn σ) * Matrix.single p q (1 : ℂ) *
                (Kraus.evalWord B (List.ofFn σ))ᴴ) p q)
        = ∑ p : Fin D₁, ∑ q : Fin D₂, ∑ σ : Fin N → α,
            Kraus.evalWord A (List.ofFn σ) p p * (Kraus.evalWord B (List.ofFn σ))ᴴ q q := by
    refine Fintype.sum_congr _ _ fun p => Fintype.sum_congr _ _ fun q => ?_
    simp only [Matrix.sum_apply, Matrix.entry_mul_single_mul]
  -- Reorder the triple sum so that σ is outermost.
  have hswap :
      (∑ p : Fin D₁, ∑ q : Fin D₂, ∑ σ : Fin N → α,
          Kraus.evalWord A (List.ofFn σ) p p * (Kraus.evalWord B (List.ofFn σ))ᴴ q q)
        = ∑ σ : Fin N → α, ∑ p : Fin D₁, ∑ q : Fin D₂,
            Kraus.evalWord A (List.ofFn σ) p p * (Kraus.evalWord B (List.ofFn σ))ᴴ q q := by
    simpa using
      (Finset.sum_comm_cycle
        (s := (Finset.univ : Finset (Fin D₁)))
        (t := (Finset.univ : Finset (Fin D₂)))
        (u := (Finset.univ : Finset (Fin N → α)))
        (f := fun p q σ =>
          Kraus.evalWord A (List.ofFn σ) p p * (Kraus.evalWord B (List.ofFn σ))ᴴ q q))
  -- Apply the helper equalities.
  rw [h1, hswap]
  -- Unfold `mpvOverlap`/`mpv`/`coeff` so both sides are sums over σ.
  simp only [mpvOverlap, MPTensor.mpv, MPTensor.coeff]
  -- Now compute the inner double sum termwise in σ.
  refine Fintype.sum_congr _ _ (fun σ => ?_)
  calc
    (∑ p : Fin D₁, ∑ q : Fin D₂,
        Kraus.evalWord A (List.ofFn σ) p p * (Kraus.evalWord B (List.ofFn σ))ᴴ q q)
        = (∑ p : Fin D₁, Kraus.evalWord A (List.ofFn σ) p p) *
            (∑ q : Fin D₂, (Kraus.evalWord B (List.ofFn σ))ᴴ q q) := by
            simpa using
              (Fintype.sum_mul_sum
                (f := fun p : Fin D₁ => Kraus.evalWord A (List.ofFn σ) p p)
                (g := fun q : Fin D₂ => (Kraus.evalWord B (List.ofFn σ))ᴴ q q)).symm
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ)) *
          star (Matrix.trace (Kraus.evalWord B (List.ofFn σ))) := by
            simp [Matrix.trace]

end MainRect

section Main

/-- The operator trace of the mixed transfer operator power encodes the MPV overlap.

This is the identity
$$\mathrm{Tr}(F_{AB}^N) = \sum_{\sigma} \mathrm{mpv}(A,\sigma)\,\overline{\mathrm{mpv}(B,\sigma)}.$$

This is the square case \(D_1 = D_2 = D\) of `trace_mixedMapLM_rect_pow_eq_mpvOverlap`.
-/
theorem trace_mixedMapLM_pow_eq_mpvOverlap {α : Type*} [Fintype α] {D : ℕ}
    (A B : MPTensor α (Fin D)) (N : ℕ) :
    (LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)) ((Kraus.mixedMapLM A B) ^ N)
      = mpvOverlap (α := α) A B N :=
  trace_mixedMapLM_rect_pow_eq_mpvOverlap A B N

end Main

/-- The matrix trace of a power of the mixed transfer matrix is the MPV overlap. -/
theorem trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap
    {α : Type*} [Fintype α] {D : ℕ} (A B : MPTensor α (Fin D)) (N : ℕ) :
    Matrix.trace (transferMatrix (Kraus.mixedMapLM A B) ^ N) =
      mpvOverlap (α := α) A B N := by
  rw [← transferMatrix_pow, trace_transferMatrix_eq_linearMap_trace]
  exact trace_mixedMapLM_pow_eq_mpvOverlap A B N

/-- The matrix trace of a power of an MPS transfer matrix is its self-overlap. -/
theorem trace_transferMatrix_transferMap_pow_eq_mpvOverlap
    {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) (N : ℕ) :
    Matrix.trace (transferMatrix (Kraus.mapLM A) ^ N) =
      mpvOverlap (α := α) A A N := by
  rw [← Kraus.mixedMapLM_self]
  exact trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap A A N

end MPSTensor

end

section

namespace MPSTensor

open scoped Matrix BigOperators ComplexOrder NNReal ENNReal Matrix.Norms.Operator Kraus
open Matrix Filter

attribute [local instance]
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toSeminormedRing
  ContinuousLinearMap.toNormedAlgebra

/-! ## Rectangular overlaps for different bond dimensions -/

section TraceDecay

variable {α : Type*} [Fintype α] {D₁ D₂ : ℕ}

local notation "V" => Matrix (Fin D₁) (Fin D₂) ℂ

/-- **Overlaps decay at the rate of the mixed transfer spectrum.** If every eigenvalue of the
mixed transfer map `E_{XY} = ∑ᵢ Xⁱ ⊗ conj Yⁱ` has modulus at most `q`, then
`|⟨φ_N(X)|φ_N(Y)⟩| ≤ D₁ D₂ qᴺ` for every `N`. The overlap is the trace of `E_{XY}ᴺ`, a power sum of
eigenvalues, so Jordan blocks contribute no polynomial factor.

arXiv:2307.01696, Supplemental Material, proof of Lemma 1'(ii), eq. (S14):
`|⟨v_j|v_{j'}⟩| = O(e^{-N/ξ_{jj'}})` with `ξ_{jj'} = -1/ln τ_max`; take `q = τ_max`. -/
theorem norm_mpvOverlap_le_pow (X : MPTensor α (Fin D₁)) (Y : MPTensor α (Fin D₂))
    {q : ℝ} (hq : ∀ μ, Module.End.HasEigenvalue (Kraus.mixedMapLM X Y) μ → ‖μ‖ ≤ q) (N : ℕ) :
    ‖mpvOverlap X Y N‖ ≤ (D₁ * D₂ : ℕ) * q ^ N := by
  have h := LinearMap.norm_trace_pow_le_of_spectrum_norm_le (Kraus.mixedMapLM X Y)
    (fun z hz => hq z (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz)) N
  rwa [trace_mixedMapLM_rect_pow_eq_mpvOverlap, Module.finrank_matrix, Module.finrank_self,
    mul_one, Fintype.card_fin, Fintype.card_fin] at h

/-- If the rectangular mixed transfer map has spectral radius `< 1`, then `mpvOverlap → 0`. -/
theorem mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSpect :
      spectralRadius ℂ
          ((Module.End.toContinuousLinearMap V)
            (Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B)) < 1) :
    Tendsto (fun N => mpvOverlap (α := α) A B N) atTop (nhds (0 : ℂ)) := by
  classical
  let Φ : (V →ₗ[ℂ] V) ≃ₐ[ℂ] (V →L[ℂ] V) := Module.End.toContinuousLinearMap V
  let F' : V →L[ℂ] V := Φ (Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B)
  let : NormedAddCommGroup (V →L[ℂ] V) := ContinuousLinearMap.toNormedAddCommGroup
  let : SeminormedRing (V →L[ℂ] V) := ContinuousLinearMap.toSeminormedRing
  let : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
  let : NormedSpace ℂ (V →L[ℂ] V) := ContinuousLinearMap.toNormedSpace
  let : NormedAlgebra ℂ (V →L[ℂ] V) := ContinuousLinearMap.toNormedAlgebra
  have : FiniteDimensional ℂ (V →L[ℂ] V) := Φ.toLinearEquiv.finiteDimensional
  have hComplete : CompleteSpace (V →L[ℂ] V) := FiniteDimensional.completeSpace ℂ (V →L[ℂ] V)
  let : CompleteSpace (V →L[ℂ] V) := hComplete
  have hSpectF : spectralRadius ℂ F' < 1 := by
    change spectralRadius ℂ
      (((Module.End.toContinuousLinearMap V)
        (Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B)) : V →L[ℂ] V) < 1
    simpa only [] using hSpect
  have hpow0 : Tendsto (fun n => F' ^ n) atTop (nhds 0) :=
    @_root_.pow_tendsto_zero_of_spectralRadius_lt_one (V →L[ℂ] V)
      (ContinuousLinearMap.toNormedRing : NormedRing (V →L[ℂ] V)) hComplete
      (ContinuousLinearMap.toNormedAlgebra : NormedAlgebra ℂ (V →L[ℂ] V)) F' hSpectF
  have htr0 :
      Tendsto (fun n => LinearMap.trace ℂ V ((F' ^ n : V →L[ℂ] V) : V →ₗ[ℂ] V))
        atTop (nhds (0 : ℂ)) :=
    ContinuousLinearMap.tendsto_trace_pow_of_tendsto_zero F' hpow0
  -- Identify `trace(F'^n)` with `trace((Kraus.mixedMapLM A B)^n)`.
  have htr0' :
      Tendsto
        (fun n => LinearMap.trace ℂ V
          ((Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B) ^ n))
        atTop (nhds (0 : ℂ)) := by
    refine Tendsto.congr (fun n => ?_) htr0
    -- `Φ` preserves powers; `((Φ M : V →L[ℂ] V) : V →ₗ[ℂ] V) = M` by definition.
    have hpow : (F' ^ n) =
        Φ ((Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B) ^ n) :=
      (map_pow Φ (Kraus.mixedMapLM A B) n).symm
    -- Pass to underlying linear maps.
    have hlin :
        ((F' ^ n : V →L[ℂ] V) : V →ₗ[ℂ] V) =
          (Kraus.mixedMapLM (ι := α) (D₁ := D₁) (D₂ := D₂) A B) ^ n :=
      (congrArg (fun F : V →L[ℂ] V => (F : V →ₗ[ℂ] V)) hpow).trans rfl
    exact congrArg (fun F : V →ₗ[ℂ] V => LinearMap.trace ℂ V F) hlin
  -- Convert trace to overlap using `trace_mixedMapLM_rect_pow_eq_mpvOverlap`.
  simpa [trace_mixedMapLM_rect_pow_eq_mpvOverlap (A := A) (B := B)] using htr0'

end TraceDecay

end MPSTensor

end

section AsymptoticDecomposition

open scoped Topology InnerProductSpace
open Filter

namespace MPSTensor

private theorem norm_mpvOverlap_sub_le_of_decomposition
    {α : Type*} [Fintype α] {D E F K : ℕ} (A : MPTensor α (Fin D)) (B : MPTensor α (Fin E))
    (C : MPTensor α (Fin F)) (R : MPTensor α (Fin K)) (N : ℕ)
    (hdecomp : ∀ σ : Fin N → α, mpv B σ = mpv C σ + mpv R σ) :
    ‖mpvOverlap A B N - mpvOverlap A C N‖ ≤
      ‖mpvState A N‖ * ‖mpvState R N‖ := by
  rw [mpvOverlap_eq_star_mpvInner, mpvOverlap_eq_star_mpvInner]
  have hstate : mpvState B N = mpvState C N + mpvState R N := by
    apply PiLp.ext
    exact fun σ => by simpa only [PiLp.add_apply, mpvState_apply] using hdecomp σ
  simp only [mpvInner, hstate, inner_add_right, star_add, add_sub_cancel_left, norm_star]
  exact norm_inner_le_norm _ _

/-- A periodic remainder whose norm tends to zero does not contribute to the
limiting overlap with an eventually bounded periodic state. This is an
auxiliary asymptotic statement for arXiv:1010.3732, Appendix C, lines 2653–2717;
no exact equality of the supported periodic rays is assumed. -/
theorem mpvOverlap_sub_tendsto_zero_of_eventual_decomposition
    {α : Type*} [Fintype α] {D E F K : ℕ} (A : MPTensor α (Fin D)) (B : MPTensor α (Fin E))
    (C : MPTensor α (Fin F)) (R : MPTensor α (Fin K)) (M : ℝ)
    (hA : ∀ᶠ N in atTop, ‖mpvState A N‖ ≤ M)
    (hdecomp : ∀ᶠ N in atTop, ∀ σ : Fin N → α,
      mpv B σ = mpv C σ + mpv R σ)
    (hR : Tendsto (fun N => ‖mpvState R N‖) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun N => mpvOverlap A B N - mpvOverlap A C N)
      atTop (𝓝 (0 : ℂ)) := by
  apply squeeze_zero_norm' (a := fun N => M * ‖mpvState R N‖)
  · filter_upwards [hA, hdecomp] with N hAN hN
    exact (norm_mpvOverlap_sub_le_of_decomposition A B C R N hN).trans
      (mul_le_mul_of_nonneg_right hAN (norm_nonneg _))
  · simpa only [mul_zero] using hR.const_mul M

/-- Removing a norm-vanishing periodic remainder preserves an overlap modulus
that tends to one. This is an auxiliary asymptotic statement for
arXiv:1010.3732, Appendix C, lines 2653–2717. It asserts asymptotic overlap
preservation after compression. -/
theorem mpvOverlap_norm_tendsto_one_of_eventual_decomposition
    {α : Type*} [Fintype α] {D E F K : ℕ} (A : MPTensor α (Fin D)) (B : MPTensor α (Fin E))
    (C : MPTensor α (Fin F)) (R : MPTensor α (Fin K)) (M : ℝ)
    (hA : ∀ᶠ N in atTop, ‖mpvState A N‖ ≤ M)
    (hdecomp : ∀ᶠ N in atTop, ∀ σ : Fin N → α,
      mpv B σ = mpv C σ + mpv R σ)
    (hR : Tendsto (fun N => ‖mpvState R N‖) atTop (𝓝 (0 : ℝ)))
    (hOverlap : Tendsto (fun N => ‖mpvOverlap A B N‖) atTop (𝓝 (1 : ℝ))) :
    Tendsto (fun N => ‖mpvOverlap A C N‖) atTop (𝓝 (1 : ℝ)) := by
  apply hOverlap.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun N => dist_norm_norm_le (mpvOverlap A B N) (mpvOverlap A C N))
  simpa only [norm_zero] using
    (mpvOverlap_sub_tendsto_zero_of_eventual_decomposition A B C R M hA hdecomp hR).norm

end MPSTensor

end AsymptoticDecomposition
