/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
public import QICLean.Spectral.Eigenvalue.KyFanNorm
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Normalized sequential spectral truncation

Uniform Schmidt-tail bounds give an actual normalized matrix product
approximation by the ordered product of leading regional spectral
projections. The proof uses the general sequential truncation estimate
and the elementary normalization inequality; it invokes no area-law
or matrix product approximation existence theorem.

This is the final assembly in AKLV, arXiv:1301.1162v1, lines 1503--1517,
using the general sequential truncation argument.
-/

@[expose] public section

section SequentialApproximation

open Matrix
open scoped BigOperators InnerProductSpace
open ManyBody (interval)

namespace TNLean.MPS.AreaLaw

/-- The actual ordered product of leading regional spectral projections. -/
noncomputable def aklvSpectralTruncation {L q : ℕ}
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (D : ℕ) :
    EuclideanSpace ℂ (Fin L → Fin q) :=
  sequentialTruncation (fun k ↦ (ManyBody.regionState_isHermitian
    (X := fun _ ↦ Fin q) (interval L 0 k) Ω).leadingEigenprojection D) (L - 1) Ω

/-- The normalization of the actual ordered spectral truncation. -/
noncomputable def aklvNormalizedSpectralTruncation {L q : ℕ}
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (D : ℕ) :
    EuclideanSpace ℂ (Fin L → Fin q) :=
  (‖aklvSpectralTruncation Ω D‖ : ℂ)⁻¹ • aklvSpectralTruncation Ω D

/-- Uniform discarded mass at the internal cuts bounds the error of the
actual normalized ordered spectral truncation. Empty and one-site chains
are included. -/
theorem aklvNormalizedSpectralTruncation_spec {L q D : ℕ}
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (htail : ∀ k ∈ Finset.Ico 1 L,
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) Ω).kyFanNorm D ≤ epsilon ^ 2 / (16 * ((L : ℝ) + 1))) :
    aklvSpectralTruncation Ω D ≠ 0 ∧
      ‖aklvNormalizedSpectralTruncation Ω D‖ = 1 ∧
      IsOpenMPS L q D (fun x ↦ aklvNormalizedSpectralTruncation Ω D x) ∧
      ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ≤ epsilon := by
  classical
  have hcard : ((Finset.Ico 1 L).card : ℝ) ≤ (L : ℝ) + 1 := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : L - 1 ≤ L + 1)
  have hsum : (∑ k ∈ Finset.Ico 1 L,
      (1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) Ω).kyFanNorm D)) ≤ epsilon ^ 2 / 16 := by
    calc
      _ ≤ (Finset.Ico 1 L).card • (epsilon ^ 2 / (16 * ((L : ℝ) + 1))) :=
        Finset.sum_le_card_nsmul _ _ _ htail
      _ ≤ ((L : ℝ) + 1) * (epsilon ^ 2 / (16 * ((L : ℝ) + 1))) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = epsilon ^ 2 / 16 := by field_simp
  obtain ⟨hpos, hunit, hrank, _, herr⟩ :=
    normalized_sequentialTruncation_of_prefix_mass Ω hΩ (fun _ ↦ D) (epsilon ^ 2 / 2)
      (by positivity)
      (by linarith only [hepsilon1, mul_nonneg hepsilon.le (sub_nonneg.mpr hepsilon1)])
      (by linarith only [hsum])
  refine ⟨norm_pos_iff.mp hpos, hunit, ?_, ?_⟩
  · exact isOpenMPS_of_internal_cutMatrix_rank_le
      (aklvNormalizedSpectralTruncation Ω D) hrank
  · change ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ^ 2 ≤ (epsilon ^ 2 / 2) / 2 at herr
    apply (sq_le_sq₀ (norm_nonneg _) hepsilon.le).mp
    linarith only [herr, sq_nonneg epsilon]

end TNLean.MPS.AreaLaw

end SequentialApproximation

section CutApproximationTail

/-!
## Schmidt tails from actual cut approximants

A unit vector within squared distance `rho` of a unit chain vector and of
cut rank at most `D` bounds the discarded mass beyond `D` by `rho`.
This is the variational passage used after the physical AKLV construction,
arXiv:1301.1162v1, lines 1503--1517. It uses only the bipartite overlap
inequality, and assumes no area law.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder
open ManyBody (cutMatrix interval)

namespace TNLean.MPS.AreaLaw

/-- The discarded mass at a cut is bounded by the squared distance to a
unit vector of bounded rank at that cut. -/
theorem one_sub_kyFanNorm_le_of_unit_cut_rank_approximation {L q D k : ℕ}
    (Ω y : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1) (hy : ‖y‖ = 1)
    {rho : ℝ} (herror : ‖y - Ω‖ ^ 2 ≤ rho)
    (hrank : (cutMatrix (interval L 0 k) y).rank ≤ D) :
    1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 k) Ω).kyFanNorm D ≤ rho := by
  classical
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 k))
  let H := (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
    (interval L 0 k) Ω)
  have hoverlap : 1 - rho ≤ ‖⟪Ω, y⟫_ℂ‖ ^ 2 := by
    have hdist := norm_sub_sq (𝕜 := ℂ) y Ω
    rw [hy, hΩ] at hdist
    have hre : (⟪y, Ω⟫_ℂ).re ≤ ‖⟪y, Ω⟫_ℂ‖ := Complex.re_le_norm _
    rw [norm_inner_symm] at hre
    change ‖y - Ω‖ ^ 2 = 1 ^ 2 - 2 * (⟪y, Ω⟫_ℂ).re + 1 ^ 2 at hdist
    linarith [sq_nonneg (‖⟪Ω, y⟫_ℂ‖ - 1)]
  by_cases hD : D < Fintype.card (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k))
  · have h := Matrix.normSq_inner_le_kyFanNorm_mul_normSq (U Ω) (U y) hD hrank
    rw [U.inner_map_map, U.norm_map, hy, one_pow, mul_one] at h
    have heq : H.kyFanNorm D =
        (posSemidef_self_mul_conjTranspose
          (cutMatrix (interval L 0 k) Ω)).isHermitian.kyFanNorm D := by
      congr 1
    change ‖⟪Ω, y⟫_ℂ‖ ^ 2 ≤
      (posSemidef_self_mul_conjTranspose
        (cutMatrix (interval L 0 k) Ω)).isHermitian.kyFanNorm D at h
    rw [← heq] at h
    linarith
  · have htrace : (ManyBody.regionState (X := fun _ ↦ Fin q)
        Ω (interval L 0 k)).trace.re = 1 := by
      rw [ManyBody.trace_regionState_eq_one hΩ, Complex.one_re]
    have hmass := (ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q)
      (interval L 0 k) Ω).kyFanNorm_mono (Nat.le_of_not_gt hD)
    rw [Matrix.IsHermitian.kyFanNorm_card_eq_trace_re, htrace] at hmass
    have hrho : 0 ≤ rho := (sq_nonneg _).trans herror
    linarith

end TNLean.MPS.AreaLaw

end CutApproximationTail
