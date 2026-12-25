/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.Periodic.Overlap.SelfOverlapNonrep
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Kraus.MixedMap.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Blocks of different periodic tensors stay different after blocking

If two irreducible blocks of spectral radius one are not repeated, then no block of the first,
blocked over `p` sites, is repeated with a block of the second.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 917--950.
-/

public section

open MPTensor

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- The mixed transfer map of two blocks that are not repeated has no eigenvalue of modulus one or
more, once both blocks are trace preserving. -/
private theorem norm_lt_one_of_hasEigenvalue_mixedMapLM {D₁ D₂ m n : ℕ} {A : MPTensor α (Fin D₁)}
    {B : MPTensor α (Fin D₂)} (hA : IsPeriodic m A) (hB : IsPeriodic n B)
    (h : ¬ HetRepeatedBlocks A B) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Kraus.mixedMapLM A B) z) : ‖z‖ < 1 := by
  have : NeZero D₁ := ⟨hA.isSpectrallyPeriodic.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.isSpectrallyPeriodic.bondDim_ne_zero⟩
  refine mixedMap_eigenvalue_norm_lt_one_of_spectralRadius_lt_one A B
    (mixedMapSpectralRadius_lt_one_of_inequivalent_of_irreducible_TP A B hA.irreducible
      hB.irreducible hA.leftCanonical hB.leftCanonical fun hD hAB ↦ h ?_) hz
  subst hD
  obtain ⟨X, ζ, hζ, hX⟩ := hAB
  exact ⟨rfl, .of_norm_eq_one X (gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible
    hA.leftCanonical hB.leftCanonical hB.irreducible hζ hX) hX⟩

/-- An eigenvalue of the mixed transfer map of two blocks of `A` and `B`, blocked over `p` sites, is
the `p`-th power of one for `A` and `B`, hence of modulus less than one. -/
private theorem norm_lt_one_of_hasEigenvalue_mixedMapLM_block {D₁ D₂ m n p r s : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (hA : IsSpectrallyPeriodic m A)
    (hB : IsSpectrallyPeriodic n B) (h : ¬ HetRepeatedBlocks A B) (hp : 0 < p)
    {dimC : Fin r → ℕ} {C : (u : Fin r) → MPTensor (Fin p → α) (Fin (dimC u))}
    {dimD : Fin s → ℕ} {D : (v : Fin s) → MPTensor (Fin p → α) (Fin (dimD v))}
    (hC : SameMPV (Kraus.block A p) (toTensorFromBlocks (μ := fun _ ↦ 1) C))
    (hD : SameMPV (Kraus.block B p) (toTensorFromBlocks (μ := fun _ ↦ 1) D))
    (u : Fin r) (v : Fin s) {z : ℂ} (hz0 : z ≠ 0)
    (hz : Module.End.HasEigenvalue (Kraus.mixedMapLM (C u) (D v)) z) : ‖z‖ < 1 := by
  obtain ⟨σ, -, -, hGA, hA'⟩ := hA.exists_isPeriodic_tpGauge
  obtain ⟨τ, -, -, hGB, hB'⟩ := hB.exists_isPeriodic_tpGauge
  have hC' := fun N x ↦ ((hGA.block p).symm.sameMPV N x).trans (hC N x)
  have hD' := fun N x ↦ ((hGB.block p).symm.sameMPV N x).trans (hD N x)
  have hF : Kraus.mixedMapLM (Kraus.block (Kraus.tpGauge A σ) p)
        (Kraus.block (Kraus.tpGauge B τ) p) =
      Kraus.mixedMapLM (Kraus.tpGauge A σ) (Kraus.tpGauge B τ) ^ p := by
    refine LinearMap.ext fun X ↦ ?_
    rw [Kraus.mixedMapLM_pow_apply, Kraus.mixedMapLM_apply]
    rfl
  have hroot : Module.End.HasEigenvalue
      (Kraus.mixedMapLM (Kraus.tpGauge A σ) (Kraus.tpGauge B τ) ^ p) z := by
    rw [← hF, Module.End.hasEigenvalue_iff_isRoot_charpoly, ← Polynomial.rootMultiplicity_pos
      (LinearMap.charpoly_monic _).ne_zero, ← LinearMap.finrank_maxGenEigenspace_eq,
      finrank_maxGenEigenspace_mixedMapLM_eq_sum hC' hD' hz0]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (u, v)))
    rwa [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.rootMultiplicity_pos
      (LinearMap.charpoly_monic _).ne_zero, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos _ hp] at hroot
  obtain ⟨w, hw, rfl⟩ := hroot
  rw [norm_pow]
  refine pow_lt_one₀ (norm_nonneg w) (norm_lt_one_of_hasEigenvalue_mixedMapLM hA' hB'
    (fun h' ↦ h ?_) (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hw)) hp.ne'
  exact (hGA.toHetRepeatedBlocks.trans h').trans hGB.symm.toHetRepeatedBlocks

/-- **Blocks of non-repeated tensors stay non-repeated.** Let `A` and `B` be irreducible blocks of
spectral radius one that are not repeated, and let the tensors blocked over `p > 0` sites have the
matrix product vectors of the direct sums of the `C u` and of the `D v`, whose transfer maps have
the eigenvalue one. Then no `C u` is related to a `D v` by a similarity and a scalar.

Such a relation would give the mixed transfer map of `C u` and `D v` an eigenvalue `ζ`, and that of
the exchanged pair the eigenvalue `ζ⁻¹`. Both are `p`-th powers of eigenvalues of the mixed transfer
maps of `A` and `B`, which are of modulus less than one.

Source: arXiv:1708.00029, lines 917--950 for blocks of different periods, and lines 952--1118 for
equal periods. -/
theorem IsSpectrallyPeriodic.not_gaugePhaseEquiv_of_sameMPV_block {D₁ D₂ m n p r s : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (hA : IsSpectrallyPeriodic m A)
    (hB : IsSpectrallyPeriodic n B) (h : ¬ HetRepeatedBlocks A B) (hp : 0 < p)
    {dimC : Fin r → ℕ} {C : (u : Fin r) → MPTensor (Fin p → α) (Fin (dimC u))}
    {dimD : Fin s → ℕ} {D : (v : Fin s) → MPTensor (Fin p → α) (Fin (dimD v))}
    (hC1 : ∀ u, Module.End.HasEigenvalue (Kraus.mapLM (C u)) 1)
    (hD1 : ∀ v, Module.End.HasEigenvalue (Kraus.mapLM (D v)) 1)
    (hC : SameMPV (Kraus.block A p) (toTensorFromBlocks (μ := fun _ ↦ 1) C))
    (hD : SameMPV (Kraus.block B p) (toTensorFromBlocks (μ := fun _ ↦ 1) D))
    (u : Fin r) (v : Fin s) (hdim : dimC u = dimD v) :
    ¬ GaugePhaseEquiv (cast (congr_arg (fun k ↦ MPTensor (Fin p → α) (Fin k)) hdim) (C u))
      (D v) := by
  intro hCD
  obtain ⟨ζ, hζ, h1, h2⟩ :=
    exists_hasEigenvalue_mixedMapLM_of_gaugePhaseEquiv hdim hCD (hC1 u) (hD1 v)
  have a1 := norm_lt_one_of_hasEigenvalue_mixedMapLM_block hA hB h hp hC hD u v hζ h1
  have a2 := norm_lt_one_of_hasEigenvalue_mixedMapLM_block hB hA (fun h' ↦ h h'.symm) hp hD hC v u
    (inv_ne_zero hζ) h2
  rw [norm_inv] at a2
  exact (one_lt_inv₀ (norm_pos_iff.mpr hζ)).mpr a1 |>.not_gt a2

/-- **Blocks of different periods.** If the irreducible blocks `A` and `B` of spectral radius one
have different periods, then no block of `A`, blocked over `p > 0` sites, is related by a similarity
and a scalar to a block of `B`, blocked over the same number of sites.

Source: arXiv:1708.00029, lines 917--950, where one of the periods is one and `p` is a common
multiple of the periods. -/
theorem IsSpectrallyPeriodic.not_gaugePhaseEquiv_of_sameMPV_block_of_period_ne
    {D₁ D₂ m n p r s : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (hA : IsSpectrallyPeriodic m A)
    (hB : IsSpectrallyPeriodic n B) (hmn : m ≠ n) (hp : 0 < p)
    {dimC : Fin r → ℕ} {C : (u : Fin r) → MPTensor (Fin p → α) (Fin (dimC u))}
    {dimD : Fin s → ℕ} {D : (v : Fin s) → MPTensor (Fin p → α) (Fin (dimD v))}
    (hC1 : ∀ u, Module.End.HasEigenvalue (Kraus.mapLM (C u)) 1)
    (hD1 : ∀ v, Module.End.HasEigenvalue (Kraus.mapLM (D v)) 1)
    (hC : SameMPV (Kraus.block A p) (toTensorFromBlocks (μ := fun _ ↦ 1) C))
    (hD : SameMPV (Kraus.block B p) (toTensorFromBlocks (μ := fun _ ↦ 1) D))
    (u : Fin r) (v : Fin s) (hdim : dimC u = dimD v) :
    ¬ GaugePhaseEquiv (cast (congr_arg (fun k ↦ MPTensor (Fin p → α) (Fin k)) hdim) (C u))
      (D v) :=
  hA.not_gaugePhaseEquiv_of_sameMPV_block hB (fun h ↦ hmn (hA.period_eq_of_hetRepeatedBlocks hB h))
    hp hC1 hD1 hC hD u v hdim

end MPSTensor
