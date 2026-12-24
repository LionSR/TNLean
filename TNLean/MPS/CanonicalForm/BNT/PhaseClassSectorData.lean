/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.CanonicalForm.BNT.Basic
public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
public import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
public import TNLean.MPS.Tensor.BondReindex
public import TNLean.MPS.Transfer.Spectrum.PrimitiveOverlap
public import TNLean.MPS.Transfer.Spectrum.GaugePhase
public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition

/-!
# Phase-class BNT sector data

This file builds a sector decomposition by quotienting a family of blocks by phase equivalence of
their matrix product vectors, and proves that the decomposition has the same vectors as the direct
sum of the blocks at every positive length.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*}

/-- The concrete sector decomposition obtained from representatives of MPV phase classes. -/
noncomputable def collapsedBntSectorDecomp
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) : SectorDecomposition α :=
  let classes := mpvPhaseClassData blocks
  let ζFn : (j : Fin classes.g) → Fin (classes.copies j) → ℂ :=
    fun j q => (classes.enum_phase j q).choose
  let hζ_ne : ∀ j q, ζFn j q ≠ 0 :=
    fun j q => (classes.enum_phase j q).choose_spec.1
  let sectors : SectorWeightData classes.g := {
    copies := classes.copies
    copies_pos := classes.copies_pos
    weight := fun j q => ζFn j q * μ (classes.enum j q)
    weight_ne_zero := fun j q => mul_ne_zero (hζ_ne j q) (hμne (classes.enum j q))
  }
  {
    basisCount := classes.g
    basisDim := fun j => dim (classes.repr j)
    basis := fun j => blocks (classes.repr j)
    sectors := sectors
  }

/-- The total tensor of `collapsedBntSectorDecomp` has the same MPV at every positive
length as the original `toTensorFromBlocks μ blocks`.

Source: CPSV16, Proposition `prop:char-BNT`, lines 1135–1148. -/
theorem collapsedBntSectorDecomp_sameMPV₂Pos
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) :
    SameMPV₂Pos (collapsedBntSectorDecomp μ blocks hμne).toTensor
      (toTensorFromBlocks (μ := μ) blocks) := by
  classical
  let classes := mpvPhaseClassData blocks
  let ζFn : (j : Fin classes.g) → Fin (classes.copies j) → ℂ :=
    fun j q => (classes.enum_phase j q).choose
  have hζ_mpv : ∀ j q (N : ℕ), 0 < N → ∀ σ : Fin N → α,
      mpv (blocks (classes.enum j q)) σ = (ζFn j q) ^ N * mpv (blocks (classes.repr j)) σ :=
    fun j q N hN σ => (classes.enum_phase j q).choose_spec.2 N hN σ
  let P := collapsedBntSectorDecomp μ blocks hμne
  intro N hN σ
  calc mpv P.toTensor σ
      = ∑ j : Fin P.basisCount,
          ∑ q : Fin (P.copies j), (P.weight j q) ^ N * mpv (P.basis j) σ :=
          P.mpv_toTensor_eq_sum_sectors σ
    _ = ∑ j : Fin classes.g,
          ∑ q : Fin (classes.copies j),
            (ζFn j q * μ (classes.enum j q)) ^ N *
              mpv (blocks (classes.repr j)) σ := by
            rfl
    _ = ∑ j : Fin classes.g,
          ∑ q : Fin (classes.copies j),
            (μ (classes.enum j q)) ^ N * mpv (blocks (classes.enum j q)) σ := by
            refine Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun q _ => ?_))
            rw [mul_pow, hζ_mpv j q N hN σ]
            ring
    _ = ∑ k : Fin r, (μ k) ^ N * mpv (blocks k) σ :=
          classes.regroup (fun k => (μ k) ^ N * mpv (blocks k) σ)
    _ = mpv (toTensorFromBlocks (μ := μ) blocks) σ := by
            symm
            simpa [smul_eq_mul] using mpv_toTensorFromBlocks_eq_sum μ blocks σ

end MPSTensor
