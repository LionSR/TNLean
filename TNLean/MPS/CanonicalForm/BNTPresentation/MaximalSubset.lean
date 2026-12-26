/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
public import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# A maximal set of inequivalent blocks is a basis of normal tensors

arXiv:2011.12127, line 1860, constructs a basis of normal tensors from the blocks of a canonical
form: compute the largest eigenvalue `λ_{jk}` of the mixed transfer operator
`X ↦ ∑ i, A_j^i X (A_k^i)†` and choose a maximal subset with `|λ_{jk}| < 1` for all pairs.

* `MPTensor.IsNormalTensor.mixedMapSpectralRadius_lt_one_iff`: for normal tensors, `|λ_{jk}| < 1`
  exactly when they are not related by a gauge and a phase. No canonical gauge is assumed.
* `MPTensor.CanonicalFormData.isBasisOfNormalTensors_of_maximal`: the chosen blocks are a basis of
  normal tensors.
* `MPTensor.mixedMapLM_inv_mul`: if `A_k = ζ X A_j X⁻¹` with `|ζ| = 1`, a fixed point `ρ` of the
  transfer map of `A_k` gives the eigenvector `X⁻¹ ρ` of the mixed transfer operator, with
  eigenvalue `ζ⁻¹`.
-/

public section

open scoped Matrix TNOperatorSpace
open MPSTensor Filter

namespace MPTensor

variable {α : Type*} [Fintype α] {D D₁ D₂ : ℕ}

private theorem mixedMapSpectralRadius_lt_one_of_gauge [NeZero D₁] [NeZero D₂]
    {A A' : MPTensor α (Fin D₁)} {B B' : MPTensor α (Fin D₂)} (X : GL (Fin D₁) ℂ)
    (Y : GL (Fin D₂) ℂ)
    (hX : ∀ i, A' i = (X : Matrix (Fin D₁) (Fin D₁) ℂ) * A i *
      ((X⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))
    (hY : ∀ i, B' i = (Y : Matrix (Fin D₂) (Fin D₂) ℂ) * B i *
      ((Y⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ))
    (hlt : Kraus.mixedMapSpectralRadius A' B' < 1) : Kraus.mixedMapSpectralRadius A B < 1 := by
  refine spectralRadius_lt_one_of_eigenvalues_lt_one (Kraus.mixedMapLM A B) fun μ hμ ↦ ?_
  obtain ⟨M, hM⟩ := hμ.exists_hasEigenvector
  refine mixedMap_eigenvalue_norm_lt_one_of_spectralRadius_lt_one _ _ hlt
    (Module.End.hasEigenvalue_of_hasEigenvector
      (x := (X : Matrix _ _ ℂ) * M * (Y : Matrix _ _ ℂ)ᴴ) ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩)
  · have hYY : (Y : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ *
        (((Y⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ))ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    have hsum := hM.apply_eq_smul
    rw [Kraus.mixedMapLM_apply] at hsum ⊢
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc _ = (X : Matrix (Fin D₁) (Fin D₁) ℂ) * A i *
          (((X⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ) *
            (X : Matrix (Fin D₁) (Fin D₁) ℂ)) * M *
          ((Y : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ *
            ((Y⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ) * (B i)ᴴ *
          (Y : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ := by
          rw [hX, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul, hYY]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  · intro h0
    refine hM.2 ?_
    have h1 := congrArg (fun Z ↦ ((X⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ) * Z *
      ((Y⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ) h0
    rwa [Matrix.mul_assoc, Matrix.mul_assoc _ _ᴴ, ← Matrix.conjTranspose_mul, Units.inv_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul] at h1

/-- The mixed transfer map of two normal tensors has spectral radius less than one if and only if
the tensors are not related by a gauge and a scalar.
Source: arXiv:2011.12127, line 1860. -/
theorem IsNormalTensor.mixedMapSpectralRadius_lt_one_iff
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B) :
    Kraus.mixedMapSpectralRadius A B < 1 ↔ ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  constructor
  · rintro hlt rfl ⟨X, ζ, hζ, hrel⟩
    have hζ1 := norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hA hB rfl hrel
    have h0 := (mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one A B hlt).norm
    refine zero_ne_one (norm_zero (E := ℂ) ▸ tendsto_nhds_unique h0
      ((norm_one (α := ℂ) ▸ hA.selfOverlap_tendsto_one.norm).congr fun N ↦ ?_))
    rw [mpvOverlap_eq_star_pow_mul_self_of_mpv_eq_pow_mul
      (mpv_eq_pow_mul_of_cast_gaugePhase rfl hrel), norm_mul, norm_pow, norm_star, hζ1, one_pow,
      one_mul]
  · intro hNot
    obtain ⟨σA, _, _, hTPA, ⟨X, hX⟩, _, hIrrA⟩ := hA.exists_tpGauge
    obtain ⟨σB, _, _, hTPB, ⟨Y, hY⟩, _, hIrrB⟩ := hB.exists_tpGauge
    have hlt := mixedMapSpectralRadius_lt_one_of_inequivalent_of_irreducible_TP _ _ hIrrA hIrrB
      hTPA hTPB fun hdim h ↦ hNot hdim <| by
        subst hdim
        exact ((GaugeEquiv.toGaugePhaseEquiv ⟨X, hX⟩).trans h).trans
          (GaugeEquiv.toGaugePhaseEquiv ⟨Y, hY⟩).symm
    exact mixedMapSpectralRadius_lt_one_of_gauge X Y hX hY hlt

/-- If `B i = ζ • (X * A i * X⁻¹)` with `‖ζ‖ = 1` and `ρ` is a fixed point of the transfer map of
`B`, then `X⁻¹ * ρ` is an eigenvector of the mixed transfer map of `A` and `B` with eigenvalue
`ζ⁻¹`. This is how the gauge and the phase are read off.
Source: arXiv:2011.12127, line 1860. -/
theorem mixedMapLM_inv_mul {A B : MPTensor α (Fin D)} {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : Kraus.mapLM B ρ = ρ) :
    Kraus.mixedMapLM A B (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * ρ) =
      ζ⁻¹ • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * ρ) := by
  have hA : ∀ i, A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      ζ⁻¹ • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * B i) := fun i ↦ by
    rw [h, Matrix.mul_smul, inv_smul_smul₀ hζ, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  conv_rhs => rw [← hρ]
  rw [Kraus.mixedMapLM_apply, Kraus.mapLM_apply, Kraus.map, Matrix.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

/-- **A maximal set of inequivalent blocks is a basis of normal tensors.** Choose blocks `e j` of a
canonical form whose mixed transfer maps have spectral radius less than one for all pairs, such
that no further block can be added. They form a basis of normal tensors.
Source: arXiv:2011.12127, line 1860. -/
theorem CanonicalFormData.isBasisOfNormalTensors_of_maximal {A : MPTensor α (Fin D)}
    (data : CanonicalFormData A) {g : ℕ} (e : Fin g → Fin data.r)
    (hlt : ∀ j k, j ≠ k →
      Kraus.mixedMapSpectralRadius (data.blocks (e j)) (data.blocks (e k)) < 1)
    (hmax : ∀ k ∉ Set.range e, ∃ j,
      ¬ Kraus.mixedMapSpectralRadius (data.blocks (e j)) (data.blocks k) < 1) :
    IsBasisOfNormalTensors A (fun j ↦ ⟨data.dim (e j), data.blocks (e j)⟩) := by
  have : ∀ j, NeZero (data.dim (e j)) := fun j ↦ ⟨(data.dim_pos _).ne'⟩
  have hN := data.blocks_normal
  refine (data.isBasisOfNormalTensors_iff_covered_and_minimal fun j ↦ data.blocks (e j)).2
    ⟨fun j ↦ hN _, fun k ↦ ?_, fun j k hjk hdim ⟨X, ζ, hζ, hrel⟩ ↦
      ((hN _).mixedMapSpectralRadius_lt_one_iff (hN _)).1 (hlt j k hjk) hdim
        ⟨X, ζ, Complex.ne_zero_of_norm_eq_one hζ, hrel⟩⟩
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hk
    exact ⟨j, rfl, 1, 1, norm_one, fun i ↦ by simp⟩
  · obtain ⟨j, hj⟩ := hmax k hk
    rw [(hN _).mixedMapSpectralRadius_lt_one_iff (hN _)] at hj
    push Not at hj
    obtain ⟨hdim, X, ζ, _, hrel⟩ := hj
    exact ⟨j, hdim, X, ζ, norm_eq_one_of_gaugePhase_cast_of_isNormalTensor (hN _) (hN _) hdim hrel,
      hrel⟩

end MPTensor
