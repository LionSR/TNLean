/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeSectorSum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.TransferMatrix.Basic
import QICLean.Analysis.Norm.NormedRingTelescoping
import QICLean.Analysis.Norm.UnitNormalizationDistance
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap
import TNLean.MPS.Preparation.Inhomogeneous.VaryingReferenceOverlap

/-!
# Ordered sector-overlap telescoping for inhomogeneous weighted block sums

This module proves the uniform ordered mixed-transfer telescoping estimate
`MPSPreparation.exists_norm_sector_overlap_sub_weight_le` comparing the ring overlap of
`chainPosState` for an `inhomogeneousBlockSum` with each sector's product of embedded fixed-point
pairs, with a constant `C₁ > 0` depending only on the ambient bond dimension `D`.

## References

* arXiv:2307.01696v2, eq. (19) and Supplemental Material, eqs. (S2)–(S12).
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

section SectorOverlap

/-- The rank-one projected reset map `ρ ↦ Tr(Π_ι ρ) σ'` on the ambient bond space, where
`Π_ι = E_ι E_ιᴴ`. -/
noncomputable def sectorResetMap {D D' : ℕ} (ι : Fin D' → Fin D)
    (σ' : Matrix (Fin D) (Fin D) ℂ) : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  ((Matrix.traceLinearMap (Fin D) ℂ ℂ).comp
    (LinearMap.mulLeft ℂ (coordEmbedding ι * (coordEmbedding ι)ᴴ))).smulRight σ'

private theorem sectorResetMap_apply {D D' : ℕ} (ι : Fin D' → Fin D)
    (σ' ρ : Matrix (Fin D) (Fin D) ℂ) :
    sectorResetMap ι σ' ρ = (coordEmbedding ι * (coordEmbedding ι)ᴴ * ρ).trace • σ' := rfl

private theorem coordEmbedding_mul_conjTranspose_apply {D D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) (x y : Fin D) :
    (coordEmbedding ι * (coordEmbedding ι)ᴴ) x y =
      if x = y ∧ x ∈ Set.range ι then 1 else 0 := by
  classical
  have h1 : coordEmbedding ι * (coordEmbedding ι)ᴴ =
      coordEmbedding ι * (1 : Matrix (Fin D') (Fin D') ℂ) * (coordEmbedding ι)ᴴ := by
    rw [Matrix.mul_one]
  rw [h1, coordEmbedding_mul_mul_conjTranspose_apply]
  by_cases h : x = y ∧ x ∈ Set.range ι
  · obtain ⟨rfl, ⟨a, rfl⟩⟩ := h
    rw [ite_eq_left ⟨rfl, ⟨a, rfl⟩⟩, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        exact ite_eq_right_iff.2 fun h => absurd (hι h.2).symm hc
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h => absurd (hι h.1).symm ha'
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hac
    · rcases hac with ⟨rfl, rfl⟩
      by_cases hca : a = c
      · subst hca
        exact absurd ⟨rfl, ⟨a, rfl⟩⟩ h
      · exact Matrix.one_apply_ne hca
    · rfl

private theorem transferMatrix_sectorResetMap_eq_mul_diagonal {D D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) {σ' : Matrix (Fin D) (Fin D) ℂ} (hσ' : σ'.PosSemidef) :
    transferMatrix (sectorResetMap ι σ') =
      transferMatrix (Kraus.mapLM (fixedPointTensor σ')) *
        Matrix.diagonal (fun q : Fin D × Fin D =>
          if q.1 ∈ Set.range ι then (1 : ℂ) else 0) := by
  classical
  ext p ⟨k, l⟩
  simp only [transferMatrix, sectorResetMap_apply, Matrix.mul_diagonal,
    transferMap_fixedPointTensor_apply hσ', Matrix.smul_apply, smul_eq_mul,
    Matrix.trace_mul_single, coordEmbedding_mul_conjTranspose_apply hι]
  by_cases hkl : k = l
  · subst l
    by_cases hr : k ∈ Set.range ι <;> simp [hr, Matrix.trace_single_eq_same]
  · simp [hkl, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hkl)]

private theorem norm_transferMatrix_sectorResetMap_le {D D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) {σ' : Matrix (Fin D) (Fin D) ℂ} (hσ' : σ'.PosSemidef) :
    ‖transferMatrix (sectorResetMap ι σ')‖ ≤
      ‖transferMatrix (Kraus.mapLM (fixedPointTensor σ'))‖ := by
  classical
  rw [transferMatrix_sectorResetMap_eq_mul_diagonal hι hσ']
  have hn : ‖(Matrix.diagonal (fun q : Fin D × Fin D =>
      if q.1 ∈ Set.range ι then (1 : ℂ) else 0))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q => ?_
    split_ifs <;> simp
  calc ‖transferMatrix (Kraus.mapLM (fixedPointTensor σ')) * _‖
      ≤ ‖transferMatrix (Kraus.mapLM (fixedPointTensor σ'))‖ * ‖_‖ := norm_mul_le _ _
    _ ≤ ‖transferMatrix (Kraus.mapLM (fixedPointTensor σ'))‖ * 1 :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := mul_one _

/-- Composing two sector reset maps for the same sector coordinate embedding collapses onto the
left embedded state whenever the right sector state has trace one. -/
theorem transferMatrix_sectorResetMap_mul {D D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) (σ₁ σ₂ : Matrix (Fin D') (Fin D') ℂ)
    (htr₂ : σ₂.trace = 1) :
    transferMatrix (sectorResetMap ι (embeddedBlockState ι σ₁)) *
        transferMatrix (sectorResetMap ι (embeddedBlockState ι σ₂)) =
      transferMatrix (sectorResetMap ι (embeddedBlockState ι σ₁)) := by
  rw [← transferMatrix_comp]
  congr 1
  ext ρ : 1
  have htr : (coordEmbedding ι * (coordEmbedding ι)ᴴ *
      embeddedBlockState ι σ₂).trace = 1 := by
    have h := trace_coordEmbedding_mul_conjTranspose_mul_embeddedBlockState
      (b := 1) (Dj := fun _ => D') (ι := fun _ => ι) (σ := fun _ => σ₂) (fun _ => hι) 0
    simpa [htr₂] using h
  simp only [LinearMap.comp_apply, sectorResetMap_apply, Matrix.mul_smul, Matrix.trace_smul,
    htr, smul_eq_mul, mul_one]

private theorem prod_range_smul_sectorResetMap {D D' : ℕ} {ι : Fin D' → Fin D}
    (hι : Function.Injective ι) (t : ℕ → ℝ) (σ : ℕ → Matrix (Fin D') (Fin D') ℂ)
    (htr : ∀ m, (σ m).trace = 1) (a n : ℕ) :
    ((List.range (n + 1)).map (fun k =>
      (t (a + k) : ℂ) • transferMatrix (sectorResetMap ι
        (embeddedBlockState ι (σ (a + k)))))).prod =
      ((∏ k ∈ Finset.range (n + 1), t (a + k) : ℝ) : ℂ) •
        transferMatrix (sectorResetMap ι (embeddedBlockState ι (σ a))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, smul_mul_smul_comm,
      transferMatrix_sectorResetMap_mul hι (σ a) (σ (a + (n + 1))) (htr _),
      Finset.prod_range_succ (fun k => t (a + k)) (n + 1), Complex.ofReal_mul]

/-- The trace of a sector reset map onto an embedded sector matrix equals the sector trace. -/
theorem trace_transferMatrix_sectorResetMap {D D' : ℕ} [NeZero D]
    {ι : Fin D' → Fin D} (hι : Function.Injective ι) (σ : Matrix (Fin D') (Fin D') ℂ) :
    Matrix.trace (transferMatrix (sectorResetMap ι (embeddedBlockState ι σ))) = σ.trace := by
  rw [trace_transferMatrix_eq_linearMap_trace, sectorResetMap, LinearMap.trace_smulRight]
  have h := trace_coordEmbedding_mul_conjTranspose_mul_embeddedBlockState
    (b := 1) (Dj := fun _ => D') (ι := fun _ => ι) (σ := fun _ => σ) (fun _ => hι) 0
  simpa using h

private noncomputable def blockSiteSigmaEquiv {M N : ℕ} {ℓ : Fin M → ℕ} (hN : ∑ m, ℓ m = N) :
    ((m : Fin M) × Fin (ℓ m)) ≃ Fin N :=
  Equiv.ofBijective (fun p => blockSite hN p.1 p.2)
    ⟨fun ⟨m₁, i₁⟩ ⟨m₂, i₂⟩ h => by
      obtain ⟨rfl, hv⟩ := (blockSite_eq_iff hN).mp h
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hv)),
     fun s => by
      obtain ⟨m, i, hm⟩ := exists_blockSite hN s
      exact ⟨⟨m, i⟩, hm⟩⟩

/-- Uniform ordered-telescoping bound for one sector's overlap with `chainPosState`.
The constant `C₁ > 0` depends only on the ambient bond dimension `D`. -/
theorem exists_norm_sector_overlap_sub_weight_le (D : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {d N M b : ℕ} [NeZero M] {Dj : Fin b → ℕ}
      (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
      (ι : (j : Fin b) → Fin (Dj j) → Fin D)
      (μ : Fin b → Fin N → ℂ)
      (σ : (j : Fin b) → Fin M → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
      (ℓ : Fin M → ℕ) (hN : ∑ m, ℓ m = N) (_ : ∀ m, 0 < ℓ m),
      (∀ j, Function.Injective (ι j)) →
      (∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a') →
      (∀ j i, ‖μ j i‖ ≤ 1) →
      (∀ j m, (σ j m).PosSemidef) →
      (∀ j m, (σ j m).trace = 1) →
      ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ j m,
        ‖transferMatrix (Kraus.mapLM (chainBlockTensor (Aj j) hN m)) -
          transferMatrix (Kraus.mapLM (fixedPointTensor (σ j m)))‖ ≤ δ) →
      (∀ j k, j ≠ k → ∀ m,
        ‖LinearMap.toContinuousLinearMap
          (Kraus.mixedMapLM (chainBlockTensor (Aj k) hN m)
            (chainBlockTensor (Aj j) hN m))‖ ≤ δ) →
      ∀ j : Fin b,
        ‖⟪pairFamilyVector (fun m =>
              fixedPointPair (embeddedBlockState (ι j) (σ j (finRotate M m)))),
            chainPosState (inhomogeneousBlockSum Aj ι μ) hN⟫_ℂ -
          (‖∏ i, μ j i‖ : ℂ)‖ ≤
        C₁ * (M * Real.sqrt δ) * Real.exp (C₁ * (M * Real.sqrt δ)) := by
  classical
  obtain ⟨c, hc, hb⟩ := exists_uniform_reference_bounds D
  let trL := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ)
  let L : ℝ := c * (D : ℝ) ^ 3
  have hc0 : 0 ≤ c := by linarith
  have hL : 0 ≤ L := by positivity
  let K : ℝ := c * L
  have hK : 0 ≤ K := mul_nonneg hc0 hL
  let C₁ : ℝ := ‖trL‖ * c * K + K + 1
  refine ⟨C₁, by dsimp [C₁]; positivity,
    fun {d N M b} _ {Dj} Aj ι μ σ ℓ hN hℓ hι hdisj hμ hσ htr δ hδ hdiag hoff j => ?_⟩
  have hDj : ∀ k, 0 < Dj k := fun k => by
    have := Matrix.neZero_of_trace_eq_one (htr k 0)
    exact Nat.pos_of_ne_zero (NeZero.ne (Dj k))
  have hDpos : 0 < D := (hDj j).trans_le (card_sector_dim_le_ambient hι j)
  have : NeZero D := ⟨hDpos.ne'⟩
  let A := inhomogeneousBlockSum Aj ι μ
  let cBlock : Fin b → Fin M → ℂ := fun k m => ∏ i : Fin (ℓ m), μ k (blockSite hN m i)
  have hcBlock : ∀ k m, ‖cBlock k m‖ ≤ 1 := fun k m => by
    dsimp [cBlock]
    rw [norm_prod]
    exact prod_le_one_of_mem _ (fun i _ => norm_nonneg _) (fun i _ => hμ k _)
  have hprod_cBlock : ∏ m : Fin M, ‖cBlock j m‖ = ‖∏ i : Fin N, μ j i‖ := by
    rw [← norm_prod]
    congr 1
    dsimp [cBlock]
    have heq := Fintype.prod_equiv (blockSiteSigmaEquiv hN)
      (fun p : (m : Fin M) × Fin (ℓ m) => μ j (blockSite hN p.1 p.2))
      (fun i : Fin N => μ j i) (fun _ => rfl)
    rw [← heq, Fintype.prod_sigma]
  let P_inf : Fin M → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun m =>
    blockSumPosLimit ι (fun k => (((‖cBlock k m‖ ^ 2 : ℝ) : ℂ) • σ k m))
  have hpolar : ∀ m : Fin M,
      ‖Matrix.polarPos (physicalMatrix (chainBlockTensor A hN m)) - P_inf m‖ ≤
        (D : ℝ) ^ 3 * Real.sqrt δ := fun m => by
    have hblock_eq : chainBlockTensor A hN m =
        MPSChainTensor.eval (inhomogeneousBlockSum
          (fun k i => Aj k (blockSite hN m i)) ι (fun k i => μ k (blockSite hN m i))) := rfl
    rw [hblock_eq]
    exact norm_polarPos_inhomogeneousBlockSum_sub_le hι hdisj hDj
      (fun k i => Aj k (blockSite hN m i)) (fun k i => μ k (blockSite hN m i))
      (fun k i => hμ k _) (hℓ m).ne' (fun k => σ k m) (fun k => hσ k m) hδ
      (fun k => hdiag k m) (fun k k' hkk' => hoff k k' hkk' m)
  let σ' : Fin M → Matrix (Fin D) (Fin D) ℂ := fun m => embeddedBlockState (ι j) (σ j m)
  have hσ'_psd : ∀ m, (σ' m).PosSemidef := fun m =>
    (hσ j m).mul_mul_conjTranspose_same (coordEmbedding (ι j))
  have hσ'_tr : ∀ m, (σ' m).trace = 1 := fun m => by
    rw [trace_embeddedBlockState (hι j), htr j m]
  let ρ : ℕ → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ := fun m =>
    if h : m < M then σ j ⟨m, h⟩ else σ j 0
  let t : ℕ → ℝ := fun m => if h : m < M then ‖cBlock j ⟨m, h⟩‖ else 1
  have ht0 : ∀ m, 0 ≤ t m := fun m => by dsimp [t]; split_ifs <;> positivity
  have ht1 : ∀ m, t m ≤ 1 := fun m => by
    dsimp [t]
    split_ifs with h
    · exact hcBlock j _
    · exact le_rfl
  have hρ_psd : ∀ m, (ρ m).PosSemidef := fun m => by dsimp [ρ]; split_ifs <;> exact hσ j _
  have hρ_tr : ∀ m, (ρ m).trace = 1 := fun m => by dsimp [ρ]; split_ifs <;> exact htr j _
  let Y : ℕ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun m =>
    (t m : ℂ) • transferMatrix (sectorResetMap (ι j) (embeddedBlockState (ι j) (ρ m)))
  let X : ℕ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun m =>
    if h : m < M then
      transferMatrix (Kraus.mixedMapLM
        (polarPosTensor (chainBlockTensor A hN ⟨m, h⟩)) (fixedPointTensor (σ' ⟨m, h⟩)))
    else Y m
  have hY : ∀ a n : ℕ, ‖((List.range n).map (fun k => Y (a + k))).prod‖ ≤ c := fun a n => by
    cases n with
    | zero => simpa using hc
    | succ n =>
      rw [prod_range_smul_sectorResetMap (hι j) t ρ hρ_tr a n, norm_smul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun k _ => ht0 _)]
      have hp1 : ∏ k ∈ Finset.range (n + 1), t (a + k) ≤ 1 :=
        prod_le_one_of_mem _ (fun k _ => ht0 _) (fun k _ => ht1 _)
      have hpsd' : (embeddedBlockState (ι j) (ρ a)).PosSemidef :=
        (hρ_psd a).mul_mul_conjTranspose_same (coordEmbedding (ι j))
      have htr' : (embeddedBlockState (ι j) (ρ a)).trace = 1 := by
        rw [trace_embeddedBlockState (hι j), hρ_tr a]
      have hnormS := (norm_transferMatrix_sectorResetMap_le (hι j) hpsd').trans
        (hb _ hpsd' htr').1
      calc (∏ k ∈ Finset.range (n + 1), t (a + k)) *
            ‖transferMatrix (sectorResetMap (ι j) (embeddedBlockState (ι j) (ρ a)))‖
          ≤ 1 * c := mul_le_mul hp1 hnormS (norm_nonneg _) zero_le_one
        _ = c := one_mul c
  have hXY : ∀ m, ‖X m - Y m‖ ≤ L * Real.sqrt δ := fun m => by
    dsimp only [X]
    split_ifs with hm
    · set m' : Fin M := ⟨m, hm⟩
      have hYm : Y m = transferMatrix (Kraus.mixedMapLM
          (ofPhysicalMatrixLM (P_inf m')) (fixedPointTensor (σ' m'))) := by
        dsimp only [Y, t, ρ, P_inf, σ']
        rw [dite_eq_left hm, dite_eq_left hm]
        have hsmul : ((‖cBlock j m'‖ : ℝ) : ℂ) •
            transferMatrix (sectorResetMap (ι j) (embeddedBlockState (ι j) (σ j m'))) =
            transferMatrix (((‖cBlock j m'‖ : ℝ) : ℂ) •
              sectorResetMap (ι j) (embeddedBlockState (ι j) (σ j m'))) := by
          ext p q; simp [transferMatrix]
        rw [hsmul]
        congr 1
        ext Z : 1
        rw [LinearMap.smul_apply, sectorResetMap_apply,
          mixedMapLM_blockSumPosLimit_smul_apply hι hdisj (fun k => hσ k m')
            (fun k => ‖cBlock k m'‖) (fun k => norm_nonneg _) j Z]
      rw [hYm]
      let Ψ := LinearMap.toContinuousLinearMap
        (transferMatrixLM ∘ₗ mixedMapLMLeft (fixedPointTensor (σ' m')) ∘ₗ
          (ofPhysicalMatrixLM (D := D)))
      have hdiff : transferMatrix (Kraus.mixedMapLM
            (polarPosTensor (chainBlockTensor A hN m')) (fixedPointTensor (σ' m'))) -
          transferMatrix (Kraus.mixedMapLM
            (ofPhysicalMatrixLM (P_inf m')) (fixedPointTensor (σ' m'))) =
          Ψ (Matrix.polarPos (physicalMatrix (chainBlockTensor A hN m')) - P_inf m') := by
        rw [map_sub]
        rfl
      rw [hdiff]
      calc ‖Ψ (Matrix.polarPos (physicalMatrix (chainBlockTensor A hN m')) - P_inf m')‖
          ≤ ‖Ψ‖ * ‖Matrix.polarPos (physicalMatrix (chainBlockTensor A hN m')) - P_inf m'‖ :=
            Ψ.le_opNorm _
        _ ≤ c * ((D : ℝ) ^ 3 * Real.sqrt δ) :=
            mul_le_mul (hb _ (hσ'_psd m') (hσ'_tr m')).2 (hpolar m') (norm_nonneg _) hc0
        _ = L * Real.sqrt δ := by dsimp [L]; ring
    · rw [sub_self, norm_zero]
      positivity
  have htraceY : Matrix.trace ((List.range M).map Y).prod = (‖∏ i, μ j i‖ : ℂ) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    have hprod := prod_range_smul_sectorResetMap (hι j) t ρ hρ_tr 0 M'
    simp only [zero_add] at hprod
    change Matrix.trace (((List.range (M' + 1)).map Y).prod) = _
    rw [hprod, Matrix.trace_smul, trace_transferMatrix_sectorResetMap (hι j), hρ_tr 0,
      smul_eq_mul, mul_one]
    congr 1
    rw [← hprod_cBlock, ← Fin.prod_univ_eq_prod_range t (M' + 1)]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [t, k.isLt, ↓reduceDIte]
  have hinner : ⟪pairFamilyVector (fun m =>
        fixedPointPair (embeddedBlockState (ι j) (σ j (finRotate M m)))),
      chainPosState A hN⟫_ℂ = Matrix.trace ((List.range M).map X).prod := by
    have h1 : ⟪pairFamilyVector (fun m =>
          fixedPointPair (embeddedBlockState (ι j) (σ j (finRotate M m)))),
        chainPosState A hN⟫_ℂ =
        Matrix.trace (List.ofFn fun m => transferMatrix
          (Kraus.mixedMapLM (polarPosTensor (chainBlockTensor A hN m))
            (fixedPointTensor (σ' m)))).prod := by
      rw [← sum_mpvFamily_mul_star_mpvFamily, PiLp.inner_apply]
      simp only [RCLike.inner_apply, mpvFamily_fixedPointTensor]
      rfl
    have hlist : (List.ofFn fun m => transferMatrix
          (Kraus.mixedMapLM (polarPosTensor (chainBlockTensor A hN m))
            (fixedPointTensor (σ' m)))) = (List.range M).map X := by
      refine List.ext_getElem (by simp) fun m hm _ => ?_
      have hm' : m < M := by simpa using hm
      simp only [List.getElem_ofFn, List.getElem_map]
      rw [List.getElem_range]
      simp only [X, hm', ↓reduceDIte]
    rw [h1, hlist]
  rw [hinner, ← htraceY, ← Matrix.trace_sub]
  change ‖trL (((List.range M).map X).prod - ((List.range M).map Y).prod)‖ ≤ _
  have ht := norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le hY hXY M
  have hgeom := one_add_pow_sub_one_le_mul_exp
    (show 0 ≤ c * (L * Real.sqrt δ) by positivity) M
  calc ‖trL (((List.range M).map X).prod - ((List.range M).map Y).prod)‖
      ≤ ‖trL‖ * ‖((List.range M).map X).prod - ((List.range M).map Y).prod‖ := trL.le_opNorm _
    _ ≤ ‖trL‖ * (c * ((1 + c * (L * Real.sqrt δ)) ^ M - 1)) := by gcongr
    _ ≤ ‖trL‖ * (c * (M * (c * (L * Real.sqrt δ)) *
        Real.exp (M * (c * (L * Real.sqrt δ))))) := by gcongr
    _ = ‖trL‖ * c * K * (M * Real.sqrt δ) * Real.exp (K * (M * Real.sqrt δ)) := by
        dsimp [K]; ring_nf
    _ ≤ C₁ * (M * Real.sqrt δ) * Real.exp (C₁ * (M * Real.sqrt δ)) := by
        have hKC : K ≤ C₁ := by
          dsimp [C₁]
          linarith [mul_nonneg (mul_nonneg (norm_nonneg trL) hc0) hK]
        have hKC' : ‖trL‖ * c * K ≤ C₁ := by dsimp [C₁]; linarith
        gcongr

end SectorOverlap

end MPSPreparation
