/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClassGrouping
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint
import QICLean.Channel.Irreducible.CollatzWielandt
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge

/-!
# Irreducible form II and unitary periodic Fundamental Theorems

This module develops **irreducible form II** for periodic matrix product states
(de las Cuevas--Cirac--Schuch--Pérez-García, `arXiv:1708.00029`, lines 320--332),
the arbitrary-tensor reduction to irreducible form II (Proposition 2.1, lines 266--271),
and the unitary refinements of the proportional and equal-case Fundamental Theorems
(Theorems 3.4 and 3.8, lines 613--693).

## Main definitions and results

* `MPSTensor.IsIrreducibleFormIIBlock`: an irreducible left-canonical (trace-preserving)
  block whose transfer map admits a diagonal positive-definite fixed point of trace one.
* `MPSTensor.SectorDecomposition.IsIrreducibleFormII`: a non-repeated sector decomposition
  whose basis blocks are in irreducible form II.
* `MPSTensor.exists_unitary_isIrreducibleFormIIBlock`: every irreducible left-canonical
  block is unitarily gauge-equivalent to an irreducible-form-II block, preserving
  irreducibility, trace preservation, peripheral spectrum, period, and matrix product vectors.
* `MPSTensor.SectorDecomposition.exists_unitary_isIrreducibleFormII_replaceBasis` and
  `MPSTensor.SectorDecomposition.exists_gaugeEquiv_isIrreducibleFormII_replaceBasis`:
  blockwise unitary reduction from trace-preserving periodic decompositions and
  block-diagonal similarity reduction from general irreducible form to irreducible form II.
* `MPSTensor.exists_isIrreducibleFormII_sectorDecomposition`: Proposition 2.1 in irreducible
  form II for an arbitrary tensor without prior canonical-form assumptions.
* `MPSTensor.fundamentalTheorem_periodic_proportional_arbitrary` and
  `MPSTensor.fundamentalTheorem_periodic_equalCase_arbitrary`: arbitrary-tensor forms of
  Theorems 3.4 and 3.8, from Proposition 2.1 and the theorems for trace-preserving blocks.

## Reference

* G. de las Cuevas, J. I. Cirac, N. Schuch, and D. Pérez-García,
  *Irreducible forms of matrix product states: Theory and applications*,
  `arXiv:1708.00029`, Section 2.1 (lines 266--332) and Section 3 (lines 613--693).
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-! ## Irreducible form II predicates -/

/-- A single MPS tensor block is in **irreducible form II** when its transfer map is
irreducible, trace preserving (`IsLeftCanonical`), and admits a diagonal positive-definite
fixed point of trace one.

In particular, the trace-one condition forces positive bond dimension and determines the
positive-semidefinite trace-one fixed point uniquely by quantum Perron--Frobenius theory.

Source: `arXiv:1708.00029`, Section 2.1, lines 320--332. -/
structure IsIrreducibleFormIIBlock {D : ℕ} (A : MPTensor α (Fin D)) : Prop where
  /-- The transfer map admits no nontrivial invariant orthogonal projection. -/
  irreducible : Kraus.IsIrreducibleFamily A
  /-- The transfer map is trace preserving (`∑_i (A^i)ᴴ A^i = I`). -/
  leftCanonical : IsLeftCanonical A
  /-- The transfer map has a diagonal positive-definite fixed point of trace one. -/
  exists_diag_fixedPoint :
    ∃ ρ : Matrix (Fin D) (Fin D) ℂ,
      ρ.PosDef ∧ ρ.IsDiag ∧ ρ.trace = 1 ∧
      Kraus.mapLM (ι := α) (n := Fin D) A ρ = ρ

/-- An irreducible-form-II block has positive bond dimension, since a trace-one matrix cannot
live on a zero-dimensional bond space.

Source: `arXiv:1708.00029`, lines 320--332. -/
theorem IsIrreducibleFormIIBlock.bondDim_ne_zero {D : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsIrreducibleFormIIBlock A) : D ≠ 0 := by
  intro hD
  subst hD
  obtain ⟨ρ, -, -, htr, -⟩ := hA.exists_diag_fixedPoint
  simp [Matrix.trace] at htr

/-- Every irreducible-form-II block is periodic of some positive period.

Source: `arXiv:1708.00029`, lines 257--258 and 320--332. -/
theorem IsIrreducibleFormIIBlock.exists_isPeriodic {D : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsIrreducibleFormIIBlock A) : ∃ m : ℕ, IsPeriodic m A := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  exact exists_isPeriodic_of_irreducible_of_isLeftCanonical A hA.irreducible hA.leftCanonical

/-- An irreducible-form-II block has a unique positive-semidefinite trace-one fixed point, and
that fixed point is a diagonal matrix with strictly positive real entries summing to one.

Source: `arXiv:1708.00029`, lines 322--332 ("have a diagonal positive matrix as a unique fixed
point"). -/
theorem IsIrreducibleFormIIBlock.exists_unique_diagonal_fixedPoint {D : ℕ}
    {A : MPTensor α (Fin D)} (hA : IsIrreducibleFormIIBlock A) :
    ∃ d : Fin D → ℝ,
      (∀ i, 0 < d i) ∧
      (∑ i : Fin D, d i = 1) ∧
      Kraus.mapLM (ι := α) (n := Fin D) A
        (Matrix.diagonal fun i => (d i : ℂ)) =
        Matrix.diagonal (fun i => (d i : ℂ)) ∧
      ∀ σ : Matrix (Fin D) (Fin D) ℂ,
        σ.PosSemidef → σ.trace = 1 →
        Kraus.mapLM (ι := α) (n := Fin D) A σ = σ →
        σ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  obtain ⟨ρ, hρ_pd, hρ_diag, hρ_tr, hρ_fix⟩ := hA.exists_diag_fixedPoint
  have hρ_eq_diag : Matrix.diagonal (Matrix.diag ρ) = ρ := hρ_diag.diagonal_diag
  have hdiag_pos : ∀ i : Fin D, (0 : ℂ) < ρ i i := by
    have hpd' : (Matrix.diagonal (Matrix.diag ρ)).PosDef := by
      rwa [hρ_eq_diag]
    exact Matrix.posDef_diagonal_iff.mp hpd'
  let d : Fin D → ℝ := fun i => (ρ i i).re
  have hd_pos : ∀ i, 0 < d i := fun i => (Complex.pos_iff.mp (hdiag_pos i)).1
  have hρ_re : ∀ i, ((d i : ℝ) : ℂ) = ρ i i := fun i =>
    Complex.ext rfl (by simpa [d] using (Complex.pos_iff.mp (hdiag_pos i)).2)
  have hρ_mat : ρ = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hρ_eq_diag]
    exact congrArg Matrix.diagonal (funext fun i => (hρ_re i).symm)
  have hd_sum : ∑ i : Fin D, d i = 1 := by
    apply Complex.ofReal_injective
    calc
      ((∑ i : Fin D, d i : ℝ) : ℂ) = ∑ i : Fin D, (d i : ℂ) := by push_cast; rfl
      _ = ∑ i : Fin D, ρ i i := Finset.sum_congr rfl fun i _ => hρ_re i
      _ = ρ.trace := rfl
      _ = 1 := hρ_tr
      _ = ((1 : ℝ) : ℂ) := by simp
  have hIrrMap : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) A) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hA.irreducible
  refine ⟨d, hd_pos, hd_sum, by rwa [← hρ_mat], ?_⟩
  intro σ _hσ_psd hσ_tr hσ_fix
  have : NeZero D := ⟨by rintro rfl; simp at hρ_tr⟩
  obtain ⟨c, hc⟩ :=
    eigenvector_eq_smul_of_irreducible_positive
      (Kraus.mapLM (ι := α) (n := Fin D) A)
      (Kraus.isPositiveMap_mapLM A) hIrrMap (r := 1) zero_le_one hρ_pd
      (by simpa using hρ_fix) (by simpa using hσ_fix)
  have hc1 : c = 1 := by
    have htr := congrArg Matrix.trace hc
    rw [hσ_tr, Matrix.trace_smul, hρ_tr, smul_eq_mul, mul_one] at htr
    exact htr.symm
  rw [hc, hc1, one_smul, hρ_mat]

/-- A sector decomposition is in **irreducible form II** when every basis block satisfies
`IsIrreducibleFormIIBlock` and distinct basis blocks are not repeated.

This is the multiplicity-bearing irreducible form II of `arXiv:1708.00029`, equations
`eq:bdnr` (lines 286--305) and lines 320--332. -/
structure SectorDecomposition.IsIrreducibleFormII (P : SectorDecomposition α) : Prop where
  /-- Every basis representative is in irreducible form II. -/
  basis_formII : ∀ j : Fin P.basisCount, IsIrreducibleFormIIBlock (P.basis j)
  /-- Distinct basis representatives are pairwise non-repeated. -/
  pairwise_not_repeated :
    ∀ i j : Fin P.basisCount, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j)

/-! ## Unitary diagonalization to irreducible form II -/

/-- Every irreducible left-canonical (trace-preserving) block of positive bond dimension is
unitarily gauge-equivalent to an irreducible-form-II block.

Diagonalizing the positive-definite fixed point of the transfer map by a unitary `U` gives
`B^i = Uᴴ A^i U`, which preserves trace preservation, irreducibility, the peripheral
spectrum, and all matrix product vectors while turning the trace-one fixed point into a
diagonal positive-definite matrix.

Source: `arXiv:1708.00029`, Section 2.1, lines 322--332. -/
theorem exists_unitary_isIrreducibleFormIIBlock {D : ℕ} [NeZero D]
    {A : MPTensor α (Fin D)}
    (hIrr : Kraus.IsIrreducibleFamily A) (hLeft : IsLeftCanonical A) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      let B : MPTensor α (Fin D) :=
        fun i =>
          (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i * (U : Matrix (Fin D) (Fin D) ℂ)
      IsIrreducibleFormIIBlock B ∧
      GaugeEquiv A B ∧
      SameMPV A B ∧
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) B) =
        peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) A) := by
  classical
  obtain ⟨U, Λ₀, hΛ₀_pd, hΛ₀_diag, hLeftB, hΛ₀_fix⟩ :=
    exists_unitary_diag_posDef_fixedPoint_of_TP_of_isIrreducibleFamily
      A hLeft hIrr (NeZero.pos D)
  let B : MPTensor α (Fin D) :=
    fun i => (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i * (U : Matrix (Fin D) (Fin D) ℂ)
  have hGauge : GaugeEquiv A B := by
    refine ⟨(unitaryGL U)⁻¹, fun i => ?_⟩
    simp [B, unitaryGL]
  obtain ⟨C, hC, hSim⟩ := hGauge.transferMap_eq_similarityMap
  have hIrrMapB : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) B) := by
    rw [hSim]
    exact isIrreducibleMap_similarity (D := D) hC
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)
  have hIrrB : Kraus.IsIrreducibleFamily B :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM B hIrrMapB
  have hPerEq :
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) B) =
        peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) A) := by
    rw [hSim]
    exact peripheralEigenvalues_similarityMap_eq (D := D) C hC _
  have htrPos : (0 : ℂ) < Λ₀.trace := hΛ₀_pd.trace_pos
  have htrNe : Λ₀.trace ≠ 0 := ne_of_gt htrPos
  let Λ : Matrix (Fin D) (Fin D) ℂ := (Λ₀.trace)⁻¹ • Λ₀
  have hΛ_pd : Λ.PosDef := hΛ₀_pd.smul (inv_pos.mpr htrPos)
  have hΛ_diag : Λ.IsDiag := fun i j hij => by simp [Λ, hΛ₀_diag hij]
  have hΛ_tr : Λ.trace = 1 := by
    simp [Λ, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrNe]
  have hΛ_fix : Kraus.mapLM (ι := α) (n := Fin D) B Λ = Λ := by
    simp [Λ, B, map_smul, hΛ₀_fix]
  have hSame : SameMPV A B := fun N σ => sameMPV_conj_unitary (D := D) A U N σ
  exact ⟨U, ⟨hIrrB, hLeftB, Λ, hΛ_pd, hΛ_diag, hΛ_tr, hΛ_fix⟩, hGauge, hSame, hPerEq⟩

/-- A left-canonical periodic block is unitarily gauge-equivalent to an irreducible-form-II
block of the same period.

Source: `arXiv:1708.00029`, Section 2.1, lines 322--332. -/
theorem IsPeriodic.exists_unitary_isIrreducibleFormIIBlock {D m : ℕ}
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      let B : MPTensor α (Fin D) :=
        fun i =>
          (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i * (U : Matrix (Fin D) (Fin D) ℂ)
      IsIrreducibleFormIIBlock B ∧
      IsPeriodic m B ∧
      GaugeEquiv A B ∧
      SameMPV A B := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  obtain ⟨U, hFormII, hGauge, hSame, hPerEq⟩ :=
    _root_.MPSTensor.exists_unitary_isIrreducibleFormIIBlock hA.irreducible hA.leftCanonical
  exact ⟨U, hFormII,
    ⟨hFormII.irreducible, hFormII.leftCanonical, hA.period_pos, hPerEq.trans hA.peripheral_eq⟩,
    hGauge, hSame⟩

/-- Replacing every basis block of a left-canonical periodic non-repeated sector decomposition
by its unitary irreducible-form-II conjugate yields an irreducible-form-II sector
decomposition related to the original assembled tensor by a single global unitary similarity.

Source: `arXiv:1708.00029`, Section 2.1, lines 322--332. -/
theorem SectorDecomposition.exists_unitary_isIrreducibleFormII_replaceBasis
    (P : SectorDecomposition α) {period : Fin P.basisCount → ℕ}
    (hPer : ∀ j, IsPeriodic (period j) (P.basis j))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j)) :
    ∃ B : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)),
      (P.replaceBasis B).IsIrreducibleFormII ∧
      (∀ j, IsPeriodic (period j) (B j)) ∧
      (∀ j, GaugeEquiv (P.basis j) (B j)) ∧
      ∃ W : Matrix.unitaryGroup (Fin P.totalDim) ℂ,
        ∀ i, (P.replaceBasis B).toTensor i =
          (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * P.toTensor i *
            (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ := by
  choose U hFormII hPerB hGauge _ using fun j => (hPer j).exists_unitary_isIrreducibleFormIIBlock
  let B (j : Fin P.basisCount) : MPTensor α (Fin (P.basisDim j)) := fun i =>
    (U j : Matrix _ _ ℂ)ᴴ * P.basis j i * (U j : Matrix _ _ ℂ)
  refine ⟨B, ⟨hFormII, fun i j hij h => hNonRep i j hij ((hGauge i).toHetRepeatedBlocks.trans
    (h.trans (hGauge j).toHetRepeatedBlocks.symm))⟩, hPerB, hGauge, ?_⟩
  obtain ⟨Y, Y', hY, -, hYu, h⟩ := MPSTensor.exists_conj_toTensorFromBlocks_of_matched
    P.flatIndexEquiv.symm P.flatIndexEquiv.symm (Equiv.refl _) (fun x => P.weight x.1 x.2)
    (fun x => B x.1) (fun x => P.weight x.1 x.2) (fun x => P.basis x.1)
    (fun x => ((U x.1).val)ᴴ) (fun x => (U x.1).val)
    (fun x => Matrix.mem_unitaryGroup_iff'.1 (U x.1).property)
    (fun x => Matrix.mem_unitaryGroup_iff.1 (U x.1).property) fun _ _ => rfl
  obtain rfl := hYu fun _ => (Matrix.conjTranspose_conjTranspose _).symm
  refine ⟨⟨Y, Matrix.mem_unitaryGroup_iff.2 hY⟩, fun i => ?_⟩
  have h := h (fun _ => 1) i
  simp only [one_mul] at h
  exact h

/-- Every irreducible-form sector decomposition (with irreducible, spectral-radius-one,
pairwise non-repeated basis blocks) is related by a block-diagonal similarity to an
irreducible-form-II sector decomposition with the same multiplicity data.

Source: `arXiv:1708.00029`, Section 2.1, lines 313--332 ("one can freely change from
irreducible form to irreducible form II just by a block diagonal similarity transformation"). -/
theorem SectorDecomposition.exists_gaugeEquiv_isIrreducibleFormII_replaceBasis
    (P : SectorDecomposition α)
    (hIrr : ∀ j, Kraus.IsIrreducibleFamily (P.basis j))
    (hRad : ∀ j,
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap
            (Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ))
          (Kraus.mapLM (ι := α) (n := Fin (P.basisDim j)) (P.basis j))) = 1)
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j)) :
    ∃ (B : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
      (X : (j : Fin P.basisCount) → GL (Fin (P.basisDim j)) ℂ),
      (∀ j i, B j i =
        (X j : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) * P.basis j i *
          (((X j)⁻¹ : GL (Fin (P.basisDim j)) ℂ) :
            Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)) ∧
      (P.replaceBasis B).IsIrreducibleFormII ∧
      (∀ i,
        let G : GL (Fin P.totalDim) ℂ :=
          globalGaugeOfBlocks (dim := P.flatDim) (fun s => X (P.flatIndexEquiv.symm s).1)
        (P.replaceBasis B).toTensor i =
          (G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * P.toTensor i *
            ((G⁻¹ : GL (Fin P.totalDim) ℂ) :
              Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)) := by
  choose period hSpec using fun j =>
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one (hIrr j) (hRad j)
  choose σ _ _ hGauge₁ hPer₁ using fun j => (hSpec j).exists_isPeriodic_tpGauge
  choose U hFormII _ hGauge₂ _ using fun j => (hPer₁ j).exists_unitary_isIrreducibleFormIIBlock
  let B (j : Fin P.basisCount) : MPTensor α (Fin (P.basisDim j)) := fun i =>
    (U j : Matrix _ _ ℂ)ᴴ * Kraus.tpGauge (P.basis j) (σ j) i * (U j : Matrix _ _ ℂ)
  have hGauge (j) : GaugeEquiv (P.basis j) (B j) := (hGauge₁ j).trans (hGauge₂ j)
  choose X hX using id hGauge
  exact ⟨B, X, hX, ⟨hFormII, fun i j hij h => hNonRep i j hij ((hGauge i).toHetRepeatedBlocks.trans
    (h.trans (hGauge j).toHetRepeatedBlocks.symm))⟩,
    toTensorFromBlocks_eq_globalGaugeOfBlocks_conj P.flatWeight P.flatBasis
      (P.replaceBasis B).flatBasis (dim := P.flatDim) (fun s => X (P.flatIndexEquiv.symm s).1)
      fun s => hX (P.flatIndexEquiv.symm s).1⟩

/-! ## Proposition 2.1: arbitrary-tensor reduction to irreducible form II -/

/-- **Arbitrary-tensor reduction to irreducible form II (Proposition 2.1).**

Every MPS tensor `A` of bond dimension `D`, with no prior canonical-form or block-decomposition
premise, has the same positive-length matrix product vectors as a sector decomposition `P` in
irreducible form II whose total bond dimension is at most `D`.

The proof composes the positive-weight periodic block decomposition
(`exists_periodic_blockDecomposition`), unitary phase-class grouping into a non-repeated
basis (`MPVPhaseClassData.exists_unitary_sectorDecomposition`), and blockwise unitary
fixed-point diagonalization (`exists_unitary_isIrreducibleFormII_replaceBasis`).

Source: `arXiv:1708.00029`, Proposition 2.1 (`thm:irr`, lines 266--271), `eq:bdnr`
(lines 286--305), and irreducible form II (lines 320--332). -/
theorem exists_isIrreducibleFormII_sectorDecomposition {D : ℕ} (A : MPTensor α (Fin D)) :
    ∃ P : SectorDecomposition α,
      P.IsIrreducibleFormII ∧
      P.totalDim ≤ D ∧
      SameMPV₂Pos A P.toTensor := by
  obtain ⟨r, dim, μ, blocks, period, hPer, hμ, _, hSameBlocks, hDimLe⟩ :=
    exists_periodic_blockDecomposition A
  let classes := mpvPhaseClassData blocks
  obtain ⟨ξ, hξ, hTotDim, hSameGroup, -⟩ :=
    classes.exists_unitary_sectorDecomposition μ (fun k => (hμ k).ne') hPer
  let P := classes.toSectorDecomposition μ ξ (fun k => (hμ k).ne') hξ
  obtain ⟨period', hPer'⟩ : ∃ m : Fin P.basisCount → ℕ, ∀ j, IsPeriodic (m j) (P.basis j) :=
    ⟨_, fun j => hPer (classes.repr j)⟩
  have hNonRep (i j) (hij : i ≠ j) : ¬ HetRepeatedBlocks (P.basis i) (P.basis j) :=
    classes.not_hetRepeatedBlocks i j hij
  change P.totalDim = _ at hTotDim
  change SameMPV₂Pos _ P.toTensor at hSameGroup
  clear_value P
  obtain ⟨B, hFormII, -, -, W, hW⟩ :=
    P.exists_unitary_isIrreducibleFormII_replaceBasis hPer' hNonRep
  have hSameDiag : SameMPV₂Pos (P.replaceBasis B).toTensor P.toTensor :=
    sameMPV₂Pos_of_coisometry_reconstruction _ P.toTensor (W.val)ᴴ
      ((congrArg ((W.val)ᴴ * ·) (Matrix.conjTranspose_conjTranspose W.val)).trans
        (Matrix.mem_unitaryGroup_iff'.1 W.property))
      (fun i => (hW i).trans
        (congrArg (· * P.toTensor i * (W.val)ᴴ) (Matrix.conjTranspose_conjTranspose W.val).symm))
  refine ⟨P.replaceBasis B, hFormII, ?_, hSameBlocks.trans (hSameGroup.trans hSameDiag.symm)⟩
  change P.totalDim ≤ D
  exact hTotDim.le.trans hDimLe

/-! ## Fundamental theorems for arbitrary tensors -/

/-- **Arbitrary-tensor proportional fundamental theorem.**

If the matrix product vectors of two tensors `A` and `B` are proportional by nonzero scalars at
every positive length, then `A` and `B` have the vectors of tensors `P` and `Q` in irreducible
form II, of bond dimensions at most `D₁` and `D₂`, whose bases of periodic tensors are matched by a
bijection, equal periods, unit phases and unitary similarities.

Source: `arXiv:1708.00029`, Proposition 2.1 (lines 266--271), irreducible form II
(lines 320--332), and Theorem 3.4 (lines 613--625). -/
theorem fundamentalTheorem_periodic_proportional_arbitrary {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : NonzeroProportionalMPV₂ A B) :
    ∃ (P Q : SectorDecomposition α),
      P.IsIrreducibleFormII ∧ Q.IsIrreducibleFormII ∧
      P.totalDim ≤ D₁ ∧ Q.totalDim ≤ D₂ ∧
      SameMPV₂Pos A P.toTensor ∧ SameMPV₂Pos B Q.toTensor ∧
      ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ)
        (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ),
        (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
        (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
        (∀ j, ‖ξ j‖ = 1) ∧ (∀ j, periodP j = periodQ (perm j)) ∧
        ∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j)) := by
  obtain ⟨P, hP, hDimP, hSameA⟩ := exists_isIrreducibleFormII_sectorDecomposition A
  obtain ⟨Q, hQ, hDimQ, hSameB⟩ := exists_isIrreducibleFormII_sectorDecomposition B
  choose periodP hPerP using fun j => (hP.basis_formII j).exists_isPeriodic
  choose periodQ hPerQ using fun k => (hQ.basis_formII k).exists_isPeriodic
  obtain ⟨perm, ξ, h⟩ := fundamentalTheorem_periodic_proportional_leftCanonical P Q hPerP hPerQ
    hP.pairwise_not_repeated hQ.pairwise_not_repeated <|
      (Filter.eventually_gt_atTop 0).mono fun N hN => by
        obtain ⟨c, hc, hEq⟩ := hProp N hN
        exact ⟨c, hc, fun σ => by rw [← hSameA N hN σ, hEq σ, hSameB N hN σ]⟩
  exact ⟨P, Q, hP, hQ, hDimP, hDimQ, hSameA, hSameB, periodP, periodQ, perm, ξ, hPerP, hPerQ, h⟩

/-- **Arbitrary-tensor equal-case fundamental theorem.**

If two tensors `A` and `B` generate the same matrix product vectors at every positive length, then
they have the vectors of tensors `P` and `Q` in irreducible form II, of bond dimensions at most
`D₁` and `D₂`, whose bases of periodic tensors are matched by a bijection, equal periods, unit
phases and unitary similarities, and for which the matrices `Z` and `Y` of the equal-case theorem
exist with `Y` unitary. In particular `P` and `Q` have equal bond dimensions.

Source: `arXiv:1708.00029`, Proposition 2.1 (lines 266--271), irreducible form II
(lines 320--332), and Theorem 3.8 (lines 643--693). -/
theorem fundamentalTheorem_periodic_equalCase_arbitrary {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (P Q : SectorDecomposition α),
      P.IsIrreducibleFormII ∧ Q.IsIrreducibleFormII ∧
      P.totalDim ≤ D₁ ∧ Q.totalDim ≤ D₂ ∧
      SameMPV₂Pos A P.toTensor ∧ SameMPV₂Pos B Q.toTensor ∧
      ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ)
        (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
        (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
        (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ),
        (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
        (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
        (∀ j, ‖ξ j‖ = 1) ∧ (∀ j, periodP j = periodQ (perm j)) ∧
        (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) ∧
        IsEqualCaseGauge P Q periodP perm ξ z Y Yᴴ := by
  obtain ⟨P, hP, hDimP, hSameA⟩ := exists_isIrreducibleFormII_sectorDecomposition A
  obtain ⟨Q, hQ, hDimQ, hSameB⟩ := exists_isIrreducibleFormII_sectorDecomposition B
  choose periodP hPerP using fun j => (hP.basis_formII j).exists_isPeriodic
  choose periodQ hPerQ using fun k => (hQ.basis_formII k).exists_isPeriodic
  obtain ⟨perm, ξ, z, Y, h⟩ := fundamentalTheorem_periodic_equalCase_leftCanonical P Q hPerP hPerQ
    hP.pairwise_not_repeated hQ.pairwise_not_repeated (hSameA.symm.trans (hSame.trans hSameB))
  exact ⟨P, Q, hP, hQ, hDimP, hDimQ, hSameA, hSameB, periodP, periodQ, perm, ξ, z, Y, hPerP, hPerQ,
    h⟩

end MPSTensor
