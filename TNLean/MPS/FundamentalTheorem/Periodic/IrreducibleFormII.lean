/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Periodic.EqualCaseCanonical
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
* `MPSTensor.UnitaryScalarGaugeEquiv`: unitary similarity carrying a prescribed scalar.
* `MPSTensor.fundamentalTheorem_periodic_proportional_leftCanonical`,
  `MPSTensor.fundamentalTheorem_periodic_proportional_isIrreducibleFormII`, and
  `MPSTensor.fundamentalTheorem_periodic_equalCase_isIrreducibleFormII`: unitary
  proportional and equal-case Fundamental Theorems (Theorems 3.4 and 3.8).
* `MPSTensor.fundamentalTheorem_periodic_proportional_arbitrary` and
  `MPSTensor.fundamentalTheorem_periodic_equalCase_arbitrary`: arbitrary-tensor forms of
  Theorems 3.4 and 3.8 obtained by composing Proposition 2.1 with the irreducible-form-II
  theorems.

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
    (P : SectorDecomposition α) (period : Fin P.basisCount → ℕ)
    (hPer : ∀ j, IsPeriodic (period j) (P.basis j))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j)) :
    ∃ B : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)),
      (P.replaceBasis B).IsIrreducibleFormII ∧
      (∀ j, IsPeriodic (period j) (B j)) ∧
      (∀ j, ∃ U : Matrix.unitaryGroup (Fin (P.basisDim j)) ℂ,
        ∀ i, B j i =
          (U : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)ᴴ * P.basis j i *
            (U : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)) ∧
      (∃ W : Matrix.unitaryGroup (Fin P.totalDim) ℂ,
        ∀ i, (P.replaceBasis B).toTensor i =
          (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * P.toTensor i *
            (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ) ∧
      SameMPV P.toTensor (P.replaceBasis B).toTensor := by
  classical
  choose U hFormII hPerB hGaugeB _ using
    fun j => (hPer j).exists_unitary_isIrreducibleFormIIBlock
  let B : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)) :=
    fun j i =>
      (U j : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)ᴴ * P.basis j i *
        (U j : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)
  have hRepB : ∀ j, HetRepeatedBlocks (P.basis j) (B j) :=
    fun j => (hGaugeB j).toHetRepeatedBlocks
  have hNonRepB : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (B i) (B j) := by
    intro i j hij hRep
    exact hNonRep i j hij ((hRepB i).trans (hRep.trans (hRepB j).symm))
  let Uflat : (s : Fin P.totalCopies) → Matrix.unitaryGroup (Fin (P.flatDim s)) ℂ :=
    fun s => star (U (P.flatIndexEquiv.symm s).1)
  let G : GL (Fin P.totalDim) ℂ := globalGaugeOfBlocks (fun s => unitaryGL (Uflat s))
  have hGmem : (G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Matrix.unitaryGroup (Fin P.totalDim) ℂ :=
    globalGaugeOfBlocks_unitaryGL_mem Uflat
  let W : Matrix.unitaryGroup (Fin P.totalDim) ℂ :=
    ⟨(G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ), hGmem⟩
  have hGinv : ((G⁻¹ : GL (Fin P.totalDim) ℂ) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ := by
    have hWG : (G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
        (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ = 1 := by
      simpa only [W, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hGmem
    calc
      ((G⁻¹ : GL (Fin P.totalDim) ℂ) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)
          = ((G⁻¹ : GL (Fin P.totalDim) ℂ) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
              ((G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
                (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ) := by
            rw [hWG, Matrix.mul_one]
      _ = (((G⁻¹ : GL (Fin P.totalDim) ℂ) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
              (G : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)) *
              (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ := by
            rw [Matrix.mul_assoc]
      _ = (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ := by simp
  have hFlatConj : ∀ (s : Fin P.totalCopies) (i : α),
      (P.replaceBasis B).flatBasis s i =
        (unitaryGL (Uflat s) : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ) *
          P.flatBasis s i *
          (((unitaryGL (Uflat s))⁻¹ : GL (Fin (P.flatDim s)) ℂ) :
            Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ) := by
    intro s i
    rw [unitaryGL_val, unitaryGL_inv_val]
    let j : Fin P.basisCount := (P.flatIndexEquiv.symm s).1
    change B j i =
      ((star (U j) : Matrix.unitaryGroup (Fin (P.basisDim j)) ℂ) :
          Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) *
        P.basis j i *
        ((star (U j) : Matrix.unitaryGroup (Fin (P.basisDim j)) ℂ) :
          Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)ᴴ
    simp only [B, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have hGlobalConj : ∀ i : α,
      (P.replaceBasis B).toTensor i =
        (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * P.toTensor i *
          (W : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)ᴴ := by
    intro i
    have h := toTensorFromBlocks_eq_globalGaugeOfBlocks_conj (α := α) P.flatWeight
      P.flatBasis (P.replaceBasis B).flatBasis (fun s => unitaryGL (Uflat s)) hFlatConj i
    change (P.replaceBasis B).toTensor i =
      (W : Matrix _ _ ℂ) * P.toTensor i * (W : Matrix _ _ ℂ)ᴴ
    rw [← hGinv]
    exact h
  have hGlobalGauge : GaugeEquiv P.toTensor (P.replaceBasis B).toTensor :=
    ⟨G, fun i => by rw [hGinv]; exact hGlobalConj i⟩
  exact ⟨B, ⟨hFormII, hNonRepB⟩, hPerB, fun j => ⟨U j, fun _ => rfl⟩,
    ⟨W, hGlobalConj⟩, hGlobalGauge.sameMPV⟩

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
  classical
  choose period hSpec using fun j =>
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one (hIrr j) (hRad j)
  obtain ⟨B₁, hGauge₁, hPer₁, _⟩ := P.exists_isPeriodic_replaceBasis period hSpec
  have hNonRep₁ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (B₁ i) (B₁ j) := by
    intro i j hij hRep
    exact hNonRep i j hij
      ((hGauge₁ i).toHetRepeatedBlocks.trans (hRep.trans (hGauge₁ j).toHetRepeatedBlocks.symm))
  obtain ⟨B₂, hFormII, -, hUnit₂, -, -⟩ :=
    (P.replaceBasis B₁).exists_unitary_isIrreducibleFormII_replaceBasis period hPer₁ hNonRep₁
  have hReplaceEq : (P.replaceBasis B₁).replaceBasis B₂ = P.replaceBasis B₂ := rfl
  have hGauge₂ : ∀ j, GaugeEquiv (B₁ j) (B₂ j) := fun j => by
    obtain ⟨U, hU⟩ := hUnit₂ j
    let U' : Matrix.unitaryGroup (Fin (P.basisDim j)) ℂ := U
    refine ⟨unitaryGL (star U'), fun i => ?_⟩
    rw [unitaryGL_val, unitaryGL_inv_val]
    have hUi : B₂ j i = (U' : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)ᴴ * B₁ j i *
        (U' : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) := hU i
    simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hUi
  choose X hX using fun j => (hGauge₁ j).trans (hGauge₂ j)
  refine ⟨B₂, X, hX, hReplaceEq ▸ hFormII, fun i => ?_⟩
  exact toTensorFromBlocks_eq_globalGaugeOfBlocks_conj (α := α) P.flatWeight
    P.flatBasis (P.replaceBasis B₂).flatBasis (dim := P.flatDim)
    (fun s => X (P.flatIndexEquiv.symm s).1)
    (fun s i => hX (P.flatIndexEquiv.symm s).1 i) i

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
  classical
  obtain ⟨r, dim, μ, blocks, period, hPer, hμ, _, hSameBlocks, hDimLe⟩ :=
    exists_periodic_blockDecomposition A
  have hμNe : ∀ k, μ k ≠ 0 := fun k => ne_of_gt (hμ k)
  let classes := mpvPhaseClassData blocks
  obtain ⟨ξ, hξ, hTotDim, hPer₀, hNonRep₀, _, hSameGroup, _⟩ :=
    classes.exists_unitary_sectorDecomposition μ hμNe period hPer
  let P₀ : SectorDecomposition α := classes.toSectorDecomposition μ ξ hμNe hξ
  obtain ⟨B, hFormII, -, -, -, hSameDiag⟩ :=
    P₀.exists_unitary_isIrreducibleFormII_replaceBasis
      (fun j => period (classes.repr j)) hPer₀ hNonRep₀
  refine ⟨P₀.replaceBasis B, hFormII, ?_, ?_⟩
  · change P₀.totalDim ≤ D
    exact hTotDim.le.trans hDimLe
  · exact hSameBlocks.trans (hSameGroup.trans hSameDiag.toSameMPV₂Pos)

/-! ## Unitary Fundamental Theorems (Theorems 3.4 and 3.8) -/

/-- The two tensors have equal bond dimension and, after that identification, the matrices of
the first are the prescribed scalar `ζ` times a unitary conjugate of those of the second.

Source: `arXiv:1708.00029`, line 332 and line 625 (unitarity of the gauge similarity for
trace-preserving blocks and irreducible form II). -/
def UnitaryScalarGaugeEquiv {D₁ D₂ : ℕ} (ζ : ℂ)
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) : Prop :=
  ∃ (h : D₁ = D₂) (U : Matrix.unitaryGroup (Fin D₂) ℂ),
    ∀ i, (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) A) i =
      ζ • ((U : Matrix (Fin D₂) (Fin D₂) ℂ) * B i *
        (U : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ)

/-- Upgrading a scalar similarity between two left-canonical irreducible tensors to a unitary
similarity with the same scalar. -/
private theorem unitaryScalarGaugeEquiv_of_scalarGaugeEquiv
    {D₁ D₂ : ℕ} {ζ : ℂ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hD₁ : D₁ ≠ 0) (hIrrA : Kraus.IsIrreducibleFamily A) (hLeftA : IsLeftCanonical A)
    (hIrrB : Kraus.IsIrreducibleFamily B) (hLeftB : IsLeftCanonical B)
    (hζ : ζ ≠ 0) (h : ScalarGaugeEquiv ζ A B) :
    UnitaryScalarGaugeEquiv ζ A B := by
  obtain ⟨hd, X, hX⟩ := h
  subst hd
  let : NeZero D₁ := ⟨hD₁⟩
  obtain ⟨U, -, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
    X ζ hζ hX hLeftB hLeftA hIrrB hIrrA
  exact ⟨rfl, U, hU⟩

/-- **Proportional Fundamental Theorem with unitary gauge (trace-preserving blocks).**

Let two non-repeated sector decompositions have irreducible, trace-preserving
(left-canonical) basis blocks of positive bond dimension. If their assembled tensors generate
nonzero-proportional matrix product vectors at every positive length, then the blocks carry
derived periods, the two bases match bijectively with equal periods, and each matched pair is
related by a unit-modulus phase and a **unitary** similarity.

Source: `arXiv:1708.00029`, Theorem 3.4 (`thm:bd`, lines 613--625) and line 332. -/
theorem fundamentalTheorem_periodic_proportional_leftCanonical
    (P Q : SectorDecomposition α)
    (hIrrP : ∀ j, Kraus.IsIrreducibleFamily (P.basis j))
    (hLeftP : ∀ j, IsLeftCanonical (P.basis j))
    (hDimP : ∀ j, 0 < P.basisDim j)
    (hIrrQ : ∀ k, Kraus.IsIrreducibleFamily (Q.basis k))
    (hLeftQ : ∀ k, IsLeftCanonical (Q.basis k))
    (hDimQ : ∀ k, 0 < Q.basisDim k)
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : NonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
      (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
      (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
      ∃ (_hCount : P.basisCount = Q.basisCount)
        (perm : Fin P.basisCount ≃ Fin Q.basisCount)
        (ξ : Fin P.basisCount → ℂ),
        (∀ j, ‖ξ j‖ = 1) ∧
        (∀ j, periodP j = periodQ (perm j)) ∧
        (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) := by
  classical
  have hPerExP : ∀ j, ∃ m, IsPeriodic m (P.basis j) := fun j => by
    let : NeZero (P.basisDim j) := ⟨Nat.ne_of_gt (hDimP j)⟩
    exact exists_isPeriodic_of_irreducible_of_isLeftCanonical (P.basis j) (hIrrP j) (hLeftP j)
  have hPerExQ : ∀ k, ∃ m, IsPeriodic m (Q.basis k) := fun k => by
    let : NeZero (Q.basisDim k) := ⟨Nat.ne_of_gt (hDimQ k)⟩
    exact exists_isPeriodic_of_irreducible_of_isLeftCanonical (Q.basis k) (hIrrQ k) (hLeftQ k)
  choose periodP hPerP using hPerExP
  choose periodQ hPerQ using hPerExQ
  obtain ⟨hCount, perm, hMatch⟩ :=
    fundamentalTheorem_periodic_proportional_sectorDecomposition P Q periodP periodQ
      (fun j => (hPerP j).isSpectrallyPeriodic) (fun k => (hPerQ k).isSpectrallyPeriodic)
      hNonRepP hNonRepQ hProp
  have hUnit : ∀ j, ∃ (ξ : ℂ), ‖ξ‖ = 1 ∧
      UnitaryScalarGaugeEquiv ξ (P.basis j) (Q.basis (perm j)) := fun j => by
    obtain ⟨hd, ξ, U, hξ, hU⟩ :=
      exists_unitary_conj_of_isPeriodic_of_hetRepeatedBlocks
        (hPerP j) (hPerQ (perm j)) (hMatch j).2
    exact ⟨ξ, hξ, hd, U, hU⟩
  choose ξ hξ hUnitRel using hUnit
  exact ⟨periodP, periodQ, hPerP, hPerQ, hCount, perm, ξ, hξ, fun j => (hMatch j).1, hUnitRel⟩

/-- **Proportional Fundamental Theorem in irreducible form II.**

If two sector decompositions in irreducible form II generate nonzero-proportional matrix
product vectors at every positive length, then their bases of periodic tensors match
bijectively with equal derived periods and unitary blockwise similarities up to unit phases.

Source: `arXiv:1708.00029`, Theorem 3.4 (`thm:bd`, lines 613--625) and line 332. -/
theorem fundamentalTheorem_periodic_proportional_isIrreducibleFormII
    (P Q : SectorDecomposition α)
    (hP : P.IsIrreducibleFormII) (hQ : Q.IsIrreducibleFormII)
    (hProp : NonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
      (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
      (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
      ∃ (_hCount : P.basisCount = Q.basisCount)
        (perm : Fin P.basisCount ≃ Fin Q.basisCount)
        (ξ : Fin P.basisCount → ℂ),
        (∀ j, ‖ξ j‖ = 1) ∧
        (∀ j, periodP j = periodQ (perm j)) ∧
        (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) :=
  fundamentalTheorem_periodic_proportional_leftCanonical P Q
    (fun j => (hP.basis_formII j).irreducible)
    (fun j => (hP.basis_formII j).leftCanonical)
    (fun j => Nat.pos_of_ne_zero (hP.basis_formII j).bondDim_ne_zero)
    (fun k => (hQ.basis_formII k).irreducible)
    (fun k => (hQ.basis_formII k).leftCanonical)
    (fun k => Nat.pos_of_ne_zero (hQ.basis_formII k).bondDim_ne_zero)
    hP.pairwise_not_repeated hQ.pairwise_not_repeated hProp

/-- **Equal-case Fundamental Theorem in irreducible form II.**

If two sector decompositions in irreducible form II generate the same matrix product vectors
at every positive length, then their derived periods and bases match bijectively by **unitary**
blockwise similarities carrying unit-modulus phases `ξ j`, their multiplicity matrices match
up to permutations and blockwise `m_j`-th-root-of-unity diagonal gauges `Z_j`, their total
bond dimensions coincide, and the global intertwining similarity `Y` in
`Z A^i = Y B^i Yᴴ` is **unitary**.

Source: `arXiv:1708.00029`, Theorem 3.8 (`thm:bdequal`, lines 643--693) and line 332. -/
theorem fundamentalTheorem_periodic_equalCase_isIrreducibleFormII
    (P Q : SectorDecomposition α)
    (hP : P.IsIrreducibleFormII) (hQ : Q.IsIrreducibleFormII)
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
      (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
      (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
      ∃ (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
        (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ),
        (∀ j, ‖ξ j‖ = 1) ∧
        (∀ j, periodP j = periodQ (perm j)) ∧
        (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) ∧
        (∀ j, Matrix.diagonal (z j) ^ periodP j = 1) ∧
        (∀ j, ∃ (_hCopies : P.copies j = Q.copies (perm j))
                (τ : Fin (P.copies j) ≃ Fin (Q.copies (perm j))),
              Matrix.diagonal (z j) * Matrix.diagonal (fun q => ξ j * P.weight j q) =
                Matrix.diagonal (fun q => Q.weight (perm j) (τ q))) ∧
        P.totalDim = Q.totalDim ∧
        ∃ Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ,
          Y * Yᴴ = 1 ∧ Yᴴ * Y = 1 ∧
          blockScalarMatrix P.flatDim (P.flatCopyScalar z) ^
            (Finset.univ.lcm periodP) = 1 ∧
          (∀ i : α,
            blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
              P.toTensor i * blockScalarMatrix P.flatDim (P.flatCopyScalar z)) ∧
          (∀ i : α,
            blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
              Y * Q.toTensor i * Yᴴ) ∧
          SameMPV₂Pos P.toTensor
            (fun i =>
              blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i) := by
  classical
  choose periodP hPerP using fun j => (hP.basis_formII j).exists_isPeriodic
  choose periodQ hPerQ using fun k => (hQ.basis_formII k).exists_isPeriodic
  obtain ⟨perm, ξ, z, hξ, hPeriodEq, hScalar, -, hZdiag, hBlock,
      Y, Y', hYY', hY'Y, hAdj, hZLpow, hZcomm, hZconj, hZsame⟩ :=
    fundamentalTheorem_periodic_equalCase_sectorDecomposition P Q periodP periodQ
      hPerP hPerQ hP.pairwise_not_repeated hQ.pairwise_not_repeated hSame
  have hUnitScalar : ∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j)) :=
    fun j => unitaryScalarGaugeEquiv_of_scalarGaugeEquiv
      (hP.basis_formII j).bondDim_ne_zero
      (hP.basis_formII j).irreducible (hP.basis_formII j).leftCanonical
      (hQ.basis_formII (perm j)).irreducible (hQ.basis_formII (perm j)).leftCanonical
      (Complex.ne_zero_of_norm_eq_one (hξ j)) (hScalar j)
  have hBlock' := hBlock
  choose _hCopies τ _ using hBlock'
  have hDimEq : ∀ j, P.basisDim j = Q.basisDim (perm j) := fun j => (hUnitScalar j).1
  have hTotalDim : P.totalDim = Q.totalDim :=
    (SectorDecomposition.totalDim_eq_of_match (P := Q) (Q := P) perm
      (fun j => (hDimEq j).symm) τ).symm
  subst hAdj
  exact ⟨periodP, periodQ, hPerP, hPerQ, perm, ξ, z, hξ, hPeriodEq, hUnitScalar, hZdiag,
    hBlock, hTotalDim, Y, hYY', hY'Y, hZLpow, hZcomm, hZconj, hZsame⟩

/-! ## Arbitrary-tensor Fundamental Theorems (Proposition 2.1 + Theorems 3.4 and 3.8) -/

/-- **Arbitrary-tensor proportional Fundamental Theorem.**

Given any two MPS tensors `A` and `B` of arbitrary bond dimensions `D₁` and `D₂` whose
positive-length matrix product vectors are nonzero-proportional, there exist sector
decompositions `P` and `Q` in irreducible form II with `P.totalDim ≤ D₁`, `Q.totalDim ≤ D₂`,
`SameMPV₂Pos A P.toTensor`, and `SameMPV₂Pos B Q.toTensor`, whose bases of periodic tensors
match bijectively with equal derived periods and unitary blockwise similarities up to unit
phases.

Source: `arXiv:1708.00029`, Proposition 2.1 (lines 266--271), irreducible form II
(lines 320--332), and Theorem 3.4 (lines 613--625). -/
theorem fundamentalTheorem_periodic_proportional_arbitrary {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : NonzeroProportionalMPV₂ A B) :
    ∃ (P Q : SectorDecomposition α),
      P.IsIrreducibleFormII ∧ Q.IsIrreducibleFormII ∧
      P.totalDim ≤ D₁ ∧ Q.totalDim ≤ D₂ ∧
      SameMPV₂Pos A P.toTensor ∧ SameMPV₂Pos B Q.toTensor ∧
      ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
        (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
        (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
        ∃ (_hCount : P.basisCount = Q.basisCount)
          (perm : Fin P.basisCount ≃ Fin Q.basisCount)
          (ξ : Fin P.basisCount → ℂ),
          (∀ j, ‖ξ j‖ = 1) ∧
          (∀ j, periodP j = periodQ (perm j)) ∧
          (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) := by
  obtain ⟨P, hP, hDimP, hSameA⟩ := exists_isIrreducibleFormII_sectorDecomposition A
  obtain ⟨Q, hQ, hDimQ, hSameB⟩ := exists_isIrreducibleFormII_sectorDecomposition B
  have hPropPQ : NonzeroProportionalMPV₂ P.toTensor Q.toTensor := by
    intro N hN
    obtain ⟨c, hc, hEq⟩ := hProp N hN
    exact ⟨c, hc, fun σ => by rw [← hSameA N hN σ, hEq σ, hSameB N hN σ]⟩
  exact ⟨P, Q, hP, hQ, hDimP, hDimQ, hSameA, hSameB,
    fundamentalTheorem_periodic_proportional_isIrreducibleFormII P Q hP hQ hPropPQ⟩

/-- **Arbitrary-tensor equal-case Fundamental Theorem.**

Given any two MPS tensors `A` and `B` of arbitrary bond dimensions `D₁` and `D₂` generating the
same positive-length matrix product vectors, there exist sector decompositions `P` and `Q` in
irreducible form II with `P.totalDim ≤ D₁`, `Q.totalDim ≤ D₂`, `SameMPV₂Pos A P.toTensor`,
`SameMPV₂Pos B Q.toTensor`, and `P.totalDim = Q.totalDim`, satisfying the full unitary
equal-case classification (derived equal periods, unitary blockwise matching, blockwise
root-of-unity multiplicity gauges `Z_j`, and global unitary intertwining `Z P^i = Y Q^i Yᴴ`).

Source: `arXiv:1708.00029`, Proposition 2.1 (lines 266--271), irreducible form II
(lines 320--332), and Theorem 3.8 (lines 643--693). -/
theorem fundamentalTheorem_periodic_equalCase_arbitrary {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (P Q : SectorDecomposition α),
      P.IsIrreducibleFormII ∧ Q.IsIrreducibleFormII ∧
      P.totalDim ≤ D₁ ∧ Q.totalDim ≤ D₂ ∧
      SameMPV₂Pos A P.toTensor ∧ SameMPV₂Pos B Q.toTensor ∧
      ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
        (∀ j, IsPeriodic (periodP j) (P.basis j)) ∧
        (∀ k, IsPeriodic (periodQ k) (Q.basis k)) ∧
        ∃ (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
          (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ),
          (∀ j, ‖ξ j‖ = 1) ∧
          (∀ j, periodP j = periodQ (perm j)) ∧
          (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) ∧
          (∀ j, Matrix.diagonal (z j) ^ periodP j = 1) ∧
          (∀ j, ∃ (_hCopies : P.copies j = Q.copies (perm j))
                  (τ : Fin (P.copies j) ≃ Fin (Q.copies (perm j))),
                Matrix.diagonal (z j) * Matrix.diagonal (fun q => ξ j * P.weight j q) =
                  Matrix.diagonal (fun q => Q.weight (perm j) (τ q))) ∧
          P.totalDim = Q.totalDim ∧
          ∃ Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ,
            Y * Yᴴ = 1 ∧ Yᴴ * Y = 1 ∧
            blockScalarMatrix P.flatDim (P.flatCopyScalar z) ^
              (Finset.univ.lcm periodP) = 1 ∧
            (∀ i : α,
              blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
                P.toTensor i * blockScalarMatrix P.flatDim (P.flatCopyScalar z)) ∧
            (∀ i : α,
              blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
                Y * Q.toTensor i * Yᴴ) ∧
            SameMPV₂Pos P.toTensor
              (fun i =>
                blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i) := by
  obtain ⟨P, hP, hDimP, hSameA⟩ := exists_isIrreducibleFormII_sectorDecomposition A
  obtain ⟨Q, hQ, hDimQ, hSameB⟩ := exists_isIrreducibleFormII_sectorDecomposition B
  have hSamePQ : SameMPV₂Pos P.toTensor Q.toTensor :=
    hSameA.symm.trans (hSame.trans hSameB)
  exact ⟨P, Q, hP, hQ, hDimP, hDimQ, hSameA, hSameB,
    fundamentalTheorem_periodic_equalCase_isIrreducibleFormII P Q hP hQ hSamePQ⟩

end MPSTensor
