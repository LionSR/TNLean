/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClasses
import TNLean.MPS.FundamentalTheorem.Periodic.Proportional
import TNLean.MPS.FundamentalTheorem.Periodic.WeightEquiv
import TNLean.MPS.Tensor.DirectSum.MatchedBlocks
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# The fundamental theorem for tensors in irreducible form, equal case

Two tensors in irreducible form that generate the same matrix product vectors have equivalent
bases of periodic tensors, by the proportional case. Comparing coefficients at the multiples of the
period of a block shows that the sums of the powers of its multiplicities agree there, so the
multiplicities of matched blocks agree up to a permutation and roots of unity. The roots of unity
form a matrix `Z` commuting with the first tensor, and the permutations and the similarities of the
blocks form one similarity `Y` with `Z A^i = Y B^i Y⁻¹`.

## Main definitions

* `blockScalarMatrix`, `SectorDecomposition.multiplicityGauge`: the matrices `⊕_k z_k 1` and
  `Z = ⊕_j Z_j ⊗ 1`.
* `IsEqualCaseGauge`: the relations between the multiplicities and between the two tensors in the
  conclusion of the theorem.

## Main results

* `SectorDecomposition.exists_isEqualCaseGauge`: the matrices `Z` and `Y`, from the similarities of
  matched blocks.
* `fundamentalTheorem_periodic_equalCase_irreducibleForm`: the source theorem, over irreducible
  blocks of spectral radius one, with the periods derived.
* `fundamentalTheorem_periodic_equalCase_leftCanonical`: the version for trace-preserving blocks,
  where `Y` is unitary.

## Reference

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, theorem `thm:bdequal`, lines 643--693.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

/-! ## The multiplicity gauge -/

/-- The matrix `⊕_k z_k 1_{D_k}` on the bond space of a direct sum.

Source: arXiv:1708.00029, line 653. -/
def blockScalarMatrix (dim : Fin r → ℕ) (z : Fin r → ℂ) :
    Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ :=
  Matrix.diagonal fun x => z (finSigmaFinEquiv.symm x).1

/-- Multiplying a block-diagonal tensor on the left by a block-scalar matrix
rescales the block weights. -/
theorem blockScalarMatrix_mul_toTensorFromBlocks
    (z μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (i : α) :
    blockScalarMatrix dim z * toTensorFromBlocks (μ := μ) A i =
      toTensorFromBlocks (μ := fun k => z k * μ k) A i := by
  ext x y
  simp [blockScalarMatrix, toTensorFromBlocks, Matrix.diagonal_mul, Matrix.blockDiagonal'_apply,
    mul_assoc]

/-- Multiplying a block-diagonal tensor on the right by a block-scalar matrix
rescales the block weights in the same way. -/
theorem toTensorFromBlocks_mul_blockScalarMatrix
    (z μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (i : α) :
    toTensorFromBlocks (μ := μ) A i * blockScalarMatrix dim z =
      toTensorFromBlocks (μ := fun k => z k * μ k) A i := by
  ext x y
  obtain ⟨⟨k, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  by_cases h : k = l
  · subst h
    simp [blockScalarMatrix, toTensorFromBlocks, Matrix.mul_diagonal, mul_comm, mul_left_comm]
  · simp [blockScalarMatrix, toTensorFromBlocks, Matrix.mul_diagonal, Matrix.blockDiagonal'_apply,
      h]

/-- The matrix `Z = ⊕_j Z_j ⊗ 1_{D_j}`, where `Z_j` is the diagonal matrix of the `z_{j,q}`.

Source: arXiv:1708.00029, line 653. -/
noncomputable def SectorDecomposition.multiplicityGauge (P : SectorDecomposition α)
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) :
    Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
  blockScalarMatrix P.flatDim fun s => z (P.flatIndexEquiv.symm s).1 (P.flatIndexEquiv.symm s).2

theorem SectorDecomposition.multiplicityGauge_mul_toTensor (P : SectorDecomposition α)
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) (i : α) :
    P.multiplicityGauge z * P.toTensor i =
      toTensorFromBlocks (μ := fun s => z (P.flatIndexEquiv.symm s).1 (P.flatIndexEquiv.symm s).2 *
        P.flatWeight s) P.flatBasis i :=
  blockScalarMatrix_mul_toTensorFromBlocks _ P.flatWeight P.flatBasis i

/-- Phases whose orders divide the periods of the blocks do not change the vectors of a weighted
direct sum: at a length divisible by the period the phase contributes the factor one, and at any
other length the block generates the zero vector.

Source: arXiv:1708.00029, `thm:bdequal`, lines 655 and 661--663. -/
theorem sameMPV_toTensorFromBlocks_of_pow_period_eq_one [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (μ : Fin r → ℂ) {c : Fin r → ℂ}
    {period : Fin r → ℕ} (hPer : ∀ k, IsSpectrallyPeriodic (period k) (A k))
    (hc : ∀ k, c k ^ period k = 1) :
    SameMPV (toTensorFromBlocks μ A) (toTensorFromBlocks (fun k => c k * μ k) A) := by
  intro N σ
  rw [mpv_toTensorFromBlocks_eq_sum, mpv_toTensorFromBlocks_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hN : period k ∣ N
  · obtain ⟨n, rfl⟩ := hN
    rw [mul_pow, pow_mul (c k), hc, one_pow, one_mul]
  · rw [(hPer k).mpv_eq_zero_of_not_dvd hN σ, smul_zero, smul_zero]

/-- **The relations of the equal case.** Two tensors
`A^i = ⊕_j R_j ⊗ A_j^i` and `B^i = ⊕_k S_k ⊗ B_k^i`, with the blocks matched by a bijection `π` and
phases `ξ_j`, are related by the roots of unity `z_{j,q}` and by the similarity `(Y, Y')`.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 646--656. The source absorbs the phase `ξ_j`
of the matched blocks into `S_j` (lines 667--671); here it is written on the other side of the
relation between the multiplicities. It is not a root of unity in general: consider blocks of
period one with `B_j = e^{iθ} A_j`. -/
structure IsEqualCaseGauge (P Q : SectorDecomposition α) (period : Fin P.basisCount → ℕ)
    (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
    (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ)
    (Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ) : Prop where
  /-- `Z_j ^ m_j = 1`. -/
  pow_period : ∀ j q, z j q ^ period j = 1
  /-- `Z_j (ξ_j R_j) = S_{π(j)}` after a reordering of the diagonal entries of `S_{π(j)}`. -/
  weight : ∀ j, ∃ τ : Fin (P.copies j) ≃ Fin (Q.copies (perm j)),
    ∀ q, z j q * (ξ j * P.weight j q) = Q.weight (perm j) (τ q)
  /-- `Y` is invertible with inverse `Y'`. -/
  mul_inv : Y * Y' = 1
  /-- `Y'` is a left inverse of `Y`. -/
  inv_mul : Y' * Y = 1
  /-- `Z A^i = Y B^i Y⁻¹`. -/
  conj : ∀ i, P.multiplicityGauge z * P.toTensor i = Y * Q.toTensor i * Y'
  /-- `[A^i, Z] = 0`. -/
  comm : ∀ i, P.multiplicityGauge z * P.toTensor i = P.toTensor i * P.multiplicityGauge z
  /-- `Z` has order dividing the least common multiple of the periods. -/
  pow_lcm : P.multiplicityGauge z ^ Finset.univ.lcm period = 1
  /-- `V(A) = V(Z A)`. -/
  sameMPV : SameMPV P.toTensor fun i => P.multiplicityGauge z * P.toTensor i

variable [Fintype α]

/-! ## Comparison of the multiplicities -/

/-- **Comparison of coefficients.** Let the basis tensors of two tensors in irreducible form be
matched up to phases `ξ_j`. At every large length `N` at which `V(A) = c V(B)`, the multiplicities
of matched blocks whose period divides `N` satisfy `ξ_j^N tr R_j^N = c tr S_{π(j)}^N`. The scalar
`c` is the same for all blocks.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 672--680, for `c = 1`; arXiv:1606.00608,
Appendix MPV, lines 1187--1188, for normal tensors. -/
theorem SectorDecomposition.exists_forall_coeff_eq_of_matched_basis
    {P Q : SectorDecomposition α} {period : Fin P.basisCount → ℕ}
    (hPer : ∀ j, IsSpectrallyPeriodic (period j) (P.basis j))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (perm : Fin P.basisCount ≃ Fin Q.basisCount) {ξ : Fin P.basisCount → ℂ} (hξ : ∀ j, ‖ξ j‖ = 1)
    (hBasis : ∀ j, ScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : ℂ, (∀ σ : Fin N → α, mpv P.toTensor σ = c * mpv Q.toTensor σ) →
      ∀ j, period j ∣ N → ξ j ^ N * P.coeff N j = c * Q.coeff N (perm j) := by
  obtain ⟨N₀, h⟩ := exists_forall_coeff_eq_zero_of_isSpectrallyPeriodic P.basis hPer hNonRep
  refine ⟨N₀, fun N hN c hc j hj => ?_⟩
  have hξN (j) : ξ j ^ N ≠ 0 := pow_ne_zero N (Complex.ne_zero_of_norm_eq_one (hξ j))
  have h0 := h N hN (fun j => P.coeff N j - c * Q.coeff N (perm j) / ξ j ^ N) (fun σ => ?_) j hj
  · rw [sub_eq_zero.1 h0, mul_div_cancel₀ _ (hξN j)]
  · have hs := hc σ
    rw [P.mpv_toTensor_eq_sum_coeff, Q.mpv_toTensor_eq_sum_coeff,
      ← Equiv.sum_comp perm fun k => Q.coeff N k * mpv (Q.basis k) σ, Finset.mul_sum] at hs
    simp only [sub_mul, Finset.sum_sub_distrib, hs, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hBasis j).mpv_eq, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hξN j)]

/-- **The multiplicity gauge and the global similarity.** Let the blocks of two tensors in
irreducible form be matched by a bijection, phases `ξ_j` and similarities `X_j`, and let the
tensors generate the same vectors. Then the multiplicities of matched blocks agree up to a
reordering and roots of unity of order the period, and these roots of unity and the matrices `X_j`
assemble to matrices `Z` and `Y` with `Z A^i = Y B^i Y⁻¹`. If every `X_j` is unitary, so is `Y`.

Source: arXiv:1708.00029, proof of theorem `thm:bdequal`, lines 672--690. -/
theorem SectorDecomposition.exists_isEqualCaseGauge
    {P Q : SectorDecomposition α} {period : Fin P.basisCount → ℕ}
    (hPer : ∀ j, IsSpectrallyPeriodic (period j) (P.basis j))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (perm : Fin P.basisCount ≃ Fin Q.basisCount) {ξ : Fin P.basisCount → ℂ} (hξ : ∀ j, ‖ξ j‖ = 1)
    (X : ∀ j, Matrix (Fin (P.basisDim j)) (Fin (Q.basisDim (perm j))) ℂ)
    (X' : ∀ j, Matrix (Fin (Q.basisDim (perm j))) (Fin (P.basisDim j)) ℂ)
    (hXX' : ∀ j, X j * X' j = 1) (hX'X : ∀ j, X' j * X j = 1)
    (hrel : ∀ j i, P.basis j i = ξ j • (X j * Q.basis (perm j) i * X' j))
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
      (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ)
      (Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ),
      IsEqualCaseGauge P Q period perm ξ z Y Y' ∧ ((∀ j, X' j = (X j)ᴴ) → Y' = Yᴴ) := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_coeff_eq_of_matched_basis hPer hNonRep perm hξ
    fun j => ⟨X j, X' j, hXX' j, hX'X j, hrel j⟩
  have hξ₀ (j) : ξ j ≠ 0 := Complex.ne_zero_of_norm_eq_one (hξ j)
  choose τ hτ using fun j => matched_sector_weight_pow_equiv_of_period_multiple (P := Q) (Q := P)
    (perm j) j (period j) (hξ₀ j) (n₀ := N₀) fun n hn => by
      have hN := hn.le.trans (Nat.le_mul_of_pos_left n (hPer j).period_pos)
      simpa using (hN₀ (period j * n) hN 1 (by simpa using hSame _ (Nat.mul_pos
        (hPer j).period_pos (Nat.zero_lt_of_lt hn))) j (dvd_mul_right _ _)).symm
  have hne (j) (q : Fin (P.copies j)) : ξ j * P.weight j q ≠ 0 :=
    mul_ne_zero (hξ₀ j) (P.weight_ne_zero j q)
  let z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ := fun j q =>
    Q.weight (perm j) (τ j q) / (ξ j * P.weight j q)
  have hz (j) (q : Fin (P.copies j)) :
      z j q * (ξ j * P.weight j q) = Q.weight (perm j) (τ j q) :=
    div_mul_cancel₀ _ (hne j q)
  have hzm (j) (q : Fin (P.copies j)) : z j q ^ period j = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hne j q)), mul_pow, hτ, ← mul_pow,
      mul_inv_cancel_left₀ (hξ₀ j)]
  obtain ⟨Y, Y', hYY', hY'Y, hYu, hY⟩ := exists_conj_toTensor_of_matched perm τ
    (fun j q => z j q * P.weight j q) X X' hXX' hX'X fun j q i => by
      rw [hrel, smul_smul, ← hz, mul_assoc, mul_comm (P.weight j q)]
  refine ⟨z, Y, Y', ⟨hzm, fun j => ⟨τ j, hz j⟩, hYY', hY'Y,
    fun i => (P.multiplicityGauge_mul_toTensor z i).trans (hY i),
    fun i => (P.multiplicityGauge_mul_toTensor z i).trans
      (toTensorFromBlocks_mul_blockScalarMatrix _ P.flatWeight P.flatBasis i).symm, ?_, ?_⟩, hYu⟩
  · rw [SectorDecomposition.multiplicityGauge, blockScalarMatrix, Matrix.diagonal_pow,
      Matrix.diagonal_eq_one]
    funext x
    obtain ⟨n, hn⟩ := Finset.dvd_lcm (f := period)
      (Finset.mem_univ (P.flatIndexEquiv.symm (finSigmaFinEquiv.symm x).1).1)
    rw [Pi.pow_apply, hn, pow_mul, hzm, one_pow, Pi.one_apply]
  · rw [funext (P.multiplicityGauge_mul_toTensor z)]
    exact sameMPV_toTensorFromBlocks_of_pow_period_eq_one P.flatBasis P.flatWeight
      (fun s => hPer (P.flatIndexEquiv.symm s).1) fun s => hzm _ _

/-! ## The fundamental theorem -/

/-- **Fundamental theorem for matrix product states, proportional case, for trace-preserving
blocks.** The bases of two tensors with pairwise non-repeated left-canonical periodic blocks and
proportional matrix product vectors are matched by a bijection, equal periods, unit phases and
unitary similarities.

Source: arXiv:1708.00029, theorem `thm:bd`, lines 613--623, and line 625. -/
theorem fundamentalTheorem_periodic_proportional_leftCanonical
    (P Q : SectorDecomposition α) {periodP : Fin P.basisCount → ℕ} {periodQ : Fin Q.basisCount → ℕ}
    (hPerP : ∀ j, IsPeriodic (periodP j) (P.basis j))
    (hPerQ : ∀ k, IsPeriodic (periodQ k) (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ),
      (∀ j, ‖ξ j‖ = 1) ∧ (∀ j, periodP j = periodQ (perm j)) ∧
      ∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j)) := by
  obtain ⟨perm, h⟩ := fundamentalTheorem_periodic_proportional_sectorDecomposition P Q
    periodP periodQ (fun j => (hPerP j).isSpectrallyPeriodic)
    (fun k => (hPerQ k).isSpectrallyPeriodic) hNonRepP hNonRepQ hProp
  choose ξ hξ hU using fun j => (h j).2.exists_unitaryScalarGaugeEquiv (hPerP j) (hPerQ (perm j))
  exact ⟨perm, ξ, hξ, fun j => (h j).1, hU⟩

/-- **Fundamental theorem for matrix product states, equal case, for trace-preserving blocks.**

Let two tensors `A^i = ⊕_j R_j ⊗ A_j^i` and `B^i = ⊕_k S_k ⊗ B_k^i`, with pairwise non-repeated
left-canonical periodic blocks, generate the same matrix product vectors at every positive length.
Then the blocks are matched by a bijection, equal periods, unit phases and unitary similarities,
and the multiplicity gauge `Z` and the similarity `Y` of the source theorem exist with `Y` unitary.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 643--693, with the trace-preserving
normalization of `eq:unital`, line 316, and the unitary similarity of lines 332 and 625, as used at
lines 747--756. Irreducible form II requires in addition that the fixed points be diagonal, which is
not needed. The source theorem is `fundamentalTheorem_periodic_equalCase_irreducibleForm`. -/
theorem fundamentalTheorem_periodic_equalCase_leftCanonical
    (P Q : SectorDecomposition α) {periodP : Fin P.basisCount → ℕ} {periodQ : Fin Q.basisCount → ℕ}
    (hPerP : ∀ j, IsPeriodic (periodP j) (P.basis j))
    (hPerQ : ∀ k, IsPeriodic (periodQ k) (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
      (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
      (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ),
      (∀ j, ‖ξ j‖ = 1) ∧ (∀ j, periodP j = periodQ (perm j)) ∧
      (∀ j, UnitaryScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) ∧
      IsEqualCaseGauge P Q periodP perm ξ z Y Yᴴ := by
  obtain ⟨perm, ξ, hξ, hper, hU⟩ := fundamentalTheorem_periodic_proportional_leftCanonical P Q
    hPerP hPerQ hNonRepP hNonRepQ
    ((Filter.eventually_gt_atTop 0).mono hSame.toNonzeroProportionalMPV₂)
  choose U hU₁ hU₂ hrel using id hU
  obtain ⟨z, Y, Y', hY, hYu⟩ := SectorDecomposition.exists_isEqualCaseGauge
    (fun j => (hPerP j).isSpectrallyPeriodic) hNonRepP perm
    hξ U (fun j => (U j)ᴴ) hU₁ hU₂ hrel hSame
  obtain rfl := hYu fun _ => rfl
  exact ⟨perm, ξ, z, Y, hξ, hper, hU, hY⟩

/-- **Fundamental theorem for matrix product states, equal case.**

Let two tensors `A^i = ⊕_j R_j ⊗ A_j^i` and `B^i = ⊕_k S_k ⊗ B_k^i` be in irreducible form, with
pairwise non-repeated irreducible blocks of spectral radius one and `R_j`, `S_k` diagonal with
nonzero entries. If they generate the same matrix product vectors at every positive length, then
the blocks are periodic and are matched by a bijection `π`, with equal periods and
`A_j^i = ξ_j X_j B_{π(j)}^i X_j⁻¹` for unit phases `ξ_j`. There are diagonal matrices `Z_j` with
`Z_j ^ m_j = 1` for the period `m_j` of `A_j` and `Z_j (ξ_j R_j) = S_{π(j)}` up to a reordering of
the diagonal entries, and `Z = ⊕_j Z_j ⊗ 1` satisfies `Z A^i = Y B^i Y⁻¹` for an invertible `Y`,
`[A^i, Z] = 0` and `V(A) = V(Z A)`.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 643--693, over the irreducible forms
`eq:bdnr`, line 294, and `eq:Bbdnr`, line 582; the periods are derived as at lines 257--258. -/
theorem fundamentalTheorem_periodic_equalCase_irreducibleForm
    (P Q : SectorDecomposition α)
    (hIrrP : ∀ j, Kraus.IsIrreducibleFamily (P.basis j))
    (hRadP : ∀ j,
      spectralRadius ℂ (Module.End.toContinuousLinearMap _ (Kraus.mapLM (P.basis j))) = 1)
    (hIrrQ : ∀ k, Kraus.IsIrreducibleFamily (Q.basis k))
    (hRadQ : ∀ k,
      spectralRadius ℂ (Module.End.toContinuousLinearMap _ (Kraus.mapLM (Q.basis k))) = 1)
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ)
      (perm : Fin P.basisCount ≃ Fin Q.basisCount) (ξ : Fin P.basisCount → ℂ)
      (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
      (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ)
      (Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ),
      (∀ j, IsSpectrallyPeriodic (periodP j) (P.basis j)) ∧
      (∀ k, IsSpectrallyPeriodic (periodQ k) (Q.basis k)) ∧
      (∀ j, ‖ξ j‖ = 1) ∧ (∀ j, periodP j = periodQ (perm j)) ∧
      (∀ j, ScalarGaugeEquiv (ξ j) (P.basis j) (Q.basis (perm j))) ∧
      IsEqualCaseGauge P Q periodP perm ξ z Y Y' := by
  obtain ⟨periodP, periodQ, hPerP, hPerQ, perm, h⟩ :=
    fundamentalTheorem_periodic_proportional_irreducibleForm P Q hIrrP hRadP hIrrQ hRadQ
      hNonRepP hNonRepQ ((Filter.eventually_gt_atTop 0).mono hSame.toNonzeroProportionalMPV₂)
  choose ξ hξ hS using fun j => hetRepeatedBlocks_iff_exists_scalarGaugeEquiv.1 (h j).2
  choose X X' hXX' hX'X hrel using id hS
  obtain ⟨z, Y, Y', hY, -⟩ := SectorDecomposition.exists_isEqualCaseGauge hPerP hNonRepP perm
    hξ X X' hXX' hX'X hrel hSame
  exact ⟨periodP, periodQ, perm, ξ, z, Y, Y', hPerP, hPerQ, hξ, fun j => (h j).1, hS, hY⟩

/-- Multiplicities matched to unit-modulus multiplicities also have modulus one.
This is the normalization step in the corrected forward implication of
arXiv:1708.00029, Theorem 4.1, lines 743–756, allowing the phases introduced when
grouping repeated blocks. -/
theorem weight_norm_eq_one_of_sameMPV₂Pos
    (P Q : SectorDecomposition α) {periodP : Fin P.basisCount → ℕ} {periodQ : Fin Q.basisCount → ℕ}
    (hPerP : ∀ j, IsPeriodic (periodP j) (P.basis j))
    (hPerQ : ∀ k, IsPeriodic (periodQ k) (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor)
    (hQweight : ∀ j q, ‖Q.weight j q‖ = 1) (j : Fin P.basisCount) (q : Fin (P.copies j)) :
    ‖P.weight j q‖ = 1 := by
  obtain ⟨perm, ξ, z, Y, hξ, -, -, hY⟩ := fundamentalTheorem_periodic_equalCase_leftCanonical P Q
    hPerP hPerQ hNonRepP hNonRepQ hSame
  obtain ⟨τ, hτ⟩ := hY.weight j
  have h := congrArg norm (hτ q)
  rwa [norm_mul, norm_mul, hξ, hQweight, one_mul,
    Complex.norm_eq_one_of_pow_eq_one (hY.pow_period j q) (hPerP j).period_pos.ne', one_mul] at h

end MPSTensor
