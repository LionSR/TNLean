/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionProperty
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumSelectors
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import QICLean.Channel.Irreducible.KrausGauge
import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeToWordSpan

/-!
# BNT block-separation hypotheses for PGVWC block intersections

This file connects the already-injective BNT block-separation product span to the
PGVWC07 one-step block-intersection identity.

**Scope restriction (doubly normalized specialization):** at the PGVWC07
source length bound, the unital hypothesis `hUnital`
(\(\sum_a A^j_a(A^j_a)^\dagger=1\)) is the source identity, while the
left-canonical hypothesis `hLeft` additionally specializes the source dual
fixed-point equation \(\sum_a (A^j_a)^\dagger\Lambda_j A^j_a=\Lambda_j\) to
\(\Lambda_j=1\). Documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`.
This marker covers the results stated under the doubly normalized
hypotheses at the PGVWC07 source length bound:
`wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07`,
`groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1_pgvwc07`, and
`pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1_pgvwc07`.
The `_of_dualFixedPoint` variants assume the source dual fixed-point
equation and are not covered.

## References

* [Perez-Garcia--Verstraete--Wolf--Cirac 2007], Theorem 12 and the
  direct-sum lemma used there.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the PGVWC one-step block-intersection
identity.

Assume each block is injective at a common length \(L_0\). At the source length
\(L_0+1\), writing \(S_m=\bigvee_j G_m(A_j)\), the identity is
\[
  \mathbb C^d\otimes S_m\cap S_m\otimes\mathbb C^d=S_{m+1}.
\]
This is the equation used in PGVWC07, Theorem 12, proof lines
1430--1452. -/
theorem pgvwc07_iSup_restriction_intersection_of_bnt_directSum_selectors_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀)
    {n : ℕ}
    (hn : n =
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1) :
    ((⨅ b : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  subst n
  exact pgvwc07_iSup_groundSpace_eq_restriction_intersection A
    (wordTupleSpanTop_of_blocksNotGaugePhaseEquiv_directSum_selectors_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀)
    hUnital

omit [DecidableEq α] in
/-- Homogeneous span propagation gives the BNT product span at every
sufficiently large length.

If the blocks are normalized by
\[
  \sum_a A^j_aA^{j\dagger}_a=I
\]
and \(S_L(A^j)=M_{D_j}(\mathbb C)\) for each block, then
\(S_m(A^j)=M_{D_j}(\mathbb C)\) for every \(m\ge L\).  Combining this with
block-separating equations of length \(S\) gives
\[
  \operatorname{span}\{(A^1_w,\ldots,A^r_w):|w|=n\}
    =\prod_j M_{D_j}(\mathbb C)
\]
for \(n\ge L+(r-1)S\). -/
theorem wordTupleSpanTop_of_ge_of_common_blockInjective_of_unital_of_pairBlockSeparatingWords
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S n : ℕ}
    (hInj : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hUnital : ∀ k : Fin r, ∑ a : α, A k a * (A k a)ᴴ = 1)
    (hPair : HasPairBlockSeparatingWords A S)
    (hn : L + (r - 1) * S ≤ n) :
    WordTupleSpanTop A n := by
  let q : ℕ := (r - 1) * S
  have hInjTail : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (n - q) := by
    intro k
    exact Kraus.wordSpan_eq_top_of_ge_of_unital (A k) (hUnital k) (hInj k) (by omega)
  have hSpan :
      WordTupleSpanTop A ((n - q) + (r - 1) * S) :=
    wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords
      A hInjTail hPair
  have hlen : (n - q) + (r - 1) * S = n := by
    omega
  rwa [hlen] at hSpan

omit [DecidableEq α] in
private theorem isNBlkInjective_succ_and_three_mul_succ_of_unital
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hUnital : ∀ k : Fin r, ∑ a : α, A k a * (A k a)ᴴ = 1) :
    (∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1)) ∧
      ∀ k : Fin r,
        Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) := by
  constructor <;> intro k <;>
    exact Kraus.wordSpan_eq_top_of_ge_of_unital (A k) (hUnital k) (hBlk0 k) (by omega)

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the BNT product span at all sufficiently
large lengths.

Assume every block is injective at the common length \(L_0\) and the
normalization
\[
  \sum_a A^j_aA^{j\dagger}_a=I.
\]
The normalization propagates this finite-length injectivity from \(L_0\) to
\(L_0+1\) and \(3(L_0+1)\). The BNT direct-sum argument at the source length
\(L_0+1\)
then gives the simultaneous product span for every
\[
  n\ge (L_0+1)+(r-1)\,3(L_0+1).
\] -/
theorem wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    WordTupleSpanTop A n := by
  classical
  let S : ℕ := (L₀ + 1) + ((L₀ + 1) + (L₀ + 1))
  obtain ⟨hBlk1, hBlk3⟩ :=
    isNBlkInjective_succ_and_three_mul_succ_of_unital A hBlk0 hUnital
  have hPair : HasPairBlockSeparatingWords A S := by
    simpa [S] using
      (hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv_c1
        A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 (by simpa [S] using hBlk3) hL₀)
  exact wordTupleSpanTop_of_ge_of_common_blockInjective_of_unital_of_pairBlockSeparatingWords
    A hBlk1 hUnital hPair (by simpa [S] using hn)

omit [DecidableEq α] in
/-- A positive dual fixed point prepares the left-canonical family needed only
for the sharp BNT separation argument.

For each source block \(A^j\), set
\(B^j_a=(\Lambda^j)^{1/2}A^j_a(\Lambda^j)^{-1/2}\). Positivity of
\(\Lambda^j\) makes this an invertible gauge, while the dual fixed-point
equation makes \(B^j\) left-canonical. Irreducibility, fixed-length injectivity,
and pairwise gauge-phase inequivalence pass to the prepared family. Its
fixed-length injectivity and left-canonical normalization imply normality, hence
self-overlap normalization. The sharp tuple span is then transported back to the
source representatives.

Source: PGVWC07, arXiv:quant-ph/0608197, direct-sum proof lines 1346--1421.
The positive dual datum used for the prepared gauge is supplied by the canonical
normalization theorem at lines 742--763. These line numbers refer to
`Papers/quant-ph_0608197/MPSarchive.tex` in this repository.

**Scope restriction (PGVWC07 parent-Hamiltonian conclusion):** This result
establishes only the fixed-length tuple span; it does not establish the global-cut
or parent-Hamiltonian kernel conclusions. The remaining conclusion is documented
in `docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
theorem wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1_of_dualFixedPoint
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (Λ : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hΛ : ∀ j, (Λ j).PosDef)
    (hDualFixed : ∀ j,
      Kraus.transferMap (ι := α) (n := Fin (dim j)) (fun a => (A j a)ᴴ) (Λ j) = Λ j)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    WordTupleSpanTop A
      ((r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))) := by
  classical
  let prepared : (j : Fin r) → MPTensor α (Fin (dim j)) :=
    fun j => Kraus.tpGauge (A j) (Λ j)
  have hGauge : ∀ j, GaugeEquiv (A j) (prepared j) := by
    intro j
    exact gaugeEquiv_tpGauge (A j) (Λ j) (hΛ j)
  have hPreparedIrr : ∀ k, Kraus.IsIrreducibleFamily (prepared k) :=
    fun j =>
      Kraus.isIrreducibleFamily_tpGauge_of_isIrreducibleMap
        (A j) (Λ j) (hΛ j)
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily (A j) (hIrr j))
  have hPreparedLeft : ∀ k, ∑ i : α, (prepared k i)ᴴ * (prepared k i) = 1 :=
    fun j =>
      Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint
        (A j) (Λ j) (hΛ j) (hDualFixed j)
  have hPreparedBlk0 : ∀ k, Kraus.IsNBlkInjective (prepared k) L₀ :=
    fun k => isNBlkInjective_of_gaugeEquiv (hBlk0 k) (hGauge k)
  have hPreparedNormal : ∀ j, Kraus.IsNormal (prepared j) :=
    fun j => ⟨L₀, hL₀, hPreparedBlk0 j⟩
  have hPreparedNormalTensor : ∀ j, IsNormalTensor (prepared j) :=
    fun j => isNormalTensor_of_isNormal_leftCanonical
      (prepared j) (hPreparedNormal j) (hPreparedLeft j)
  have hPreparedOverlap : ∀ k,
      Filter.Tendsto (fun N => mpvOverlap (prepared k) (prepared k) N)
        Filter.atTop (nhds (1 : ℂ)) :=
    fun j =>
      (hPreparedNormalTensor j).selfOverlap_tendsto_one
  have hPreparedDistinct : BlocksNotGaugePhaseEquiv prepared := by
    intro j k hjk hdim hGPE
    apply hBlocks j k hjk hdim
    exact gaugePhaseEquiv_of_gaugeEquiv_left_right_cast hdim
      (hGauge j) (by simpa [prepared] using hGPE) (hGauge k)
  have hPreparedBlk1 : ∀ k, Kraus.IsNBlkInjective (prepared k) (L₀ + 1) :=
    fun k => isNBlkInjective_of_gaugeEquiv (hBlk1 k) (hGauge k)
  have hPreparedBlk3 : ∀ k,
      Kraus.IsNBlkInjective (prepared k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) :=
    fun k => isNBlkInjective_of_gaugeEquiv (hBlk3 k) (hGauge k)
  have hPreparedSpan :=
    wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
      prepared hPreparedIrr hPreparedLeft hPreparedOverlap hPreparedDistinct
      hPreparedBlk0 hPreparedBlk1 hPreparedBlk3 hL₀ hr
  exact wordTupleSpanTop_of_family_gaugeEquiv_symm hPreparedSpan hGauge

omit [DecidableEq α] in
/-- The normalized BNT hypotheses give the simultaneous product span in the
source range of PGVWC07, Theorem 12.

For at least two blocks, the sharp direct-sum argument gives the full tuple
span at length \(3(r-1)(L_0+1)\). Right-canonical normalization then propagates
that span to every larger length. Thus no additional injective prefix is
needed. The base span is arXiv:quant-ph/0608197, lines 1346--1421; the unital
propagation is lines 893--898. -/
theorem wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    WordTupleSpanTop A n := by
  classical
  obtain ⟨hBlk1, hBlk3⟩ :=
    isNBlkInjective_succ_and_three_mul_succ_of_unital A hBlk0 hUnital
  have hBase : WordTupleSpanTop A
      ((r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))) :=
    wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀ hr
  exact wordTupleSpanTop_of_ge_of_unital A hBase hUnital hn

omit [DecidableEq α] in
/-- The PGVWC07 source normalization gives the simultaneous product span at
all lengths above the sharp BNT bound.

The positive dual fixed points are used only to prepare a left-canonical gauge
for the base separation theorem. The resulting base span is transported back,
and the source identity \(\sum_a A^j_aA^{j\dagger}_a=I\) propagates it to
longer words. No diagonality hypothesis on the dual fixed points is needed.

Source: PGVWC07, arXiv:quant-ph/0608197, direct-sum proof lines 1346--1421
and unital propagation lines 893--898. The positive dual datum used for the
prepared gauge is supplied by the canonical normalization theorem at lines
742--763. These line numbers refer to
`Papers/quant-ph_0608197/MPSarchive.tex` in this repository.

**Scope restriction (PGVWC07 parent-Hamiltonian conclusion):** This result
establishes only the propagated tuple span; it does not establish the global-cut
or parent-Hamiltonian kernel conclusions. The remaining conclusion is documented
in `docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
theorem wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07_of_dualFixedPoint
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (Λ : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hΛ : ∀ j, (Λ j).PosDef)
    (hDualFixed : ∀ j,
      Kraus.transferMap (ι := α) (n := Fin (dim j)) (fun a => (A j a)ᴴ) (Λ j) = Λ j)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    WordTupleSpanTop A n := by
  classical
  obtain ⟨hBlk1, hBlk3⟩ :=
    isNBlkInjective_succ_and_three_mul_succ_of_unital A hBlk0 hUnital
  have hBase :=
    wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1_of_dualFixedPoint
      A hr hIrr hBlocks Λ hΛ hDualFixed hBlk0 hBlk1 hBlk3 hL₀
  exact wordTupleSpanTop_of_ge_of_unital A hBase hUnital hn

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the internal-direct-sum conclusion for
the block local spaces. -/
theorem groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    iSupIndep fun j : Fin r => groundSpace (A j) n := by
  classical
  exact groundSpace_iSupIndep_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1
        A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn)

omit [DecidableEq α] in
/-- In the PGVWC07 source range, the normalized BNT local spaces form an
internal direct sum.

This is the direct-sum lemma in arXiv:quant-ph/0608197, lines 1346--1421. -/
theorem groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1_pgvwc07
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    iSupIndep fun j : Fin r => groundSpace (A j) n := by
  classical
  exact groundSpace_iSupIndep_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07
        A hr hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn)

omit [DecidableEq α] in
/-- Under the PGVWC07 source normalization, the block local spaces form an
internal direct sum throughout the sharp source range.

Source: PGVWC07, arXiv:quant-ph/0608197, direct-sum proof lines 1346--1421.
The positive dual datum used to reach the prepared canonical gauge is supplied
by the canonical normalization theorem at lines 742--763. These line numbers
refer to `Papers/quant-ph_0608197/MPSarchive.tex` in this repository.

**Scope restriction (PGVWC07 parent-Hamiltonian conclusion):** This result
establishes only independence of the block local spaces; it does not establish
the global-cut or parent-Hamiltonian kernel conclusions. The remaining
conclusion is documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
theorem groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1_pgvwc07_of_dualFixedPoint
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (Λ : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hΛ : ∀ j, (Λ j).PosDef)
    (hDualFixed : ∀ j,
      Kraus.transferMap (ι := α) (n := Fin (dim j)) (fun a => (A j a)ᴴ) (Λ j) = Λ j)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    iSupIndep fun j : Fin r => groundSpace (A j) n := by
  classical
  exact groundSpace_iSupIndep_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07_of_dualFixedPoint
        A hr hIrr hBlocks Λ hΛ hDualFixed hBlk0 hL₀ hUnital hn)

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the one-step block-intersection identity
at every length above the BNT block-separation bound. -/
theorem pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    ((⨅ b : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  exact pgvwc07_iSup_groundSpace_eq_restriction_intersection A
    (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn)
    hUnital

omit [DecidableEq α] in
/-- The one-step block-intersection identity holds throughout the sharp length
range in PGVWC07, Theorem 12.

The internal middle-word length is at least \(3(r-1)(L_0+1)\). This is the
intersection step in arXiv:quant-ph/0608197, lines 1424--1452. -/
theorem pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1_pgvwc07
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    ((⨅ b : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  exact pgvwc07_iSup_groundSpace_eq_restriction_intersection A
    (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07
      A hr hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn)
    hUnital

/-- The PGVWC07 one-step restriction-intersection identity holds under the
source unital normalization and positive dual fixed points, without a
left-canonical hypothesis on the source representatives.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 12, proof lines 1424--1456.
The positive dual datum used to reach the prepared canonical gauge is supplied
by the canonical normalization theorem at lines 742--763. These line numbers
refer to `Papers/quant-ph_0608197/MPSarchive.tex` in this repository.

**Scope restriction (PGVWC07 parent-Hamiltonian conclusion):** This result
establishes only the one-step restriction-intersection identity; it does not
establish the global-cut or parent-Hamiltonian kernel conclusions. The remaining
conclusion is documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
omit [DecidableEq α] in
theorem
    pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1_pgvwc07_of_dualFixedPoint
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (Λ : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hΛ : ∀ j, (Λ j).PosDef)
    (hDualFixed : ∀ j,
      Kraus.transferMap (ι := α) (n := Fin (dim j)) (fun a => (A j a)ᴴ) (Λ j) = Λ j)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn : (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    ((⨅ b : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a : α,
        (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  exact pgvwc07_iSup_groundSpace_eq_restriction_intersection A
    (wordTupleSpanTop_of_ge_of_bnt_directSum_unital_c1_pgvwc07_of_dualFixedPoint
      A hr hIrr hBlocks Λ hΛ hDualFixed hBlk0 hL₀ hUnital hn)
    hUnital

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the large-length block intersection as
an internal direct sum. -/
theorem pgvwc07_directSum_restriction_intersection_of_ge_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    {n : ℕ}
    (hn :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ n) :
    iSupIndep (fun j : Fin r => groundSpace (A j) (n + 1)) ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) (n + 2)) ∧
        ((⨅ b : α,
            (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
          (⨅ a : α,
            (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
          ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  exact ⟨
    groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital (by omega),
    groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital (by omega),
    pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn⟩

omit [DecidableEq α] in
/-- BNT block-separating equations and a homogeneous block-injectivity period
window give the PGVWC block-intersection identity for all sufficiently large
lengths.

Let
\[
  S=L+(L+L),\qquad q=(r-1)S.
\]
The BNT block-separation hypotheses give equations that separate each ordered pair of
blocks at length \(S\). If the individual blocks are injective at a positive
length \(p\) and throughout a complete window of \(p+q\) consecutive lengths,
then the simultaneous block-word tuples span the full product algebra in a
complete period window. The abstract period-window block-intersection theorem
then gives the eventual intersection identity. -/
theorem pgvwc07_iSup_restriction_intersection_eventually_of_bnt_directSum_period_window
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hBlk3 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hInj : ∀ k : Fin r, Kraus.IsInjective (A k))
    (hL : 1 < L)
    {start period : ℕ} (hperiod_pos : 0 < period)
    (hBlkPeriod : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) period)
    (hBlkWindow : ∀ s : ℕ, s < period + (r - 1) * (L + (L + L)) →
      ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (start + s))
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
      ((⨅ b : α,
          (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
        (⨅ a : α,
          (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
        ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  let S : ℕ := L + (L + L)
  let q : ℕ := (r - 1) * S
  have hPair : HasPairBlockSeparatingWords A S := by
    simpa [S] using
      (hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv
        A hIrr hLeft hOverlap hBlocks hBlk hBlk3 hInj hL)
  have hPeriodSpan : WordTupleSpanTop A (period + q) := by
    simpa [S, q] using
      (wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords
        A hBlkPeriod hPair)
  have hPeriodPos : 0 < period + q := by
    exact Nat.add_pos_left hperiod_pos q
  have hWindowSpan : ∀ s : ℕ, s < period + q →
      WordTupleSpanTop A ((start + q) + s) := by
    intro s hs
    have hSpan :=
      wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords
        A (hBlkWindow s (by simpa [q, S] using hs)) hPair
    simpa [q, S, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hSpan
  exact pgvwc07_iSup_restriction_intersection_eventually_of_period_window
    A hPeriodPos hPeriodSpan hWindowSpan hUnital

omit [DecidableEq α] in
/-- Length-\(L_0\) injectivity form of the eventual block-intersection identity
without a separate one-site injectivity assumption. -/
theorem pgvwc07_iSup_restriction_intersection_eventually_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
      ((⨅ b : α,
          (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
        (⨅ a : α,
          (⨆ j : Fin r, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
        ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  classical
  refine ⟨(L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))), ?_⟩
  intro n hn
  exact pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1
    A hIrr hLeft hOverlap hBlocks hBlk0 hL₀ hUnital hn

end MPSTensor
