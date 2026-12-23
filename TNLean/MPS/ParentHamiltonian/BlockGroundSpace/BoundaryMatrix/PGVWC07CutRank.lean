/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumSelectors
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import QICLean.Channel.Irreducible.KrausGauge
import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeToWordSpan
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.CanonicalForm.TranslationInvariant
import TNLean.MPS.CanonicalForm.BlockSeparation.Selectors
import TNLean.MPS.Tensor.Words.WordSpan

/-!
# Cut rank of a translation-invariant canonical form

**Source.** Pérez-García, Verstraete, Wolf, Cirac 2007 (arXiv:quant-ph/0608197),
`Papers/quant-ph_0608197/MPSarchive.tex` lines 1320–1326 (the state of a canonical form is
the sum of the weighted block states), lines 1346–1349 (the direct-sum lemma), and the proof
of the W-state corollary, lines 2187–2225: cutting a periodic canonical form with condition
C1 in each block into two pieces, each of length at least \(3(b-1)(L_0+1)\), the reduced
state of one piece has rank at least \(\sum_j D_j^2\).

**Formalized here.** The simultaneous product span of the blocks of a canonical form at
every length at least \(\max(L_0, 3(b-1)(L_0+1))\), from condition C1 in each block and the
direct-sum lemma; and the rank inequality of the claim at lines 2193–2204, in the form: if
the functions of the first piece obtained by fixing the second piece lie in a subspace
\(V\), then \(\sum_j D_j^2\le\dim V\).

## Main results

* `MPSTensor.wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1_of_dualFixedPoint`
  — the direct-sum lemma at length \(3(b-1)(L_0+1)\) for at least two blocks with positive
  definite dual fixed points.
* `MPSTensor.wordTupleSpanTop_of_le_one` — a family of at most one block spans simultaneously
  wherever its block is injective.
* `MPSTensor.wordTupleSpanTop_of_ge_of_isNBlkInjective`,
  `MPSTensor.PGVWC07CanonicalFormData.wordTupleSpanTop_of_ge` — the simultaneous product span
  of the blocks beyond the direct-sum length.
* `MPSTensor.blockTracePairing_range_le_of_forall_mem` — simultaneous spanning on one side
  places the entire block trace-pairing image in the cut row space.
* `MPSTensor.sq_dim_le_finrank_of_forall_mem` — the one-block lower bound
  \(D_j^2\le\dim V\), requiring individual injectivity on the short side only.
* `MPSTensor.sum_sq_dim_le_finrank_of_forall_mem` — the cut-rank lower bound
  \(\sum_j D_j^2\le\dim V\).

The block expansion of the amplitudes and the irreducibility of the blocks are proved with the
canonical form itself, in `TNLean.MPS.CanonicalForm.TranslationInvariant`.

## References

- [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197) -- Pérez-García,
  Verstraete, Wolf, Cirac, *Matrix Product State Representations*
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Bridge: a family of at most one block spans the product algebra at a length where its
block is injective. -/
theorem wordTupleSpanTop_of_le_one [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hr : r ≤ 1) {L : ℕ}
    (hA : ∀ k, Kraus.IsNBlkInjective (A k) L) : WordTupleSpanTop A L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  unfold WordTupleSpanTop
  refine eq_top_iff.mpr fun M _ => ?_
  interval_cases r
  · rw [Subsingleton.elim M 0]; exact Submodule.zero_mem _
  · have hM : M 0 ∈ Submodule.span ℂ
        (Set.range fun σ : Fin L → α => Kraus.evalWord (A 0) (List.ofFn σ)) := by
      rw [(hA 0).span_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, funext fun k => ?_⟩
    rw [Fin.fin_one_eq_zero k, ← hc, Finset.sum_apply]
    rfl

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
`Papers/quant-ph_0608197/MPSarchive.tex` in this repository. -/
theorem wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1_of_dualFixedPoint
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (Λ : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hΛ : ∀ j, (Λ j).PosDef)
    (hDualFixed : ∀ j,
      Kraus.mapLM (ι := α) (n := Fin (dim j)) (fun a => (A j a)ᴴ) (Λ j) = Λ j)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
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
  have hPreparedSpan :=
    wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
      prepared hPreparedIrr hPreparedLeft hPreparedOverlap hPreparedDistinct
      hPreparedBlk0
      (fun k => Kraus.isNBlkInjective_of_le hL₀ (hPreparedBlk0 k) (Nat.le_succ L₀))
      (fun k => Kraus.isNBlkInjective_of_le hL₀ (hPreparedBlk0 k) (by omega)) hL₀ hr
  exact wordTupleSpanTop_of_family_gaugeEquiv_symm hPreparedSpan hGauge

omit [DecidableEq α] in
/-- Source: arXiv:quant-ph/0608197, direct-sum lemma (lines 1346–1349) together with
condition C1 in each block (lines 1314–1323), as used in the proof of the W-state corollary
(lines 2193–2222). For a family of blocks satisfying conditions 1–3 of the canonical form
(unital, with a positive definite fixed point of the dual map, irreducible), with condition
C1 at length \(L_0\) in each block and pairwise distinct blocks, the tuples of block words of
any length \(n\ge\max(L_0,3(b-1)(L_0+1))\) span the product of the block matrix algebras.

**Local fix (projective distinctness of the blocks):** the source assumes, without loss of
generality, that the block states \(|\phi_{A^j}\rangle\) are pairwise different
(lines 1329–1330), meaning pairwise nonproportional; the hypothesis
`BlocksNotGaugePhaseEquiv` is that condition in length-independent form. Documented in
`docs/paper-gaps/pgvwc07_direct_sum_input.tex`. Merging blocks with proportional states, the
source's reduction, is formalized at prime length: `lt_of_mpv_eq_smul_wIndicator_of_prime`
groups the blocks by `mpvPhaseClassData`, whose representatives satisfy it. The length
\(L_0\) in the
threshold covers a single block, where the direct-sum lemma is vacuous and the source length
\(3(b-1)(L_0+1)\) is zero. -/
theorem wordTupleSpanTop_of_ge_of_isNBlkInjective {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hdim : ∀ k, 0 < dim k)
    (hUnital : ∀ k, ∑ i, A k i * (A k i)ᴴ = 1)
    (hDual : ∀ k, ∃ Λ : Matrix (Fin (dim k)) (Fin (dim k)) ℂ, Λ.PosDef ∧
      Kraus.mapLM (ι := α) (n := Fin (dim k)) (fun a => (A k a)ᴴ) Λ = Λ)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    {L₀ : ℕ} (hL₀ : 0 < L₀) (hC1 : ∀ k, Kraus.IsNBlkInjective (A k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    {n : ℕ} (hn : max L₀ (3 * (r - 1) * (L₀ + 1)) ≤ n) :
    WordTupleSpanTop A n := by
  classical
  have : ∀ k, NeZero (dim k) := fun k => ⟨(hdim k).ne'⟩
  rcases le_or_gt r 1 with hr | hr
  · exact wordTupleSpanTop_of_ge_of_unital _
      (wordTupleSpanTop_of_le_one _ hr hC1) hUnital (le_of_max_le_left hn)
  · choose Λ hΛ hΛfix using hDual
    refine wordTupleSpanTop_of_ge_of_unital A
      (wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1_of_dualFixedPoint
        A hr hIrr hDistinct Λ hΛ hΛfix hC1 hL₀) hUnital ?_
    calc (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))
        = 3 * (r - 1) * (L₀ + 1) := by ring
      _ ≤ n := le_of_max_le_right hn

namespace PGVWC07CanonicalFormData

variable {d : ℕ} {A : MPSTensor d D} (h : PGVWC07CanonicalFormData A)

/-- Source: arXiv:quant-ph/0608197, direct-sum lemma (lines 1346–1349) together with
condition C1 in each block (lines 1314–1323), for the blocks of a canonical form; the
specialization of `wordTupleSpanTop_of_ge_of_isNBlkInjective`, whose docstring records the
reading of the distinctness hypothesis. -/
theorem wordTupleSpanTop_of_ge {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hC1 : ∀ k, Kraus.IsNBlkInjective (h.blocks k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv h.blocks)
    {n : ℕ} (hn : max L₀ (3 * (h.r - 1) * (L₀ + 1)) ≤ n) :
    WordTupleSpanTop h.blocks n :=
  wordTupleSpanTop_of_ge_of_isNBlkInjective h.blocks h.dim_pos h.unital
    h.dualFixedPoint_transferMap h.isIrreducibleFamily_blocks hL₀ hC1 hDistinct hn

end PGVWC07CanonicalFormData

/-- The linear map sending a tuple of block matrices \(\Delta\) to the function
\(\sigma\mapsto\sum_k\operatorname{tr}(\Delta_kA^k_\sigma)\) on words of length \(R\). -/
noncomputable def blockTracePairing {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (R : ℕ) :
    ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ]
      ((Fin R → α) → ℂ) where
  toFun Δ σ := ∑ k, Matrix.trace (Δ k * Kraus.evalWord (A k) (List.ofFn σ))
  map_add' Δ Δ' := by
    funext σ
    simp [Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' c Δ := by
    funext σ
    simp [Matrix.trace_smul, Finset.mul_sum]

omit [DecidableEq α] [Fintype α] in
/-- The long side of a cut suffices to express every block trace pairing as a
linear combination of rows of the cut matrix. This is the spanning step in the
W-state argument of arXiv:quant-ph/0608197, lines 2193--2204; it does not require
simultaneous injectivity on the short side. -/
theorem blockTracePairing_range_le_of_forall_mem [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    {R R' : ℕ} (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    LinearMap.range (blockTracePairing A R) ≤ V := by
  have : Fintype α := Fintype.ofFinite α
  classical
  set Ψ := blockTracePairing A R
  -- The scaled word tuples of length `R'` still span.
  set T : (Fin R' → α) → ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) :=
    fun τ k => c k • Kraus.evalWord (A k) (List.ofFn τ)
  have hT : Submodule.span ℂ (Set.range T) = ⊤ := by
    refine eq_top_iff.mpr fun M _ => ?_
    have hM : (fun k => (c k)⁻¹ • M k) ∈
        Submodule.span ℂ (Set.range (wordTuple A R')) := by
      rw [hR']; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, funext fun k => ?_⟩
    have hk := congrFun ha k
    simp only [Finset.sum_apply, Pi.smul_apply, wordTuple] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, T]
    simp_rw [smul_comm (a _) (c k)]
    rw [← Finset.smul_sum, hk, smul_smul, mul_inv_cancel₀ (hc k), one_smul]
  rw [LinearMap.range_eq_map, ← hT, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
  refine SetLike.mem_coe.mpr ?_
  convert hV τ using 1
  funext σ
  simp only [Ψ, blockTracePairing, LinearMap.coe_mk, AddHom.coe_mk, T, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_mul_comm]

omit [DecidableEq α] [Fintype α] in
/-- Source: arXiv:quant-ph/0608197, proof of the W-state corollary, lines 2193–2222 (the
claim that the vectors \(|\Phi_{\alpha,\beta}\rangle\) and \(|\Psi_{\alpha,\beta}\rangle\),
\((\alpha,\beta)\in S\), are linearly independent, so that the reduced state of the first
\(R\) sites has rank at least \(\sum_jD_j^2\)).

Let the block words of lengths \(R\) and \(R'\) span the product of the block matrix
algebras, and let \(c_k\ne0\). If, for every word \(\tau\) of length \(R'\), the function
\(\sigma\mapsto\sum_kc_k\operatorname{tr}(A^k_\sigma A^k_\tau)\) of words of length \(R\) lies
in a subspace \(V\), then \(\sum_kD_k^2\le\dim V\). The span hypotheses are the source's
direct-sum lemma and condition C1 by blocks, supplied by
`PGVWC07CanonicalFormData.wordTupleSpanTop_of_ge`. -/
theorem sum_sq_dim_le_finrank_of_forall_mem [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    {R R' : ℕ} (hR : WordTupleSpanTop A R) (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    ∑ k, dim k ^ 2 ≤ Module.finrank ℂ V := by
  have : Fintype α := Fintype.ofFinite α
  classical
  set Ψ := blockTracePairing A R
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Δ hΔ
    funext k
    exact block_matrices_eq_zero_of_wordTupleSpanTop_trace A hR Δ
      (fun σ => congrFun (LinearMap.mem_ker.mp hΔ) σ) k
  have hrange : LinearMap.range Ψ ≤ V :=
    blockTracePairing_range_le_of_forall_mem A c hc hR' V hV
  calc ∑ k, dim k ^ 2
      = Module.finrank ℂ ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_matrix, sq]
    _ = Module.finrank ℂ (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℂ V := Submodule.finrank_mono hrange

omit [DecidableEq α] [Fintype α] in
/-- A single block gives a cut-rank lower bound when only that block is injective
on the short side and all blocks span simultaneously on the long side.

This refines the two-sided simultaneous-spanning argument of
arXiv:quant-ph/0608197, lines 2193--2204. In contrast to the sum-of-squares bound,
only \(D_j^2\) dimensions must survive on the short side. -/
theorem sq_dim_le_finrank_of_forall_mem [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    (j : Fin r) {R R' : ℕ} (hR : Kraus.IsNBlkInjective (A j) R)
    (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    dim j ^ 2 ≤ Module.finrank ℂ V := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let Ψ := (blockTracePairing A R).comp
    (LinearMap.single ℂ (fun k ↦ Matrix (Fin (dim k)) (Fin (dim k)) ℂ) j)
  have hΨ (X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) (σ : Fin R → α) :
      Ψ X σ = Matrix.trace (X * Kraus.evalWord (A j) (List.ofFn σ)) := by
    change ∑ k, Matrix.trace (Pi.single j X k * Kraus.evalWord (A k) (List.ofFn σ)) = _
    rw [Finset.sum_eq_single j]
    all_goals simp_all
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hφ : Matrix.traceBilinForm (Fin (dim j)) X = 0 := by
      apply LinearMap.ext_on_range
        (v := fun σ : Fin R → α ↦ Kraus.evalWord (A j) (List.ofFn σ))
        (hv := hR.span_eq_top)
      intro σ
      simpa [hΨ] using congrFun hX σ
    exact (Matrix.ext_iff_trace_mul_right (A := X) (B := 0)).2 fun Y ↦ by
      simpa using congrArg (· Y) hφ
  have hrange : LinearMap.range Ψ ≤ V :=
    (LinearMap.range_comp_le_range _ _).trans
      (blockTracePairing_range_le_of_forall_mem A c hc hR' V hV)
  calc dim j ^ 2
      = Module.finrank ℂ (Matrix (Fin (dim j)) (Fin (dim j)) ℂ) := by
        simp [Module.finrank_matrix, sq]
    _ = Module.finrank ℂ (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℂ V := Submodule.finrank_mono hrange

end MPSTensor
