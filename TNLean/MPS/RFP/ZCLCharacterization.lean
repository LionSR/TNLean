/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.RFP.BoundaryClosure
public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Zero correlation length of a tensor and fixed points of its basis tensors

Let `A` be presented by a basis of normal tensors `B_1, …, B_g` with arbitrary nonzero weights and
arbitrary multiplicities (arXiv:1606.00608, eq. `II_ABasicTensors` and `decBSV`, lines 281--301).
Its vector on `N` sites is that of `⨁_j B_j` closed by the matrix `⨁_j c_j(N) 1`, where
`c_j(N) = ∑_q μ_{j,q}^N`. The weights and multiplicities enter the correlations of `A` only
through this closure, so the zero-correlation-length conditions are conditions on `⨁_j B_j`.

* `isPositiveGapBNTZCL_iff_isTransferIdempotent`: `A` has zero correlation length for regions at
  positive distance if and only if `⨁_j B_j` is a renormalization fixed point.
* `isPhysicalCID_iff_basisDim_eq_one`: with adjacent regions included, as in the printed
  Definition 3.3, correlations are independent of distance if and only if every basis tensor has
  bond dimension one.

**Local fix (arXiv:1606.00608, Theorem 3.8, lines 498--502 and 1248--1268):** the printed theorem
equates zero correlation length of `A` with `A` itself being a fixed point. The weights of `A` do
not affect the first condition but do affect the second, so the fixed point has to be `⨁_j B_j`.
The printed definition of distance independence includes adjacent regions, for which it fails for
every fixed point with a nontrivial bond. The printed proof passes from a transfer map that is not
idempotent to a nonzero subleading eigenvalue, which excludes a nilpotent part without reason; the
argument here compares matrix elements of `𝔼_j` and `𝔼_j ^ 2` instead. See
`docs/paper-gaps/cpsv16_pure_zcl_local_orthogonality_scope.tex` and
`docs/paper-gaps/cpsv16_pure_zcl_adjacent_gap_cid_scope.tex`.

## References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, lines 437--502 and 1248--1268.
-/

@[expose] public section

open MPTensor Filter Topology

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {d D : ℕ} {A : MPSTensor d D} {P : SectorDecomposition (Fin d)}

/-- If a normal tensor has the identity as its transfer map, its bond dimension is one: the squared
norms of its vectors equal the square of the bond dimension and tend to one. -/
theorem _root_.MPTensor.IsNormalTensor.bondDim_eq_one_of_mapLM_eq_one (hA : IsNormalTensor A)
    (h : Kraus.mapLM A = 1) : D = 1 := by
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have hconst : ∀ N, mpvOverlap A A N = ((D * D : ℕ) : ℂ) := fun N ↦ by
    rw [← trace_mixedMapLM_rect_pow_eq_mpvOverlap, Kraus.mixedMapLM_self, h, one_pow,
      LinearMap.trace_one, Module.finrank_matrix]
    simp
  have hlim := hA.selfOverlap_tendsto_one
  simp only [hconst] at hlim
  have hD : D * D = 1 := by exact_mod_cast tendsto_nhds_unique tendsto_const_nhds hlim
  exact Nat.eq_one_of_mul_eq_one_left hD

namespace IsBNTSectorPresentation

/-- The vectors of a presented tensor are those of the direct sum of its basis tensors, closed by
the matrix whose `j`-th block is the coefficient `∑_q μ_{j,q}^N` (arXiv:1606.00608, eq. `decBSV`,
lines 281--301). -/
theorem mpv_eq_groundSpaceMap_sectorClosure (h : IsBNTSectorPresentation A P) {N : ℕ} (hN : 0 < N)
    (σ : Fin N → Fin d) :
    mpv A σ = groundSpaceMap (directSumTensor P.basis) N
      (sectorClosure P.basisDim (P.coeff N)) σ := by
  rw [groundSpaceMap_sectorClosure, h.sameMPV₂Pos N hN σ, P.mpv_toTensor_eq_sum_coeff]

/-- If the direct sum of the basis tensors is a renormalization fixed point, the correlations of
the presented tensor between regions at positive distance do not depend on the distance. The
weights and multiplicities are arbitrary, and local orthogonality is not used
(arXiv:1606.00608, lines 498--502 and 1248--1250). -/
theorem isPositiveGapPhysicalCID (h : IsBNTSectorPresentation A P)
    (hRFP : IsTransferIdempotent (directSumTensor P.basis)) : IsPositiveGapPhysicalCID A := by
  intro L₁ L₂ O₁ O₂ n₁ n₂ m₁ m₂ hL₁ hL₂ hn₁ hn₂ hm₁ hm₂ hsum
  have hpow {n : ℕ} (hn : 1 ≤ n) := hRFP.pow_eq (Nat.ne_of_gt hn)
  rw [physicalTwoPointExpectation_eq_trace_closure A _ _ O₁ O₂ n₁ n₂
      (h.mpv_eq_groundSpaceMap_sectorClosure (by omega)),
    physicalTwoPointExpectation_eq_trace_closure A _ _ O₁ O₂ m₁ m₂
      (h.mpv_eq_groundSpaceMap_sectorClosure (by omega)),
    twoRegionTransfer, twoRegionTransfer, hpow hn₁, hpow hn₂, hpow hm₁, hpow hm₂,
    show L₂ + n₂ + (L₁ + n₁) = L₂ + m₂ + (L₁ + m₁) by omega]

/-- **Probe of a basis tensor in the presented state.** For virtual matrices `u` and `v` on the
bond of a basis tensor `B_j` there are observables on `L` sites and a total gap `m ≥ 3` such that
the two-region expectation of `A` with gaps `n₁ + n₂ = m` is a nonzero multiple of
`tr(u 𝔼_j^{n₁}(v))`.

The second region is contracted with an eigenvector of `𝔼_j` for the eigenvalue one, and the
chain length is one at which the coefficient of `B_j` does not vanish. This replaces the
eigenvector argument of arXiv:1606.00608, lines 1250--1268. -/
theorem exists_physicalObservables_expectation (h : IsBNTSectorPresentation A P)
    (j : Fin P.basisCount) (u v : Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    ∃ (L m : ℕ) (O₁ O₂ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (κ : ℂ),
      0 < L ∧ 3 ≤ m ∧ κ ≠ 0 ∧ ∀ n₁ n₂ : ℕ, n₁ + n₂ = m →
        physicalTwoPointExpectation A L L O₁ O₂ n₁ n₂ =
          κ * Matrix.trace (u * (Kraus.mapLM (P.basis j) ^ n₁) v) := by
  obtain ⟨L, hL, hSpan⟩ := h.isBasisOfNormalTensors.exists_positive_wordTupleSpanTop
  have hone : (1 : ℂ) ∈ peripheralEigenvalues (Kraus.mapLM (P.basis j)) := by
    rw [(h.basis_normal j).primitive_transfer]
    rfl
  obtain ⟨x, hx⟩ := hone.1.exists_hasEigenvector
  have hfix (n : ℕ) : (Kraus.mapLM (P.basis j) ^ n) x = x := by
    rw [hx.pow_apply, one_pow, one_smul]
  obtain ⟨N, hN, hc⟩ :=
    (not_eventually.mp (P.coeff_not_eventually_zero j)).forall_exists_of_atTop (2 * L + 3)
  obtain ⟨O₁, O₂, hO⟩ := hSpan.exists_physicalObservables_trace_closure j x xᴴ u v
  refine ⟨L, N - 2 * L, O₁, O₂, P.coeff N j * starRingEnd ℂ (P.coeff N j) * Matrix.trace (xᴴ * x),
    hL, by omega, ?_, fun n₁ n₂ hn ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero hc ((map_ne_zero _).2 hc))
      (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hx.2)
  · obtain rfl : N = L + n₂ + (L + n₁) := by omega
    rw [physicalTwoPointExpectation_eq_trace_closure A _ _ O₁ O₂ n₁ n₂
      (h.mpv_eq_groundSpaceMap_sectorClosure (by omega)), hO, hfix]
    ring

/-- If the correlations of a presented tensor between regions at positive distance do not depend
on the distance, every basis tensor is a renormalization fixed point: the gaps `(1, m - 1)` and
`(2, m - 2)` give `tr(u 𝔼_j(v)) = tr(u 𝔼_j²(v))` for all `u` and `v`
(arXiv:1606.00608, lines 1250--1268). -/
theorem isTransferIdempotent_basis (h : IsBNTSectorPresentation A P)
    (hCID : IsPositiveGapPhysicalCID A) (j : Fin P.basisCount) :
    IsTransferIdempotent (P.basis j) := by
  refine LinearMap.ext fun v ↦ (Matrix.ext_iff_trace_mul_left).2 fun u ↦ ?_
  obtain ⟨L, m, O₁, O₂, κ, hL, hm, hκ, hO⟩ := h.exists_physicalObservables_expectation j u v
  have hEq := hCID L L O₁ O₂ 2 (m - 2) 1 (m - 1) hL hL (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [hO _ _ (by omega), hO _ _ (by omega), pow_two, pow_one] at hEq
  exact mul_left_cancel₀ hκ hEq

/-- **Corrected Theorem 3.8 of arXiv:1606.00608 (lines 498--502).** Let `A` be presented by a basis
of normal tensors `B_j`, with arbitrary nonzero weights and multiplicities. Then `A` has zero
correlation length for regions at positive distance if and only if `⨁_j B_j` is a renormalization
fixed point. -/
theorem isPositiveGapBNTZCL_iff_isTransferIdempotent (h : IsBNTSectorPresentation A P) :
    IsPositiveGapBNTZCL A P.basis ↔ IsTransferIdempotent (directSumTensor P.basis) := by
  have : ∀ j, NeZero (P.basisDim j) := fun j ↦ ⟨(h.basis_normal j).bondDim_ne_zero⟩
  rw [isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem]
  constructor
  · rintro ⟨-, hCID, hLO⟩ j k
    obtain rfl | hjk := eq_or_ne j k
    · rw [Kraus.mixedMapLM_self]
      exact h.isTransferIdempotent_basis hCID j
    · rw [hLO j k hjk]
      exact IsIdempotentElem.zero
  · intro hidem
    refine ⟨h.isBasisOfNormalTensors, h.isPositiveGapPhysicalCID
      ((isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem _).2 hidem),
      fun j k hjk ↦ ?_⟩
    exact (h.basis_normal j).mixedMapLM_eq_zero_of_isIdempotentElem (h.basis_normal k)
      (h.blocks_not_gaugePhaseEquiv j k hjk) (hidem j k)

/-- **The printed distance independence.** With adjacent regions included, as in
arXiv:1606.00608, Definition 3.3 (lines 437--445), the correlations of a presented tensor are
independent of the distance if and only if every basis tensor has bond dimension one.

If they are, the gaps `(0, m)` and `(1, m - 1)` give `𝔼_j = 1`, and a normal tensor whose transfer
map is the identity has bond dimension one. Conversely, basis tensors of bond dimension one form a
direct sum with commuting letters. -/
theorem isPhysicalCID_iff_basisDim_eq_one (h : IsBNTSectorPresentation A P) :
    IsPhysicalCID A ↔ ∀ j, P.basisDim j = 1 := by
  constructor
  · intro hCID j
    refine (h.basis_normal j).bondDim_eq_one_of_mapLM_eq_one ?_
    refine LinearMap.ext fun v ↦ (Matrix.ext_iff_trace_mul_left).2 fun u ↦ ?_
    obtain ⟨L, m, O₁, O₂, κ, hL, hm, hκ, hO⟩ := h.exists_physicalObservables_expectation j u v
    have hEq := hCID L L O₁ O₂ 1 (m - 1) 0 m hL hL (by omega)
    rw [hO _ _ (by omega), hO _ _ (by omega), pow_one, pow_zero] at hEq
    exact mul_left_cancel₀ hκ hEq
  · intro hdim
    refine isPhysicalCID_of_commute A (directSumTensor P.basis) (fun i i' ↦ ?_)
      (fun N ↦ sectorClosure P.basisDim (P.coeff N))
      fun N hN σ ↦ h.mpv_eq_groundSpaceMap_sectorClosure hN σ
    have hblock (j : Fin P.basisCount) :
        P.basis j i * P.basis j i' = P.basis j i' * P.basis j i := by
      have : Subsingleton (Fin (P.basisDim j)) := by rw [hdim j]; infer_instance
      ext a b
      simp only [Matrix.mul_apply, Subsingleton.elim _ a, mul_comm]
    have hword (i i' : Fin d) : directSumTensor P.basis i * directSumTensor P.basis i' =
        ∑ j, blockInclusion P.basisDim j * (P.basis j i * P.basis j i') *
          (blockInclusion P.basisDim j)ᴴ := by
      simpa [Kraus.evalWord] using evalWord_directSumTensor_eq_sum P.basis [i, i']
    change _ * _ = _ * _
    simp only [hword, hblock]

/-- The printed zero-correlation-length condition of arXiv:1606.00608, Definition 3.6
(lines 476--478), adjacent regions included, holds if and only if the basis tensors have bond
dimension one and are locally orthogonal. -/
theorem isPhysicalBNTZCL_iff (h : IsBNTSectorPresentation A P) :
    IsPhysicalBNTZCL A P.basis ↔
      (∀ j, P.basisDim j = 1) ∧ IsBNTLocallyOrthogonal P.basis := by
  rw [IsPhysicalBNTZCL, h.isPhysicalCID_iff_basisDim_eq_one,
    and_iff_right h.isBasisOfNormalTensors]

end IsBNTSectorPresentation

end MPSTensor
