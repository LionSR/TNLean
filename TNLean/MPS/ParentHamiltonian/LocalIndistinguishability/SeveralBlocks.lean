/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.MatrixToEuclidean
public import QICLean.Spectral.Projection.KernelCompletion
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Analysis.Projection.MatrixStarProjection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.Ring
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.ProjectionCompression
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# Failure of local indistinguishability for several blocks

Let a tensor be a weighted direct sum of at least two normal blocks, no two of them related by a
gauge and a scalar. Its ground spaces contain the open-chain vectors of each block, and the
projection onto the open-chain vectors of one block on a fixed number of sites tells two blocks
apart: its expectation is \(1\) in the first block and at most a constant \(c<1\) in the second,
at every distance from the ends. Hence the parent Hamiltonian does not have local topological
quantum order, for any decay function tending to zero.

## Main results

* `MPSTensor.exists_le_norm_groundSpace_compression_sub_toTensorFromBlocks`
* `MPSTensor.exists_le_of_parentRingInteraction_toTensorFromBlocks_localTQO`
* `MPSTensor.not_parentRingInteraction_toTensorFromBlocks_localTQO`

## References

* Michalakis and Zwolak, arXiv:1109.1588, Definition `def:local_tqo`.
* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Appendix "LTQO for injective MPS".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projections onto two subspaces with zero intersection have a product of norm less than
one. -/
theorem norm_starProjectionMatrix_mul_lt_one {K L : Submodule ℂ (EuclideanSpace ℂ n)}
    (h : Disjoint K L) : ‖K.starProjectionMatrix * L.starProjectionMatrix‖ < 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (K.starProjectionMatrix * L.starProjectionMatrix) 0, norm_zero]
    exact one_pos
  obtain ⟨x, hx, hnorm⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm
    (K.starProjectionMatrix * L.starProjectionMatrix)
  by_contra hge
  rw [not_lt, ← hnorm, toLpLin_mul (q := 2), LinearMap.comp_apply,
    Submodule.toEuclideanLin_starProjectionMatrix, Submodule.toEuclideanLin_starProjectionMatrix]
    at hge
  change 1 ≤ ‖K.starProjection (L.starProjection x)‖ at hge
  have h1 : ‖L.starProjection x‖ ≤ 1 := (L.norm_starProjection_apply_le x).trans_eq hx
  have hK : L.starProjection x ∈ K := by
    exact (K.mem_iff_norm_starProjection _).mpr
      (le_antisymm (K.norm_starProjection_apply_le _) (h1.trans hge))
  have h0 := Submodule.disjoint_def.mp h _ hK (L.starProjection_apply_mem x)
  rw [h0, map_zero, norm_zero] at hge
  exact absurd hge (not_le.mpr one_pos)

/-- **Two distinguishable vectors.** If two unit vectors are fixed by a projection \(P\) and an
operator \(O\) has expectation \(1\) in the first and at most \(c\) in absolute value in the
second, then \(POP\) is at distance at least \((1-c)/2\) from every multiple of \(P\). -/
theorem le_norm_compression_sub_smul {P O : Matrix n n ℂ} (hP : IsStarProjection P)
    {φ ψ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (hPφ : toEuclideanLin P φ = φ)
    (hPψ : toEuclideanLin P ψ = ψ) {c : ℝ} (h1 : ⟪φ, toEuclideanLin O φ⟫_ℂ = 1)
    (h2 : ‖⟪ψ, toEuclideanLin O ψ⟫_ℂ‖ ≤ c) (t : ℂ) :
    (1 - c) / 2 ≤ ‖P * O * P - t • P‖ := by
  have hsymm : (toEuclideanLin P).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hP.isSelfAdjoint
  have key : ∀ χ : EuclideanSpace ℂ n, ‖χ‖ = 1 → toEuclideanLin P χ = χ →
      ‖⟪χ, toEuclideanLin O χ⟫_ℂ - t‖ ≤ ‖P * O * P - t • P‖ := by
    intro χ hχ hPχ
    have h : ⟪χ, toEuclideanLin (P * O * P - t • P) χ⟫_ℂ =
        ⟪χ, toEuclideanLin O χ⟫_ℂ - t := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hPχ, inner_sub_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hχ, toLpLin_mul (q := 2),
        toLpLin_mul (q := 2), LinearMap.comp_apply, LinearMap.comp_apply, hPχ, ← hsymm, hPχ]
      simp
    rw [← h]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hχ, one_mul]
    simpa only [hχ, mul_one] using norm_toEuclideanLin_apply_le (P * O * P - t • P) χ
  have hk1 := key φ hφ hPφ
  have hk2 := key ψ hψ hPψ
  rw [h1] at hk1
  have h3 : 1 - c ≤ ‖(1 : ℂ) - ⟪ψ, toEuclideanLin O ψ⟫_ℂ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ⟪ψ, toEuclideanLin O ψ⟫_ℂ
    rw [norm_one] at this
    linarith
  have h4 : ‖(1 : ℂ) - ⟪ψ, toEuclideanLin O ψ⟫_ℂ‖ ≤
      ‖(1 : ℂ) - t‖ + ‖⟪ψ, toEuclideanLin O ψ⟫_ℂ - t‖ := by
    rw [← sub_sub_sub_cancel_right (1 : ℂ) ⟪ψ, toEuclideanLin O ψ⟫_ℂ t]
    exact norm_sub_le _ _
  linarith

end Matrix

namespace MPSTensor

open ManyBody MPTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The projection onto the open-chain vectors of \(n\) sites, placed inside a longer open chain,
fixes the open-chain vectors of the longer chain. -/
theorem toEuclideanLin_placeAlong_starProjectionMatrix_groundSpace {D : ℕ}
    (A : MPTensor α (Fin D)) {m n N : ℕ} (h : m + n ≤ N) {ψ : EuclideanSpace ℂ (Fin N → α)}
    (hψ : ψ ∈ (groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :
    toEuclideanLin (placeAlong (X := fun _ : Fin N ↦ α) (chainWindow m h)
      ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix)
        ψ = ψ := by
  rw [mem_map_groundSpace_iff, groundSpace, LinearMap.mem_range] at hψ
  obtain ⟨Y, hY⟩ := hψ
  have hfix : ∀ f ∈ groundSpace A n,
      ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
        *ᵥ f = f := by
    intro f hf
    have h' := LinearMap.congr_fun (Submodule.toEuclideanLin_starProjectionMatrix
      ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) (WithLp.toLp 2 f)
    rw [toLpLin_apply, WithLp.ofLp_toLp] at h'
    have hmem : WithLp.toLp 2 f ∈
        (groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap :=
      (mem_map_groundSpace_iff A n _).mpr hf
    exact WithLp.toLp_injective 2
      (h'.trans (Submodule.starProjection_eq_self_iff.mpr hmem))
  rw [toLpLin_apply]
  refine (WithLp.ofLp_injective 2) (funext fun σ ↦ ?_)
  have hone := placeAlong_chainWindow_mulVec_apply h (1 : Matrix (Fin n → α) (Fin n → α) ℂ)
    (WithLp.ofLp ψ) σ
  rw [placeAlong_one, one_mulVec, one_mulVec] at hone
  rw [WithLp.ofLp_toLp, placeAlong_chainWindow_mulVec_apply h, hfix, hone]
  change contiguousRestrictₗ m n σ ((WithLp.linearEquiv 2 ℂ (NSiteSpace α N)) ψ) ∈ groundSpace A n
  rw [← hY]
  exact contiguousRestrictₗ_groundSpaceMap_mem_groundSpace h σ Y

/-- **Several blocks violate local indistinguishability on open intervals.** For at least two
normal blocks, no two of them related by a gauge and a scalar, there are \(ε>0\) and, for every
sufficiently large \(n\), an operator \(O\) of norm at most \(1\) on \(n\) sites such that, for
all \(m,m'\), the compression of \(O\) to the ground space of \(m+n+m'\) sites is at distance at
least \(ε\) from every multiple of the ground projection. The operator is the projection onto the
open-chain vectors of one block. This is the failure of the conclusion of arXiv:1306.4003,
Theorem `thm:MPS-LTQO`, without injectivity. -/
theorem exists_le_norm_groundSpace_compression_sub_toTensorFromBlocks {k : ℕ} {dim : Fin k → ℕ}
    [∀ j, NeZero (dim j)] (μ : Fin k → ℂ) (A : (j : Fin k) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S n : ℕ} (hS : 0 < S) (hSpan : WordTupleSpanTop A S) (hn : S + 1 ≤ n)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Matrix (Fin n → α) (Fin n → α) ℂ, ‖O‖ ≤ 1 ∧ ∀ (m m' : ℕ) (t : ℂ),
      let P := ((groundSpace (toTensorFromBlocks (μ := μ) A) (m + n + m')).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
      let O' := placeAlong (X := fun _ ↦ α) (chainWindow m (Nat.le_add_right (m + n) m')) O
      ε ≤ ‖P * O' * P - t • P‖ := by
  let G (j : Fin k) (N : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin N → α)) :=
    (groundSpace (A j) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  have hdisj : Disjoint (G j₁ n) (G j₂ n) := by
    have h := (groundSpace_iSupIndep_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_ge A hS hSpan (by omega : S ≤ n))).pairwiseDisjoint hj
    exact Submodule.disjoint_map (WithLp.linearEquiv 2 ℂ (NSiteSpace α n)).symm.injective h
  have hlt := norm_starProjectionMatrix_mul_lt_one hdisj
  set c := ‖(G j₁ n).starProjectionMatrix * (G j₂ n).starProjectionMatrix‖ with hc
  refine ⟨(1 - c) / 2, by linarith, (G j₁ n).starProjectionMatrix,
    (Submodule.isStarProjection_starProjectionMatrix _).norm_le, fun m m' t ↦ ?_⟩
  intro P O'
  have hle : ∀ j, G j (m + n + m') ≤ (groundSpace (toTensorFromBlocks (μ := μ) A)
      (m + n + m')).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := fun j ↦ by
    refine Submodule.map_mono ?_
    rw [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ]
    exact le_iSup (fun j ↦ groundSpace (A j) (m + n + m')) j
  have hunit : ∀ j, ∃ ψ ∈ G j (m + n + m'), ‖ψ‖ = 1 := fun j ↦ by
    have hne := mpvState_ne_zero_of_isNBlkInjective (isNBlkInjective_of_wordTupleSpanTop A hSpan j)
      hS (N := m + n + m') (by omega)
    have hmem : mpvState (A j) (m + n + m') ∈ G j (m + n + m') :=
      (mem_map_groundSpace_iff (A j) _ _).mpr (mpv_mem_groundSpace (A j) _)
    refine ⟨((‖mpvState (A j) (m + n + m')‖⁻¹ : ℝ) : ℂ) • mpvState (A j) (m + n + m'),
      Submodule.smul_mem _ _ hmem, ?_⟩
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hPfix : ∀ j, ∀ ψ ∈ G j (m + n + m'), toEuclideanLin P ψ = ψ := fun j ψ hψ ↦ by
    simp only [P, Submodule.toEuclideanLin_starProjectionMatrix]
    exact Submodule.starProjection_eq_self_iff.mpr (hle j hψ)
  obtain ⟨φ, hφG, hφ⟩ := hunit j₁
  obtain ⟨ψ, hψG, hψ⟩ := hunit j₂
  refine le_norm_compression_sub_smul (Submodule.isStarProjection_starProjectionMatrix _) hφ hψ
    (hPfix j₁ φ hφG) (hPfix j₂ ψ hψG) ?_ ?_ t
  · rw [toEuclideanLin_placeAlong_starProjectionMatrix_groundSpace (A j₁) _ hφG,
      inner_self_eq_norm_sq_to_K, hφ]
    simp
  · have hfix := toEuclideanLin_placeAlong_starProjectionMatrix_groundSpace (A j₂)
      (Nat.le_add_right (m + n) m') hψG
    have hmul : toEuclideanLin O' ψ = toEuclideanLin
        (placeAlong (X := fun _ ↦ α) (chainWindow m (Nat.le_add_right (m + n) m'))
          ((G j₁ n).starProjectionMatrix * (G j₂ n).starProjectionMatrix)) ψ := by
      rw [placeAlong_mul, toLpLin_mul (q := 2), LinearMap.comp_apply, hfix]
    rw [hmul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hψ, one_mul]
    refine le_trans ?_ (norm_placeAlong_le (X := fun _ ↦ α)
      (chainWindow m (Nat.le_add_right (m + n) m')) _)
    simpa only [hψ, mul_one] using norm_toEuclideanLin_apply_le
      (placeAlong (X := fun _ ↦ α) (chainWindow m (Nat.le_add_right (m + n) m'))
        ((G j₁ n).starProjectionMatrix * (G j₂ n).starProjectionMatrix)) ψ

open Fin.CommRing in
/-- **Several blocks bound the decay function of the ring from below.** Let the tuples of words of
length \(S\ge1\) of at least two blocks span the product of the matrix algebras, and let
\(R\ge S+1\). There are \(ε>0\) and a radius \(r\) such that, whenever the parent Hamiltonian of
range \(R\) of the block sum on a ring satisfies the condition of local topological quantum order
of arXiv:1109.1588, Definition `def:local_tqo`, with a function \(Δ\) at a scale \(M\ge r\), one
has \(Δ(l)\geε\) for all \(1\le l\le M\) with \(2(r+l)+1<N\). -/
theorem exists_le_of_parentRingInteraction_toTensorFromBlocks_localTQO {k : ℕ}
    {dim : Fin k → ℕ} [∀ j, NeZero (dim j)] (μ : Fin k → ℂ)
    (A : (j : Fin k) → MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, ∀ (N : ℕ) [NeZero N] (M : ℕ) (Δ : ℕ → ℝ), r ≤ M →
      (∀ (u : Fin N) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M →
        ∀ O ∈ supportedOperators (fun _ : Fin N ↦ α) (graphBall (SimpleGraph.cycleGraph N) u r),
          let P := kernelProjection
            ((parentRingInteraction (toTensorFromBlocks (μ := μ) A) R N).partialHamiltonian
              {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
                graphBall (SimpleGraph.cycleGraph N) u (r + l)})
          ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * Δ l) →
      ∀ l : ℕ, 1 ≤ l → l ≤ M → 2 * (r + l) + 1 < N → ε ≤ Δ l := by
  have : Nonempty α := nonempty_of_isNBlkInjective hS (isNBlkInjective_of_wordTupleSpanTop A
    hSpan j₁)
  obtain ⟨ε, hε, O, hO, hbound⟩ := exists_le_norm_groundSpace_compression_sub_toTensorFromBlocks
    μ A hμ hS hSpan (n := 2 * R + 1) (by omega) hj
  refine ⟨ε, hε, R, fun N _ M Δ hRM hTQO l hl hlM hN ↦ ?_⟩
  have hW : l + (2 * R + 1) + l < N := by omega
  set u : Fin N := ((R + l : ℕ) : Fin N) with hu
  set w := ringWindow hW.le (u - ((R + l : ℕ) : Fin N)) with hw
  have hball : graphBall (SimpleGraph.cycleGraph N) u (R + l) = Finset.univ.map w :=
    graphBall_cycleGraph_eq_map_ringWindow u (by ring) hW.le
  have hsub : graphBall (SimpleGraph.cycleGraph N) u R =
      Finset.univ.map ((chainWindow l (Nat.le_add_right (l + (2 * R + 1)) l)).trans w) := by
    rw [hw, chainWindow_trans_ringWindow, graphBall_cycleGraph_eq_map_ringWindow u rfl (by omega)]
    congr 2
    rw [Nat.cast_add]
    ring
  have hmem : placeAlong (X := fun _ : Fin N ↦ α)
      ((chainWindow l (Nat.le_add_right (l + (2 * R + 1)) l)).trans w) O ∈
        supportedOperators (fun _ : Fin N ↦ α) (graphBall (SimpleGraph.cycleGraph N) u R) := by
    rw [hsub]
    exact placeAlong_mem_supportedOperators (X := fun _ : Fin N ↦ α) _ O
  have hker : kernelProjection (parentChainInteraction (toTensorFromBlocks (μ := μ) A) R
      (l + (2 * R + 1) + l)).hamiltonian = ((groundSpace (toTensorFromBlocks (μ := μ) A)
        (l + (2 * R + 1) + l)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
      := by
    rw [kernelProjection_eq_starProjectionMatrix_ker
      (posSemidef_hamiltonian_parentChainInteraction _ R _).isHermitian]
    exact Submodule.starProjectionMatrix_congr
      (ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
        μ A hμ hS hSpan hR (show R ≤ l + (2 * R + 1) + l by omega))
  have h := hTQO u R l hRM hl hlM _ hmem
  simp only [hball] at h
  rw [hw, kernelProjection_parentRingInteraction_map_ringWindow _ (by omega) hW, ← hw,
    ← placeAlong_placeAlong (X := fun _ : Fin N ↦ α), hker,
    norm_compression_placeAlong (X := fun _ : Fin N ↦ α) w, norm_placeAlong, norm_placeAlong] at h
  have hle : ε ≤ ‖O‖ * Δ l := (hbound l l _).trans h
  have hΔ : 0 < Δ l := by
    by_contra hneg
    exact absurd (hε.trans_le hle)
      (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg O) (not_lt.mp hneg)))
  exact hle.trans (mul_le_of_le_one_left hΔ.le hO)

open Fin.CommRing in
/-- **Several blocks have no local topological quantum order.** For normal blocks, no two of them
related by a gauge and a scalar, with nonzero weights and at least two of them, there is a range
\(R₀\) such that for every \(R\ge R₀\) and every function \(Δ\) tending to zero, the parent
Hamiltonians of range \(R\) of the block sum violate the condition of arXiv:1109.1588, Definition
`def:local_tqo`, with \(Δ\) at every sufficiently large scale \(M\), on every ring of more than
\(4M+1\) sites. -/
theorem not_parentRingInteraction_toTensorFromBlocks_localTQO {k : ℕ} {dim : Fin k → ℕ}
    [∀ j, NeZero (dim j)] (μ : Fin k → ℂ) (A : (j : Fin k) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hNormal : ∀ j, Kraus.IsNormal (A j))
    (hDistinct : BlocksNotGaugePhaseEquiv A) (hk : 2 ≤ k) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ Δ : ℕ → ℝ, Filter.Tendsto Δ Filter.atTop (nhds 0) →
      ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ (N : ℕ) [NeZero N], 4 * M + 1 < N →
        ¬ ∀ (u : Fin N) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M →
          ∀ O ∈ supportedOperators (fun _ : Fin N ↦ α) (graphBall (SimpleGraph.cycleGraph N) u r),
            let P := kernelProjection
              ((parentRingInteraction (toTensorFromBlocks (μ := μ) A) R N).partialHamiltonian
                {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
                  graphBall (SimpleGraph.cycleGraph N) u (r + l)})
            ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * Δ l := by
  obtain ⟨S, hS, hSpan⟩ := exists_positive_wordTupleSpanTop_of_isNormal hNormal
    (fun j ↦ NeZero.pos (dim j)) hDistinct
  refine ⟨S + 1, fun R hR Δ hΔ ↦ ?_⟩
  obtain ⟨ε, hε, r, hr⟩ := exists_le_of_parentRingInteraction_toTensorFromBlocks_localTQO μ A hμ
    hS hSpan hR (j₁ := ⟨0, by omega⟩) (j₂ := ⟨1, by omega⟩) (by simp)
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp (hΔ.eventually (gt_mem_nhds hε))
  refine ⟨max r (max 1 l₀), fun M hM N _ hN hTQO ↦ ?_⟩
  have h1 : r ≤ M := (le_max_left _ _).trans hM
  have h2 : max 1 l₀ ≤ M := (le_max_right _ _).trans hM
  have h := hr N M Δ h1 hTQO M ((le_max_left _ _).trans h2) le_rfl (by omega)
  exact absurd (hl₀ M ((le_max_right _ _).trans h2)) (not_lt.mpr h)

end MPSTensor
