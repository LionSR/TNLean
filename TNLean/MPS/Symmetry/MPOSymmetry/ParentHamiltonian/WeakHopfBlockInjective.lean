/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.WeakHopfParentAverage
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Tensor.DirectSum.BoundaryDecomposition

/-!
# The weak-Hopf average on several injective blocks

Let \(A=\bigoplus_xA_x\) be a block-injective matrix product state tensor
compatible with a weak-Hopf MPO representation, whose operators may permute the
blocks or send a block to a sum of blocks. The weak-Hopf average of the projection
\(P_n\) onto the span of all blocks is \(P_n\) exactly when the represented unit
\(Q_n=\rho_n(1)\) fixes this span.

* **Blocks injective at one site**, the standing convention of arXiv:2203.12563v3,
  Section 2: compatibility gives one boundary `Z` with \(Q_n\Gamma_n(X)=\Gamma_n(Z)\)
  for all `n`, and \(Q_1=I\) gives \(\Gamma_1(Z)=\Gamma_1(X)\). The letters span the
  block algebra, so \(\Gamma_n(Z)=\Gamma_n(X)\), and \(E_n(P_n)=P_n\).
* **Blocks injective only after blocking**: the conclusion can fail, see
  `TNLean.MPS.Examples.WeakHopf.FiniteSetWeakHopfUnitObstruction`. It holds when
  the unit fixes the periodic vector of `A`: the boundaries whose vectors are fixed
  are stable under multiplication by letters, hence contain every word, and the
  words of the blocking length span the block algebra.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 2; Section 5,
  lines 1276--1320; Appendix B, lines 2463--2466.
* `docs/paper-gaps/glm23_wha_parent_completion.tex`.
-/

public section

open MPTensor

open scoped Matrix

noncomputable section

namespace MPOTensor.WeakHopfRepresentation

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H]
variable {d D L n r : ℕ} {dim : Fin r → ℕ} (W : WeakHopfRepresentation H d D)

/-- Boundary matrices of a direct sum with the same diagonal blocks give the same vectors, so a
property of the boundary vectors, linear in the boundary, that holds for all words of a length at
which the blocks are jointly injective holds for every boundary. -/
private theorem groundSpaceMap_mem_of_word {B : (k : Fin r) → MPSTensor d (dim k)}
    (hB : MPSTensor.WordTupleSpanTop B L) {n : ℕ}
    (F : Submodule ℂ (MPSTensor.NSiteSpace (Fin d) n))
    (hF : ∀ w : Fin L → Fin d, MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) n
      (Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) B) (List.ofFn w)) ∈ F)
    (X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) :
    MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) n X ∈ F := by
  let φ : ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ]
      MPSTensor.NSiteSpace (Fin d) n :=
    ∑ k, MPSTensor.groundSpaceMap (B k) n ∘ₗ LinearMap.proj k
  have hφ : ∀ Y, MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) n Y =
      φ (Matrix.finSigmaDiagonalBlock Y) := by
    intro Y
    rw [MPSTensor.BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock]
    simp [φ]
  have hle : (⊤ : Submodule ℂ _) ≤ F.comap φ := by
    rw [← show Submodule.span ℂ (Set.range (MPSTensor.wordTuple B L)) = ⊤ from hB,
      Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hw := hF w
    rw [hφ] at hw
    rw [SetLike.mem_coe, Submodule.mem_comap]
    convert hw using 2
    funext k
    ext a b
    simp [MPSTensor.evalWord_toTensorFromBlocks_eq_reindex_blockDiagonal, MPSTensor.wordTuple,
      Matrix.finSigmaDiagonalBlock]
  rw [hφ]
  exact hle Submodule.mem_top

/-- The represented unit fixes every boundary vector of a compatible direct sum of blocks that
are jointly injective at one site: \(Q_n\psi^n_{A,X}=\psi^n_{A,X}\) at every positive length.
Joint injectivity at one site is the standing convention of arXiv:2203.12563v3, Section 2. -/
theorem rep_one_mulVec_mpvWithBoundary_of_wordTupleSpanTop_one
    {B : (k : Fin r) → MPSTensor d (dim k)}
    (h : IsBoundaryCompatible W.tensor (toTensorFromBlocks (fun _ ↦ 1) B))
    (hB : MPSTensor.WordTupleSpanTop B 1)
    (X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) (hn : 0 < n) :
    W.rep n 1 *ᵥ MPSTensor.mpvWithBoundary (toTensorFromBlocks (fun _ ↦ 1) B) X =
      (MPSTensor.mpvWithBoundary (toTensorFromBlocks (fun _ ↦ 1) B) X :
        (Fin n → Fin d) → ℂ) := by
  obtain ⟨Z, hZ⟩ := h (W.boundary 1) X
  simp only [NonunitalWeakHopfRepresentation.mpoWithBoundary_boundary,
    MPSTensor.mpvWithBoundary_eq_groundSpaceMap] at hZ ⊢
  rw [hZ n hn]
  have h1 : ∀ i, Matrix.trace (toTensorFromBlocks (fun _ ↦ 1) B i * (Z - X)) = 0 := by
    intro i
    have := congrFun (hZ 1 Nat.one_pos) (fun _ ↦ i)
    rw [W.rep_one_length_one, Matrix.one_mulVec] at this
    simpa [MPSTensor.groundSpaceMap_apply, Matrix.mul_sub, sub_eq_zero] using this.symm
  rw [← sub_eq_zero, ← map_sub]
  funext σ
  let ℓ : ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ] ℂ :=
    ∑ k, Matrix.traceLinearMap _ ℂ ℂ ∘ₗ
      LinearMap.mulRight ℂ (Matrix.finSigmaDiagonalBlock (Z - X) k) ∘ₗ LinearMap.proj k
  have hword : ∀ w : List (Fin d),
      Matrix.trace (Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) B) w * (Z - X)) =
        ℓ fun k ↦ Kraus.evalWord (B k) w := by
    intro w
    rw [MPSTensor.trace_evalWord_toTensorFromBlocks_mul]
    simp [ℓ]
  have hℓ : ℓ = 0 := by
    refine LinearMap.ext_on (show Submodule.span ℂ (Set.range (MPSTensor.wordTuple B 1)) = ⊤
      from hB) ?_
    rintro _ ⟨w, rfl⟩
    have := hword (List.ofFn w)
    rw [show Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) B) (List.ofFn w) =
      toTensorFromBlocks (fun _ ↦ 1) B (w 0) by simp, h1] at this
    exact this.symm
  rw [MPSTensor.groundSpaceMap_apply, hword, hℓ]
  rfl

/-- **The weak-Hopf average of the support projection for several injective blocks.** For a
direct sum of blocks jointly injective at one site and compatible with the MPO, whatever the
action does to the blocks, \(E_n(P_n)=P_n\) at every positive length, where \(P_n\) projects onto
the span of all blocks. Source: arXiv:2203.12563v3, Section 5, lines 1276--1320, and Appendix B,
lines 2463--2466, under the standing convention of Section 2 on injective blocks. -/
theorem weakHopfAverage_starProjection_of_wordTupleSpanTop_one
    {B : (k : Fin r) → MPSTensor d (dim k)}
    (h : IsBoundaryCompatible W.tensor (toTensorFromBlocks (fun _ ↦ 1) B))
    (hB : MPSTensor.WordTupleSpanTop B 1) (hn : 0 < n) :
    W.weakHopfAverage n ((MPSTensor.groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap =
      ((MPSTensor.groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap :=
  (W.weakHopfAverage_starProjection_eq_self_iff h hn).mpr
    fun X ↦ W.rep_one_mulVec_mpvWithBoundary_of_wordTupleSpanTop_one h hB X hn

/-- Under one-site joint injectivity the symmetrized parent term is the canonical one,
\(I-E_n(P_n)=I-P_n\). Source: arXiv:2203.12563v3, Appendix B, lines 2463--2466. -/
theorem one_sub_weakHopfAverage_starProjection_of_wordTupleSpanTop_one
    {B : (k : Fin r) → MPSTensor d (dim k)}
    (h : IsBoundaryCompatible W.tensor (toTensorFromBlocks (fun _ ↦ 1) B))
    (hB : MPSTensor.WordTupleSpanTop B 1) (hn : 0 < n) :
    1 - W.weakHopfAverage n ((MPSTensor.groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap =
      Matrix.toEuclideanLin (LinearMap.toMatrix'
        (MPSTensor.parentInteraction (toTensorFromBlocks (fun _ ↦ 1) B) n)) := by
  rw [W.weakHopfAverage_starProjection_of_wordTupleSpanTop_one h hB hn,
    MPSTensor.toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  rfl

/-- **Blocks injective after blocking.** If the represented unit fixes the periodic vector of a
direct sum of blocks at every positive length, and the blocks are jointly injective after
blocking `L` sites, then \(E_n(P_n)=P_n\) at every positive length. The first hypothesis holds
when the unit acts as the identity on the periodic vector of each block, and cannot be dropped.
Source: arXiv:2203.12563v3, Appendix B, lines 2463--2466. -/
theorem weakHopfAverage_starProjection_of_rep_one_mulVec_periodic
    {B : (k : Fin r) → MPSTensor d (dim k)}
    (h : IsBoundaryCompatible W.tensor (toTensorFromBlocks (fun _ ↦ 1) B))
    (hB : MPSTensor.WordTupleSpanTop B L)
    (hunit : ∀ m, 0 < m → W.rep m 1 *ᵥ MPSTensor.mpvWithBoundary
        (toTensorFromBlocks (fun _ ↦ 1) B) 1 =
      (MPSTensor.mpvWithBoundary (toTensorFromBlocks (fun _ ↦ 1) B) 1 : (Fin m → Fin d) → ℂ))
    (hn : 0 < n) :
    W.weakHopfAverage n ((MPSTensor.groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap =
      ((MPSTensor.groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap := by
  refine (W.weakHopfAverage_starProjection_eq_self_iff h hn).mpr fun X ↦ ?_
  simp only [MPSTensor.mpvWithBoundary_eq_groundSpaceMap] at hunit ⊢
  have hword : ∀ (w : List (Fin d)) (Z : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ),
      (∀ m, 0 < m → W.rep m 1 *ᵥ MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) m Z =
        MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) m Z) →
      ∀ m, 0 < m → W.rep m 1 *ᵥ MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) m
          (Z * Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) B) w) =
        MPSTensor.groundSpaceMap (toTensorFromBlocks (fun _ ↦ 1) B) m
          (Z * Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) B) w) := by
    intro w
    induction w with
    | nil => intro Z hZ; simpa using hZ
    | cons i w ih =>
      intro Z hZ
      simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc]
      refine ih _ fun m hm ↦ ?_
      simpa only [groundSpaceMap_cons] using W.rep_one_mulVec_cons hm (hZ (m + 1) m.succ_pos) i
  exact groundSpaceMap_mem_of_word hB
    (LinearMap.eqLocus (Matrix.toLin' (W.rep n 1)) LinearMap.id)
    (fun w ↦ by simpa using hword (List.ofFn w) 1 hunit n hn) X

end MPOTensor.WeakHopfRepresentation
