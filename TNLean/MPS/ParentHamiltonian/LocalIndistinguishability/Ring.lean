/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Projection.KernelCompletion
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Analysis.Projection.MatrixStarProjection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.OpenInterval
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.ProjectionCompression
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# The parent Hamiltonian on the ring satisfies the hypotheses of the stability theorem

Let \(A\) be a matrix product tensor whose words of length \(S\ge1\) span the full matrix algebra,
and let \(R\ge S+1\). The parent Hamiltonian of range \(R\) on the ring of \(N\) sites satisfies
the hypotheses of the stability theorem of Michalakis and Zwolak, with constants independent of
\(N\):

* local topological quantum order with exponential decay, at every scale;
* local gaps bounded below by one constant, at every scale;
* a gap of the whole Hamiltonian above its ground space, which is a line.

The ground projection of a region \(B\) is the kernel projection of the sum of the terms supported
in \(B\); it is written out in the statements. The ball of radius \(s\) of the cycle graph with
\(2s+1<N\) is an arc, on which this projection is the projection onto the open-chain vectors, and
the estimate is that of an open interval. A larger ball is the whole ring, whose ground space is a
line, and the estimate is trivial there.

For \(N<R\) the interaction vanishes and every ground projection is the identity, so the
statements on the ground space assume \(R\le N\).

## Main results

* `MPSTensor.exists_parentRingInteraction_localTQO`
* `MPSTensor.exists_parentRingInteraction_localGap`
* `MPSTensor.exists_parentRingInteraction_stability_hypotheses`

## References

* Michalakis and Zwolak, arXiv:1109.1588, Definitions `def:local_tqo` and `def:local_gap`.
* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Appendix "LTQO for injective MPS",
  Theorem `thm:MPS-LTQO`.
* Fannes, Nachtergaele and Werner, *Finitely correlated states on quantum spin chains*,
  Commun. Math. Phys. 144 (1992).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The compression of an operator to a line is a multiple of the projection onto the line. -/
theorem compression_eq_trace_div_smul_of_span_singleton {P : Matrix n n ℂ}
    (hP : IsStarProjection P) (O : Matrix n n ℂ) {ψ : EuclideanSpace ℂ n}
    (hψ : P = (ℂ ∙ ψ).starProjectionMatrix) :
    P * O * P = ((P * O).trace / P.trace) • P := by
  have hmem : ∀ v, toEuclideanLin P v ∈ ℂ ∙ ψ := fun v ↦ by
    rw [hψ, Submodule.toEuclideanLin_starProjectionMatrix]
    exact (ℂ ∙ ψ).starProjection_apply_mem v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (toEuclideanLin O ψ))
  have h : P * O * P - c • P = 0 := by
    apply toEuclideanLin.injective
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmem v)
    rw [map_sub, map_smul, map_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, toLpLin_mul (q := 2), toLpLin_mul (q := 2), LinearMap.comp_apply,
      LinearMap.comp_apply, ← ha, map_smul, map_smul, ← hc, smul_comm, sub_self]
  have h2 := norm_compression_sub_trace_div_smul_le hP O (c := c) (ε := 0) (by rw [h, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h2
  exact h2

end Matrix

namespace MPSTensor

open ManyBody MPTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [Fintype α] [DecidableEq α] in
/-- A tensor with a nonzero bond space whose words of some positive length span the matrix
algebra has a letter. -/
theorem nonempty_of_isNBlkInjective [NeZero D] {A : MPTensor α (Fin D)} {S : ℕ} (hS : 0 < S)
    (hA : Kraus.IsNBlkInjective A S) : Nonempty α := by
  by_contra hα
  have : IsEmpty (Fin S → α) := ⟨fun w ↦ hα ⟨w ⟨0, hS⟩⟩⟩
  have h := hA.span_eq_top
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  exact bot_ne_top h

/-- **The ground projection of the open chain.** For \(N\ge R\ge S+1\) the kernel projection of the
open-chain parent Hamiltonian is the projection onto the open-chain vectors. -/
theorem kernelProjection_hamiltonian_parentChainInteraction_eq [NeZero D] {A : MPTensor α (Fin D)}
    {S R N : ℕ} (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) (hRN : R ≤ N) :
    kernelProjection (parentChainInteraction A R N).hamiltonian =
      ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix := by
  have : Nonempty α := nonempty_of_isNBlkInjective hS hA
  have hGS : ∀ L, groundSpace (toTensorFromBlocks (fun _ : Fin 1 ↦ (1 : ℂ)) fun _ ↦ A) L =
      groundSpace A L := fun L ↦ by
    rw [groundSpace_toTensorFromBlocks_eq_iSup _ _ fun _ ↦ one_ne_zero, iSup_unique]
  have hker := ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
    (fun _ ↦ 1) (fun _ : Fin 1 ↦ A) (fun _ ↦ one_ne_zero) hS
    (wordTupleSpanTop_const_of_isNBlkInjective hA) hR hRN
  simp only [parentChainInteraction, parentInteraction, hGS] at hker
  rw [kernelProjection_eq_starProjectionMatrix_ker
    (posSemidef_hamiltonian_parentChainInteraction A R N).isHermitian]
  exact Submodule.starProjectionMatrix_congr hker

/-- Below the interaction range the open chain has no term. -/
theorem hamiltonian_parentChainInteraction_of_lt (A : MPTensor α (Fin D)) {R N : ℕ} (h : N < R) :
    (parentChainInteraction A R N).hamiltonian = 0 := by
  have : IsEmpty (Fin (N + 1 - R)) := by
    rw [show N + 1 - R = 0 by omega]
    infer_instance
  exact Finset.sum_of_isEmpty _

open Fin.CommRing in
/-- **The ground projection of an arc of the ring** is the ground projection of the open chain
placed on the arc. arXiv:1109.1588, Definition `defn:local_gs`. -/
theorem kernelProjection_parentRingInteraction_map_ringWindow (A : MPTensor α (Fin D)) {R N : ℕ}
    [NeZero N] (hR : 1 ≤ R) {W : ℕ} (hW : W < N) (b : Fin N) :
    kernelProjection ((parentRingInteraction A R N).partialHamiltonian
        {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
          Finset.univ.map (ringWindow hW.le b)}) =
      placeAlong (X := fun _ ↦ α) (ringWindow hW.le b)
        (kernelProjection (parentChainInteraction A R W).hamiltonian) := by
  rw [Interaction.partialHamiltonian_translationInvariant_map_ringWindow _ hR hW]
  exact kernelProjection_placeAlong (X := fun _ : Fin N ↦ α) (ringWindow hW.le b)
    (posSemidef_hamiltonian_parentChainInteraction A R W).isHermitian

/-- The ground projection of the ring is the projection onto the line of the periodic matrix
product vector. -/
theorem kernelProjection_hamiltonian_parentRingInteraction_eq [NeZero D] {A : MPTensor α (Fin D)}
    {S R N : ℕ} [NeZero N] (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R)
    (hRN : R ≤ N) :
    kernelProjection (parentRingInteraction A R N).hamiltonian =
      (ℂ ∙ mpvState A N).starProjectionMatrix := by
  have hH : (parentRingInteraction A R N).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun i ↦ posSemidef_parentRingInteraction_term A R i
  have h := (parentHamiltonian_unique_gs hA hS hR hRN).1
  rw [ManyBody.groundSpace, Complex.ofReal_zero, Module.End.eigenspace_zero] at h
  rw [kernelProjection_eq_starProjectionMatrix_ker hH.isHermitian]
  exact Submodule.starProjectionMatrix_congr h

open Fin.CommRing in
/-- **Local topological quantum order of the parent Hamiltonian on the ring.** Let the words of
length \(S\ge1\) of \(A\) span the full matrix algebra and let \(R\ge S+1\). There are \(C\) and
\(0<λ<1\) such that, on every ring of \(N\ge R\) sites with the graph distance of the cycle, for
every site \(u\), all radii \(r\) and \(l\), and every operator \(O\) supported on the ball of
radius \(r\) about \(u\), the ground projection \(P\) of the ball of radius \(r+l\) satisfies
\[
  \Bigl\|POP-\frac{\operatorname{Tr}(PO)}{\operatorname{Tr}P}P\Bigr\|\le\|O\|\,Cλ^l .
\]
This is arXiv:1109.1588, Definition `def:local_tqo`, at every scale \(M\), uniformly in \(N\);
compare arXiv:1306.4003, Theorem `thm:MPS-LTQO`. -/
theorem exists_parentRingInteraction_localTQO [NeZero D] {A : MPTensor α (Fin D)} {S R : ℕ}
    (hS : 0 < S)
    (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ ∀ (N : ℕ) [NeZero N], R ≤ N → ∀ M : ℕ,
      ∀ (u : Fin N) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M →
        ∀ O ∈ supportedOperators (fun _ : Fin N ↦ α) (graphBall (SimpleGraph.cycleGraph N) u r),
          let P := kernelProjection ((parentRingInteraction A R N).partialHamiltonian
            {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
              graphBall (SimpleGraph.cycleGraph N) u (r + l)})
          ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * (C * lam ^ l) := by
  have : Nonempty α := nonempty_of_isNBlkInjective hS hA
  obtain ⟨C, lam, hC, hl0, hl1, hbound⟩ :=
    exists_norm_groundSpace_compression_sub_le_of_isNormal ⟨S, hS, hA⟩
  refine ⟨C + 2 * (lam ^ R)⁻¹, lam, by positivity, hl0, hl1, ?_⟩
  intro N _ hRN M u r l _ _ _ O hO P
  have hC' : ∀ x : ℝ, 0 ≤ x → x * (C * lam ^ l) ≤ x * ((C + 2 * (lam ^ R)⁻¹) * lam ^ l) := by
    intro x hx
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hproj : IsStarProjection P := isStarProjection_kernelProjection_self _
  rcases lt_or_ge (2 * (r + l) + 1) N with hN | hN
  · -- the ball is an arc
    have hW : l + (2 * r + 1) + l < N := by omega
    set b := u - ((r + l : ℕ) : Fin N) with hb
    have hball : graphBall (SimpleGraph.cycleGraph N) u (r + l) =
        Finset.univ.map (ringWindow hW.le b) :=
      graphBall_cycleGraph_eq_map_ringWindow u (by ring) hW.le
    have hsub : graphBall (SimpleGraph.cycleGraph N) u r =
        Finset.univ.map ((chainWindow l (Nat.le_add_right (l + (2 * r + 1)) l)).trans
          (ringWindow hW.le b)) := by
      rw [chainWindow_trans_ringWindow, graphBall_cycleGraph_eq_map_ringWindow u rfl (by omega)]
      congr 2
      rw [hb, Nat.cast_add]
      ring
    rw [hsub] at hO
    obtain ⟨K, rfl⟩ := exists_eq_placeAlong_of_mem_supportedOperators _ hO
    have hP : P = placeAlong (X := fun _ : Fin N ↦ α) (ringWindow hW.le b)
        (kernelProjection (parentChainInteraction A R (l + (2 * r + 1) + l)).hamiltonian) := by
      rw [← kernelProjection_parentRingInteraction_map_ringWindow A (by omega) hW]
      simp only [P, hball]
    rw [norm_placeAlong, hP, ← placeAlong_placeAlong (X := fun _ : Fin N ↦ α)]
    refine (norm_compression_placeAlong (X := fun _ : Fin N ↦ α) (ringWindow hW.le b)
      _ _).trans_le ?_
    rcases lt_or_ge (l + (2 * r + 1) + l) R with hlt | hge
    · refine (norm_compression_sub_trace_div_smul_le_two_mul_norm
        (isStarProjection_kernelProjection_self _) _).trans ?_
      have h1 : 1 ≤ (lam ^ R)⁻¹ * lam ^ l := by
        rw [← div_eq_inv_mul, one_le_div (pow_pos hl0 R)]
        exact pow_le_pow_of_le_one hl0.le hl1.le (by omega)
      rw [norm_placeAlong]
      calc 2 * ‖K‖ ≤ ‖K‖ * (2 * ((lam ^ R)⁻¹ * lam ^ l)) := by
            nlinarith [norm_nonneg K]
        _ = ‖K‖ * ((0 + 2 * (lam ^ R)⁻¹) * lam ^ l) := by ring
        _ ≤ _ := by gcongr
    · rw [kernelProjection_hamiltonian_parentChainInteraction_eq hS hA hR hge]
      refine (hbound l l (2 * r + 1) l le_rfl le_rfl K).trans ?_
      rw [mul_comm (C * lam ^ l)]
      exact hC' _ (norm_nonneg K)
  · -- the ball is the whole ring
    have hP : P = (ℂ ∙ mpvState A N).starProjectionMatrix := by
      rw [← kernelProjection_hamiltonian_parentRingInteraction_eq hS hA hR hRN]
      simp only [P, graphBall_cycleGraph_eq_univ u hN,
        Interaction.partialHamiltonian_filter_subset_univ]
    rw [compression_eq_trace_div_smul_of_span_singleton hproj O hP, sub_self, norm_zero]
    positivity

open Fin.CommRing in
/-- **Local gaps of the parent Hamiltonian on the ring.** Let the words of length \(S\ge1\) of
\(A\) span the full matrix algebra and let \(R\ge S+1\). There is \(g₀>0\) such that, on every
ring, at every site \(u\) and every radius \(r\), the Hamiltonian \(H_B\) of the ball \(B\) of
radius \(r\) about \(u\) satisfies \(g₀(1-P_B)\le H_B\), and the Hamiltonian of the whole ring
satisfies the same inequality. This is arXiv:1109.1588, Definition `def:local_gap`, with a
constant lower bound, at every scale \(M\) and uniformly in \(N\). -/
theorem exists_parentRingInteraction_localGap [NeZero D] {A : MPTensor α (Fin D)} {S R : ℕ}
    (hS : 0 < S)
    (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) [NeZero N],
      (∀ M : ℕ, ∀ (u : Fin N) (r : ℕ), r ≤ M →
        (g₀ : ℂ) • (1 - kernelProjection ((parentRingInteraction A R N).partialHamiltonian
            {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
              graphBall (SimpleGraph.cycleGraph N) u r})) ≤
          (parentRingInteraction A R N).partialHamiltonian
            {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
              graphBall (SimpleGraph.cycleGraph N) u r}) ∧
      (g₀ : ℂ) • (1 - kernelProjection ((parentRingInteraction A R N).partialHamiltonian
          {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆ Finset.univ})) ≤
        (parentRingInteraction A R N).hamiltonian := by
  have hOpen := exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective hS hA hR
  obtain ⟨δ₂, hδ₂, hring⟩ :=
    exists_parentRingInteraction_gap_of_parentChainInteraction_gap A (by omega) hOpen
  obtain ⟨δ₁, hδ₁, hopen⟩ := hOpen
  have hmin : ∀ {δ : ℝ}, min δ₁ δ₂ ≤ δ → ∀ {z : ℂ}, z = 0 ∨ (δ : ℂ) ≤ z →
      z = 0 ∨ ((min δ₁ δ₂ : ℝ) : ℂ) ≤ z := fun hle _ hz ↦
    hz.imp_right (Complex.real_le_real.mpr hle).trans
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun N _ ↦ ?_⟩
  have hH : (parentRingInteraction A R N).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun i ↦ posSemidef_parentRingInteraction_term A R i
  have hglobal := hH.smul_one_sub_kernelProjection_le
    fun z hz ↦ hmin (min_le_right _ _) (hring N z hz)
  refine ⟨fun M u r _ ↦ ?_, ?_⟩
  · rcases lt_or_ge (2 * r + 1) N with hN | hN
    · simp only [graphBall_cycleGraph_eq_map_ringWindow u rfl hN.le]
      rw [kernelProjection_parentRingInteraction_map_ringWindow A (by omega) hN,
        Interaction.partialHamiltonian_translationInvariant_map_ringWindow _ (by omega) hN,
        ← placeAlong_one (X := fun _ : Fin N ↦ α) (ringWindow hN.le (u - (r : Fin N))),
        ← placeAlong_sub, ← placeAlong_smul]
      refine placeAlong_le_placeAlong (X := fun _ : Fin N ↦ α) _ ?_
      rcases lt_or_ge (2 * r + 1) R with hlt | hge
      · have h0 := hamiltonian_parentChainInteraction_of_lt A hlt
        rw [h0, kernelProjection_zero, sub_self, smul_zero]
      · exact (posSemidef_hamiltonian_parentChainInteraction A R
          (2 * r + 1)).smul_one_sub_kernelProjection_le
          fun z hz ↦ hmin (min_le_left _ _) (hopen _ hge z hz)
    · simp only [graphBall_cycleGraph_eq_univ u hN,
        Interaction.partialHamiltonian_filter_subset_univ]
      exact hglobal
  · simp only [Interaction.partialHamiltonian_filter_subset_univ]
    exact hglobal

open Fin.CommRing in
/-- **The parent Hamiltonian on the ring satisfies the hypotheses of the stability theorem.** Let
the words of length \(S\ge1\) of \(A\) span the full matrix algebra and let \(R\ge S+1\). There
are constants \(C\), \(0<λ<1\) and \(g₀>0\), independent of the system size, such that on every
ring of \(N\ge R\) sites, with the cycle graph, the parent interaction of range \(R\) has:

* supports that are nonempty, of diameter and size at most \(R\), with the norms of the terms at
  one site summing to at most \(R\), and spheres of at most \(2(d+1)\) sites;
* positive semidefinite terms, with a common nonzero kernel;
* the gap \(g₀\) above the ground space of the whole ring;
* local topological quantum order with decay \(Cλ^l\), and local gaps \(g₀\), at every scale
  \(M\).

The number of sites is at most \(2(N+1)\), so that the scale \(M=N\) is admissible; the decay
\(Cλ^l\) is faster than every power of \(l\). arXiv:1109.1588, Section `sec:ham`, item 1, and
Definitions `def:local_tqo` and `def:local_gap`. -/
theorem exists_parentRingInteraction_stability_hypotheses [NeZero D] {A : MPTensor α (Fin D)}
    {S R : ℕ}
    (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) :
    ∃ C lam g₀ : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ 0 < g₀ ∧
      (∀ q : ℕ, ∃ K : ℝ, ∀ l : ℕ, |C * lam ^ l| ≤ K / ((l : ℝ) + 1) ^ q) ∧
      ∀ (N : ℕ) [NeZero N], R ≤ N →
        ((∀ i : Fin N, ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)).Nonempty) ∧
          (∀ i : Fin N, ∀ x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
            ∀ y ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
              (SimpleGraph.cycleGraph N).edist x y ≤ R) ∧
          (∀ i : Fin N, ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)).card ≤ R) ∧
          (∀ x : Fin N, ∑ i with x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
            ‖(parentRingInteraction A R N).term i‖ ≤ R) ∧
          (∀ (x : Fin N) (d : ℕ),
            ((Finset.univ.filter fun y ↦ (SimpleGraph.cycleGraph N).edist x y = d).card : ℝ) ≤
              2 * ((d : ℝ) + 1) ^ 1)) ∧
        (∀ i, ((parentRingInteraction A R N).term i).PosSemidef) ∧
        (parentRingInteraction A R N).zeroSpace ≠ ⊥ ∧
        (g₀ : ℂ) • (1 - kernelProjection ((parentRingInteraction A R N).partialHamiltonian
            {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆ Finset.univ})) ≤
          (parentRingInteraction A R N).hamiltonian ∧
        (Fintype.card (Fin N) : ℝ) ≤ 2 * ((N : ℝ) + 1) ^ 1 ∧
        ∀ M : ℕ,
          (∀ (u : Fin N) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M →
            ∀ O ∈ supportedOperators (fun _ : Fin N ↦ α)
                (graphBall (SimpleGraph.cycleGraph N) u r),
              let P := kernelProjection ((parentRingInteraction A R N).partialHamiltonian
                {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
                  graphBall (SimpleGraph.cycleGraph N) u (r + l)})
              ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * (C * lam ^ l)) ∧
          (∀ (u : Fin N) (r : ℕ), r ≤ M →
            (g₀ : ℂ) • (1 - kernelProjection ((parentRingInteraction A R N).partialHamiltonian
                {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
                  graphBall (SimpleGraph.cycleGraph N) u r})) ≤
              (parentRingInteraction A R N).partialHamiltonian
                {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
                  graphBall (SimpleGraph.cycleGraph N) u r}) := by
  obtain ⟨C, lam, hC, hl0, hl1, hTQO⟩ := exists_parentRingInteraction_localTQO hS hA hR
  obtain ⟨g₀, hg₀, hgap⟩ := exists_parentRingInteraction_localGap hS hA hR
  refine ⟨C, lam, g₀, hC, hl0, hl1, hg₀, fun q ↦ ?_, fun N _ hRN ↦ ?_⟩
  · have hlim : Filter.Tendsto (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ) ^ q * lam ^ (l + 1)) Filter.atTop
        (nhds 0) :=
      (tendsto_pow_const_mul_const_pow_of_lt_one q hl0.le hl1).comp (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨B, hB⟩ := hlim.bddAbove_range
    refine ⟨C * (lam⁻¹ * B), fun l ↦ ?_⟩
    have hl : (0 : ℝ) < ((l : ℝ) + 1) ^ q := by positivity
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hl]
    have h := hB (Set.mem_range_self l)
    simp only [Nat.cast_add, Nat.cast_one] at h
    calc C * lam ^ l * ((l : ℝ) + 1) ^ q
        = C * (lam⁻¹ * (((l : ℝ) + 1) ^ q * lam ^ (l + 1))) := by
          rw [pow_succ]
          field_simp
      _ ≤ C * (lam⁻¹ * B) := by gcongr
  · obtain ⟨h1, h2, h3, h4, h5⟩ := translationInvariant_uniformlyLocal (N := N)
      (show 1 ≤ R by omega) (LinearMap.toMatrix' (parentInteraction A R))
    have hnorm : ‖LinearMap.toMatrix' (parentInteraction A R)‖ ≤ 1 :=
      (isStarProjection_toMatrix'_parentInteraction A R).norm_le
    refine ⟨⟨h1, h2, h3, fun x ↦ (h4 x).trans ?_, h5⟩,
      fun i ↦ posSemidef_parentRingInteraction_term A R i, ?_, (hgap N).2, ?_,
      fun M ↦ ⟨hTQO N hRN M, (hgap N).1 M⟩⟩
    · exact mul_le_of_le_one_right (Nat.cast_nonneg R) hnorm
    · obtain ⟨hline, hne⟩ := parentHamiltonian_unique_gs hA hS hR hRN
      rw [Interaction.zeroSpace_eq_groundSpace fun i ↦ posSemidef_parentRingInteraction_term A R i,
        hline]
      simpa [Submodule.span_singleton_eq_bot] using hne
    · rw [Fintype.card_fin, pow_one]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith

end MPSTensor
