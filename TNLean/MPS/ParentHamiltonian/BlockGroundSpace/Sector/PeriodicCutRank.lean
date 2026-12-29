/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CyclicBoundaryDimension
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockSchmidtRank

/-!
# Exact support and Schmidt rank of periodic block sums

For a compatible ring, simultaneous spanning on the *complement* identifies
the support of any interval with the sum of the local block spaces. Once both
sides are long enough the sum is direct. The exact Schmidt rank is then
\(\sum_{j,u} d_{j,u} d_{j,u+R}\), where \(d_{j,u}\) are the sector dimensions
of block \(j\) and \(R\) is the length of the interval. No common blocking or
lower bound on the magnitudes of the nonzero coefficients is needed.

This strengthens the injective cut argument of Pérez-García, Verstraete,
Wolf and Cirac (arXiv:quant-ph/0608197, proof of the W-state corollary,
lines 2193–2204) to an equality and extends it to genuinely periodic blocks.
-/

@[expose] public section

noncomputable section

open MPTensor ManyBody
open scoped BigOperators

namespace MPSTensor

variable {α : Type*} {D R S r : ℕ} {dim period : Fin r → ℕ}
  (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)

variable [Fintype α]

/-- Isolate a matrix in any single periodic block, with no divisibility
assumption on the word length. -/
theorem single_mem_span_wordTuple_of_isPeriodic_of_sum_le
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hsum : ∑ j, dim j ≤ D) (hS : periodicWordSpanBound D ≤ S)
    (j : Fin r) {X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ}
    (hX : X ∈ Kraus.wordSpan (A j) S) :
    Pi.single j X ∈ Submodule.span ℂ (Set.range (wordTuple A S)) := by
  apply mem_span_wordTuple_of_isPeriodic_of_sum_le A hper hsep hsum hS
  intro k
  by_cases hkj : k = j
  · subst k
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hkj]
    exact Submodule.zero_mem _

/-- An explicit length for the independence of the original, unblocked
periodic local spaces. No common period enters the bound. -/
theorem groundSpace_iSupIndep_of_isPeriodic_of_sum_le
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hsum : ∑ j, dim j ≤ D) (hR : periodicWordSpanBound D ≤ R) :
    iSupIndep fun j ↦ groundSpace (A j) R := by
  refine groundSpace_iSupIndep_of_mem_span_wordTuple A fun j σ ↦
    single_mem_span_wordTuple_of_isPeriodic_of_sum_le A hper hsep hsum hR j ?_
  simpa only [List.length_ofFn, wordTuple] using Kraus.evalWord_mem_wordSpan (A j) (List.ofFn σ)

/-- All local states of a contributing block are reached by isolating one
boundary of opposite cyclic degree in the span on the complementary arc. -/
theorem exists_boundary_mem_span_wordTuple_of_isPeriodic_of_sum_le
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hsum : ∑ j, dim j ≤ D) (hS : periodicWordSpanBound D ≤ S)
    (j : Fin r) (hdvd : period j ∣ R + S)
    (ψ : NSiteSpace α R) (hψ : ψ ∈ groundSpace (A j) R) :
    ∃ X, Pi.single j X ∈ Submodule.span ℂ (Set.range (wordTuple A S)) ∧
      groundSpaceMap (A j) R X = ψ := by
  have : NeZero (period j) := ⟨(hper j).period_pos.ne'⟩
  have hd : dim j ≤ D :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  obtain ⟨C⟩ := (exists_cyclic_wordSpan_eq_of_isPeriodic (A j) (hper j) hd).2
  obtain ⟨X, hX, rfl⟩ := C.exists_boundary hψ
  refine ⟨X, single_mem_span_wordTuple_of_isPeriodic_of_sum_le A hper hsep hsum hS j ?_, rfl⟩
  rwa [C.wordSpan_eq _ hS, ← cyclicBoundarySpace_eq_cyclicMatrixSubspace_of_dvd C.Q hdvd]

/-- The support of the reduced state is exactly the sum of the local spaces.
Only the complementary arc must be long and its length can have any residue. -/
theorem span_append_sum_mpv_eq_iSup_of_isPeriodic_of_sum_le
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hc : ∀ j, c j ≠ 0) (hdvd : ∀ j, period j ∣ R + S)
    (hsum : ∑ j, dim j ≤ D) (hS : periodicWordSpanBound D ≤ S) :
    Submodule.span ℂ (Set.range fun τ : Fin S → α ↦ fun σ : Fin R → α ↦
      (∑ j, c j • mpv (A j) (N := R + S)) (Fin.append σ τ)) =
      ⨆ j, groundSpace (A j) R :=
  span_append_sum_mpv_eq_iSup_of_mem_span_wordTuple A c hc fun j ↦
    exists_boundary_mem_span_wordTuple_of_isPeriodic_of_sum_le A hper hsep hsum hS j (hdvd j)

/-- The exact Schmidt rank of a weighted sum of inequivalent periodic blocks
is the sum of the local dimensions, with quadratic thresholds on both arcs. -/
theorem cutRank_sum_mpv_of_isPeriodic_of_sum_le
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hc : ∀ j, c j ≠ 0) (hdvd : ∀ j, period j ∣ R + S)
    (hsum : ∑ j, dim j ≤ D) (hR : periodicWordSpanBound D ≤ R)
    (hS : periodicWordSpanBound D ≤ S) :
    cutRank (interval (R + S) 0 R) (∑ j, c j • mpv (A j) (N := R + S)) =
      ∑ j, Module.finrank ℂ (groundSpace (A j) R) := by
  rw [MPSPreparation.cutRank_eq_finrank_span_append,
    span_append_sum_mpv_eq_iSup_of_isPeriodic_of_sum_le A c hper hsep hc hdvd hsum hS]
  exact iSupIndep.finrank_iSup
    (groundSpace_iSupIndep_of_isPeriodic_of_sum_le A hper hsep hsum hR)

/-- Exact rank of the reduced density matrix, including the dependence on
the cut length modulo the individual periods. Here the projections specify
the sectors, so the right side only involves virtual dimensions. -/
theorem rank_regionState_sum_mpvState_of_isPeriodic_of_sum_le [∀ j, NeZero (period j)]
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsep : BlocksNotGaugePhaseEquiv A)
    (hc : ∀ j, c j ≠ 0) (hdvd : ∀ j, period j ∣ R + S)
    (hsum : ∑ j, dim j ≤ D) (hR : periodicWordSpanBound D ≤ R)
    (hS : periodicWordSpanBound D ≤ S)
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound D)) :
    (regionState (∑ j, c j • mpvState (A j) (R + S)) (interval (R + S) 0 R)).rank =
      ∑ j, ∑ u, Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q (u + R))) := by
  rw [rank_regionState_eq_cutRank]
  have hv : ⇑(∑ j, c j • mpvState (A j) (R + S)) =
      ∑ j, c j • mpv (A j) (N := R + S) := by
    funext σ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mpvState_apply,
      Pi.smul_apply]
  rw [hv, cutRank_sum_mpv_of_isPeriodic_of_sum_le A c hper hsep hc hdvd hsum hR hS]
  exact Finset.sum_congr rfl fun j _ ↦ (C j).finrank_groundSpace hR

end MPSTensor
