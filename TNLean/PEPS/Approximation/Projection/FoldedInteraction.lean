/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Support
public import TNLean.PEPS.AreaLaw.RangeSquareGroundState
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# Gapped tori as open finite-range ground states

Group terms with identical folded footprints to satisfy the
one-term-per-support convention of the open-square theorem. This is
a reindexing of the full Hamiltonian. No edge term is deleted.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

open scoped Matrix.Norms.L2Operator

namespace Fold

variable {k m q : ℕ} [NeZero m] {J E Δ : ℝ} (hk : 0 < k) (hs : k ≤ 2 * m)
  (Φ : Interaction (Qudits (Site (2 * m)) q)
    fun x ↦ Finset.univ.map (window hs x))

/-- Combine all anchored terms having the same image after folding. -/
noncomputable def collect : PlaneInteraction (rectangularDomain m m) (q ^ 4) (4 * k) where
  term S := ∑ x : Site (2 * m) with support hk hs x = S,
    reindex (config m q) (config m q) (Φ.term x)
  mem S := by
    apply Subalgebra.sum_mem
    intro x hx
    exact (Finset.mem_filter.mp hx).2 ▸ reindex_supported hk hs x (Φ.mem x)

theorem collect_sum :
    (collect hk hs Φ).hamiltonian = reindex (config m q) (config m q) Φ.hamiltonian := by
  unfold LocalInteraction.hamiltonian
  rw [← coe_reindexLinearEquiv ℂ ℂ, map_sum]
  exact Finset.sum_fiberwise Finset.univ (support hk hs)
    (fun x ↦ reindex (config m q) (config m q) (Φ.term x))

theorem hermitian (hh : ∀ x, (Φ.term x).IsHermitian)
    (S : AdmissibleSupport (rectangularDomain m m) (4 * k)) :
    ((collect hk hs Φ).term S).IsHermitian := by
  apply IsSelfAdjoint.isHermitian
  unfold collect
  apply isSelfAdjoint_sum
  exact fun x _ ↦ ((isHermitian_reindex_iff _).mpr (hh x)).isSelfAdjoint

/-- A range and strength bound uniform in the torus side. -/
theorem strength (hJ : 0 < J) (hn : ∀ x, ‖Φ.term x‖ ≤ J)
    (S : AdmissibleSupport (rectangularDomain m m) (4 * k)) :
    ‖(collect hk hs Φ).term S‖ ≤ (4 * (k : ℝ) ^ 2) * J := by
  have h (x : Site (2 * m)) : ‖reindex (config m q) (config m q) (Φ.term x)‖ ≤ J := by
    rw [l2_opNorm_reindex]
    exact hn x
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ ↦ h x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast anchors_le hk hs S) hJ.le

include hk in
/-- The gap, ground line and state norm transfer without loss. -/
theorem range_ground (hJ : 0 < J) (hh : ∀ x, (Φ.term x).IsHermitian)
    (hn : ∀ x, ‖Φ.term x‖ ≤ J) {Ω : Ket (Site (2 * m)) q} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E Δ) (hline : groundSpace Φ.hamiltonian E = ℂ ∙ Ω) :
    IsRangeSquareGroundState (q ^ 4) (4 * k) (4 * (k : ℝ) ^ 2 * J) Δ m (ket m q Ω) := by
  refine ⟨collect hk hs Φ, hermitian hk hs Φ hh, strength hk hs Φ hJ hn, E,
    (norm_rectangleAreaLawState _).trans (((ket m q).norm_map Ω).trans hΩ), ?_⟩
  rw [collect_sum]
  exact ⟨(isGapped_reindex_iff _).mpr hgap, groundSpace_reindex_eq_span _ hline⟩

end Fold

end TNLean.PEPS.Approximation.Projection
