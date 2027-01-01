/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.LocalLimit

/-!
# The one-letter case

A physical alphabet of size one needs no records. The constant
bond-one tensor has the same local states as every unit target.
-/

@[expose] public section

open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Periodic

namespace Entry

/-- The scalar one at every site and every bond label. -/
def scalar : Entry 1 1 := fun _ _ _ _ _ ↦ 1

theorem norm_raw_scalar (n : ℕ) : ‖scalar.raw n‖ = 1 := by
  have : Fact (2 < n + 3) := ⟨by omega⟩
  have ht : ‖scalar.raw n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
    simp only [raw, vector, WithLp.ofLp_toLp, stateCoeff_torusSiteTensor,
      Fintype.sum_unique, scalar, Finset.prod_const_one, norm_one, one_pow]
  exact (sq_eq_one_iff.mp ht).resolve_right (neg_one_lt_zero.trans_le (norm_nonneg _)).ne'

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]

private theorem same (e : W ↪ V) (ψ φ : Ket V 1) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    marginal e ψ = marginal e φ := by
  classical
  have he : trace (marginal e ψ) = trace (marginal e φ) := by
    simp only [marginal, trace_submatrix_equiv, trace_regionState_eq_one hψ,
      trace_regionState_eq_one hφ]
  rw [trace, trace, Fintype.sum_unique, Fintype.sum_unique] at he
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  exact he

omit [Fintype V] [DecidableEq V] in
theorem approximates_one_letter [DecidableEq W] {r : ℕ} (w : W ↪ Point r)
    {Ω : Family 1} (hΩ : ∀ᶠ n in atTop, ‖Ω n‖ = 1) : scalar.Approximates w Ω 0 := by
  have hn (n : ℕ) : scalar.raw n ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_raw_scalar]; exact one_ne_zero)
  refine ⟨Eventually.of_forall hn, 0, ⟨le_rfl, le_rfl⟩, fun v ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hΩ, eventually_ge_atTop r] with n hu he
  simp only [observation, dite_eq_left (show r ≤ n + 3 by omega),
    same _ _ _ (normalized_on (hn n)) hu, sub_self, traceNorm_zero]

end Entry

end TNLean.PEPS.Approximation.Periodic
