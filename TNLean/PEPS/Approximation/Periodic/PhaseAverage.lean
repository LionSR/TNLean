/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Window
public import TNLean.PEPS.Approximation.Periodic.Mixture
public import TNLean.PEPS.Approximation.Periodic.ClockLimit
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Local marginals of the single-tensor torus PEPS

At every anchor we get the same average over the two phases.
Consequently a matrix of fixed dimension has a genuine limit
over all circumferences.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b n : ℕ} [NeZero n] {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem mean (x : ZMod n) (f : Fin (b + 1) → E) :
    (∑ c : Clock b n, c.mass • f (c.phase x)) = ∑ i, law n i • f i := by
  simp only [← law_eq _ x, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i c ↦
    (if Clock.phase c x = i then c.mass else 0) • f i)]
  simp only [ite_smul, zero_smul, Fintype.sum_ite_eq]

theorem grid_mean (v : Site n) (f : Phase b → E) :
    (∑ g : Grid b n, g.mass • f (g.read v)) =
      ∑ i, law n i • ∑ j, law n j • f (i, j) := by
  rw [Fintype.sum_prod_type, ← mean v.1 (fun i ↦ ∑ j, law n j • f (i, j))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mean v.2 (fun j ↦ f (c.phase v.1, j)), Finset.smul_sum]
  simp only [Grid.mass, Grid.read, mul_smul]

end Clock

namespace Window

variable {m r q n : ℕ} {W : Type} [Fintype W] (hq : 2 ≤ q) (w : W ↪ Point r)
    (ψ : Ket (Point m) q)

/-- The finite-size clock mixture, valid at every anchor in sufficiently large tori. -/
noncomputable def mean (n : ℕ) [NeZero n] : Density W q :=
  ∑ i, Clock.law n i • ∑ j, Clock.law n j • state hq w ψ (i, j)

/-- The limiting state is the uniform average over the regular readings. -/
noncomputable def limit : Density W q :=
  ∑ i : Fin (period r m), (1 / (period r m : ℝ)) •
    ∑ j : Fin (period r m), (1 / (period r m : ℝ)) • state hq w ψ (i.castSucc, j.castSucc)

omit [Fintype W] in
open Filter Topology in
theorem tendsto_mean :
    Tendsto (fun n ↦ mean hq w ψ (n + 3)) atTop (𝓝 (limit hq w ψ)) :=
  Clock.tendsto_grid_mean (period_pos r m) (fun i j ↦ state hq w ψ (i, j))

variable [NeZero n] [Fact (2 < n)]

/-- Finite-size identity for an arbitrary open-square patch, in the
coordinates of the labelled region. -/
theorem phase_average {α : Type} [Fintype α] (A : Patch m q α)
    (he : A.value = ψ.ofLp) (hu : ‖ψ‖ = 1) (hr : r ≤ n) (v : Site n)
    (hn : period r m * period r m ≤ n) (hR : (period r m + 1) * Fintype.card W < n) :
    0 < ‖(A.rule hq r).tensor.vector n‖ ∧
    marginal (atSite w hr v) ((A.rule hq r).tensor.normalized n) = mean hq w ψ n := by
  obtain ⟨hm, ht⟩ := A.mixture hq he hu (Finset.univ.map (atSite w hr v)) hn
    (by simpa using hR)
  refine ⟨by rw [hm]; exact Clock.total_pos (period_pos _ _) hn, ?_⟩
  unfold mean
  rw [← Clock.grid_mean v (state hq w ψ)]
  simp only [marginal, ht, Matrix.submatrix_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← marginal_branch w hr v g hq ψ hu, Matrix.submatrix_smul]
  rfl

end Window

end TNLean.PEPS.Approximation.Periodic
