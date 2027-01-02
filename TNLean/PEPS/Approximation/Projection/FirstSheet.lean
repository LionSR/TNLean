/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Unfold
public import TNLean.PEPS.Approximation.Projection.Rim

/-!
# Producing a normalized patch on the first sheet

Use the data square of side `m-1`. Projection preserves its mean
marginal exactly on the approximating state. The only error here
is the vector approximation of the whole folded state.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

open scoped BigOperators

variable {W : Type} [Fintype W] [DecidableEq W] {q r m : ℕ} [NeZero m] {C c : ℝ}

/-- A normalized original-alphabet open PEPS with an accurate interior mean. -/
theorem project_first_sheet (hq : 2 ≤ q) (w : W ↪ Point r) (hm : r < m)
    (hroom : records W q ≤ q ^ m) {Ω : Ket (Site (2 * m)) q} (hΩ : ‖Ω‖ = 1)
    (h : HasPEPSApproximation C c m (q ^ 4) (Fold.ket m q Ω)) {ρ : Density W q}
    (hs : ∀ v, marginal (Window.atSite w (by omega : r ≤ 2 * m) v) Ω = ρ) :
    ∃ P : Tensor (squareLatticeGraph m m) q,
      (∀ l, P.bondDim l ≤ records W q * Fold.cap C c m) ∧ ‖pepsVector P‖ = 1 ∧
      traceNorm ((𝔼 t, marginal ((w.trans (Window.inside (by omega : r ≤ m - 1) t)).trans
        (data m)) (pepsVector P)) - ρ) ≤ 2 * (m : ℝ)⁻¹ := by
  let : NeZero q := ⟨by omega⟩
  let e := (data m).trans (Fold.first m)
  let u (t : Window.Offset r (m - 1)) := w.trans (Window.inside (by omega : r ≤ m - 1) t)
  obtain ⟨A, a, ψ, hD, hu, hψ, he⟩ := Fold.unpack_approximation h
  obtain ⟨P, hP, hn, hsum⟩ := exists_mean_patch (data m) e (Fold.pack m q) (0, 0)
    (Fold.localRead m q _) u (hroom.trans (room (NeZero.pos m))) A a ψ hu
  refine ⟨P, fun l ↦ (hP l).trans (Nat.mul_le_mul_left _ (hD l)), hn.trans hψ, ?_⟩
  have hmean : (𝔼 t, marginal ((u t).trans (data m)) (pepsVector P)) =
      𝔼 t, marginal ((u t).trans e) ψ := by
    rw [Finset.expect_univ, Finset.expect_univ, hsum]
  have huΩ (t) : marginal ((u t).trans e) Ω = ρ := by
    refine Eq.trans ?_ (hs (t.1.val, t.2.val))
    congr 1
    ext i
    · exact Nat.cast_add _ _
    · exact Nat.cast_add _ _
  rw [hmean]
  let f (t) := marginal ((u t).trans e) ψ - ρ
  have hi (t) : traceNorm (f t) ≤ 2 * (m : ℝ)⁻¹ := by
    unfold f
    rw [← huΩ t]
    exact (traceNorm_marginal_sub _ hψ hΩ).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  simpa only [f, Finset.expect_sub_distrib, Fintype.expect_const] using traceNorm_expect_le f hi

end TNLean.PEPS.Approximation.Projection
