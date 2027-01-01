/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Interior
import QICLean.Analysis.TraceNorm.TraceNormAbs
import Mathlib.Tactic.Linarith

/-!
# Finite-size error on irregular tori

The clock law is a convex combination of the uniform regular law
and a point mass at the extra phase. Comparing one coordinate at a
time costs at most twice the extra-phase probability per coordinate.
-/

@[expose] public section

open Matrix

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {I : Type} [Fintype I] [DecidableEq I] {b n : ℕ} [NeZero n]

private theorem average_bound (p : Fin (b + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (f : Fin (b + 1) → Matrix I I ℂ)
    {δ : ℝ} (h : ∀ i, traceNorm (f i) ≤ δ) : traceNorm (∑ i, p i • f i) ≤ δ := by
  refine (traceNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * δ := Finset.sum_le_sum fun i _ ↦ by
      rw [← Complex.coe_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (h _) (hp _)
    _ = δ := by rw [← Finset.sum_mul, ht, one_mul]

theorem uniform_mass (hb : 0 < b) : ∑ i : Fin (b + 1), uniform i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [uniform, (Nat.cast_ne_zero.mpr hb.ne' : (b : ℝ) ≠ 0)]

private theorem uniform_nonneg (i : Fin (b + 1)) : 0 ≤ uniform i := by
  unfold uniform
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)

private theorem axis_error (hb : 0 < b) (hn : b * b ≤ n)
    (f : Fin (b + 1) → Matrix I I ℂ) (h : ∀ i, traceNorm (f i) ≤ 1) :
    traceNorm ((∑ i, law n i • f i) - ∑ i, uniform i • f i) ≤
      2 * law n (Fin.last b) := by
  let a := law n (Fin.last b)
  let u := ∑ i, uniform i • f i
  have hu : traceNorm u ≤ 1 := average_bound _ uniform_nonneg (uniform_mass hb) f h
  have he : (∑ i, law n i • f i) = (1 - a) • u + a • f (Fin.last b) := by
    unfold u
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i ↦ uniform i • f i)]
    simp [uniform, regular_formula hn, Finset.smul_sum, mul_smul, a, div_eq_mul_inv]
  rw [he]
  change traceNorm ((1 - a) • u + a • f (Fin.last b) - u) ≤ 2 * a
  have he' : (1 - a) • u + a • f (Fin.last b) - u = a • (f (Fin.last b) - u) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have ha : 0 ≤ a := law_nonneg _ _
  rw [he', ← Complex.coe_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, mul_comm 2, sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ ha
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_neg]
  exact (add_le_add (h _) hu).trans (one_add_one_eq_two.le)

theorem grid_error (hb : 0 < b) (hn : b * b ≤ n) (f : Phase b → Matrix I I ℂ)
    (h : ∀ z, traceNorm (f z) ≤ 1) :
    traceNorm ((∑ i, law n i • ∑ j, law n j • f (i, j)) -
      ∑ i, uniform i • ∑ j, uniform j • f (i, j)) ≤
      4 * ((b : ℝ) / n + penalty b ^ n) := by
  let u (i : Fin (b + 1)) := ∑ j, uniform j • f (i, j)
  have hu (i) : traceNorm (u i) ≤ 1 :=
    average_bound _ uniform_nonneg (uniform_mass hb) _ fun j ↦ h (i, j)
  refine (traceNorm_sub_le _ (∑ i, law n i • u i) _).trans ?_
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  have hd := average_bound (law n) (law_nonneg n) (sum_law hb hn)
    (fun i ↦ (∑ j, law n j • f (i, j)) - u i)
    (fun i ↦ axis_error hb hn (fun j ↦ f (i, j)) (fun j ↦ h (i, j)))
  exact (add_le_add hd (axis_error hb hn u hu)).trans (by linarith [last_le hb hn])

end Clock

namespace Window

variable {m r n q : ℕ} {W : Type} [Fintype W] [DecidableEq W] (hq : 2 ≤ q)
    (w : W ↪ Point r) (ψ : Ket (Point m) q) [NeZero n]

/-- A quantitative comparison with the limiting marginal, even for sizes
that are not multiples of the regular period. -/
theorem mean_error (hψ : ‖ψ‖ = 1) (hn : period r m * period r m ≤ n) :
    traceNorm (mean hq w ψ n - limit hq w ψ) ≤
      4 * ((period r m : ℝ) / n + Clock.penalty (period r m) ^ n) := by
  have he := Clock.grid_error (period_pos _ _) hn (state hq w ψ)
    (fun z ↦ (traceNorm_state hq w ψ hψ z).le)
  simp only [Clock.uniform_mean] at he
  exact he

theorem finite_error [Fact (2 < n)] {α : Type} [Fintype α] (A : Patch m q α)
    (he : A.value = ψ.ofLp) (hu : ‖ψ‖ = 1) (hr : r ≤ n) (v : Site n)
    (hn : period r m * period r m ≤ n) (hR : (period r m + 1) * Fintype.card W < n) :
    traceNorm (marginal (atSite w hr v) ((A.rule hq r).tensor.normalized n) -
      limit hq w ψ) ≤ 4 * ((period r m : ℝ) / n + Clock.penalty (period r m) ^ n) := by
  rw [(phase_average hq w ψ A he hu hr v hn hR).2]
  exact mean_error hq w ψ hu hn

end Window

end TNLean.PEPS.Approximation.Periodic
