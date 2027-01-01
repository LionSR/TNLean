/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Synthesis
public import TNLean.PEPS.Approximation.Periodic.OpenSample
import TNLean.PEPS.Approximation.Local.WindowPEPS
import Mathlib.Tactic.Linarith

/-!
# Existence from a local limit, without a rate

Apply the open-patch construction once to a large finite sample.
The side can depend arbitrarily on the requested accuracy. This
argument proves existence and makes no polynomial claim. Exact
translation symmetry is unnecessary if the limit is uniform over
the positions of the fixed test.

Source question: Cirac, Garre-Rubio and Pérez-García,
arXiv:1903.09439, §2.2, Question 9. Compare Titov, PC-12187, §§1, 4.
-/

@[expose] public section

open ManyBody Matrix Filter Topology

namespace TNLean.PEPS.Approximation.Periodic

variable {W : Type} [Fintype W] [DecidableEq W] {q r : ℕ}
    {Ω : Family q} {w : W ↪ Point r} {ρ : Density W q}

/-- A moving anchor can choose a worst site, so convergence along every
anchor sequence gives a uniform finite-volume estimate. -/
theorem HasLocalLimit.uniform (hh : HasLocalLimit w Ω ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : r ≤ n + 3, ∀ v : Site (n + 3),
      traceNorm (marginal (Window.atSite w h v) (Ω n) - ρ) ≤ δ := by
  classical
  let bad (n : ℕ) (x : Site (n + 3)) := ∃ h : r ≤ n + 3,
    δ < traceNorm (marginal (Window.atSite w h x) (Ω n) - ρ)
  let v : Anchors := fun n ↦ if e : ∃ x, bad n x then e.choose else (0, 0)
  have ht := (continuous_traceNorm.tendsto _).comp ((hh v).sub_const ρ)
  rw [sub_self, traceNorm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro h x
  by_contra! he
  have e : ∃ x, bad n x := ⟨x, h, he⟩
  have hv : bad n (v n) := by rw [show v n = e.choose from dite_eq_left e]; exact e.choose_spec
  obtain ⟨hh', hb⟩ := hv
  simp only [Function.comp_apply, observation, dite_eq_left hh'] at hn
  exact hb.not_ge hn.le

theorem interior_sample_error {n : ℕ} (hr : r ≤ n + 3) {δ : ℝ}
    (hu : ∀ v, traceNorm (marginal (Window.atSite w hr v) (Ω n) - ρ) ≤ δ) :
    traceNorm (Window.interior w (sample (Ω n)) hr - ρ) ≤ δ := by
  let f (a : Window.Offset r (n + 3)) :=
    marginal (w.trans (Window.inside hr a)) (sample (Ω n)) - ρ
  have ht (a) : traceNorm (f a) ≤ δ := by
    unfold f
    rw [marginal_sample]
    exact hu _
  simpa only [f, Finset.expect_sub_distrib, Fintype.expect_const, Window.interior] using
    traceNorm_expect_le f ht

/-- Unconditional finite transfer for a sample of side `n+3`. The bound
on the bond uses an exact open snake. The approximating tensor is
independent of every subsequent system size. -/
theorem sample_realization (hq : 2 ≤ q) (hr : 0 < r) {n : ℕ} (hm : r ≤ n + 3)
    (hΩ : ‖Ω n‖ = 1) (hρ : traceNorm ρ = 1) {δ : ℝ}
    (hu : ∀ v, traceNorm (marginal (Window.atSite w hm v) (Ω n) - ρ) ≤ δ) :
    ∃ a : Entry ((period r (n + 3) + 1) ^ 2 * q ^ ((n + 3) ^ 2 / 2)) q,
      ∃ τ, a.Realizes w τ ∧ traceNorm (τ - ρ) ≤ δ + (8 * (r : ℝ) + 4) / (n + 3 : ℕ) := by
  obtain ⟨A, hD, ha⟩ := ShiftedTiling.exists_exact_square_snake (by omega : 0 < n + 3)
    (by omega : 1 ≤ q) (sample (Ω n))
  have ht : ‖sample (Ω n)‖ = 1 := (norm_sample _).trans hΩ
  let : NeZero q := ⟨by omega⟩
  obtain ⟨a, he⟩ := synthesize hq r A (fun e ↦ (hD e).2) (ha.symm ▸ ht)
  have hl := he W w
  rw [ha] at hl
  refine ⟨a, _, hl, (Window.limit_error hq w _ hr hm ht ρ hρ).trans ?_⟩
  exact add_le_add (interior_sample_error hm hu) le_rfl

/-- Existence in the local question for any normalized pure family having
the prescribed full local limit. A single tensor works for all sufficiently
large circumferences, including irregular ones. -/
theorem exists_tensor_of_localLimit (hq : 2 ≤ q) (hr : 0 < r)
    (hΩ : ∀ᶠ n in atTop, ‖Ω n‖ = 1) (hh : HasLocalLimit w Ω ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : Entry D q, a.Approximates w Ω ε := by
  have hδ := half_pos hε
  have hlim := (tendsto_natCast_atTop_atTop.const_div_atTop (8 * (r : ℝ) + 4)).comp
    (tendsto_add_atTop_nat 3)
  obtain ⟨n, hu, hv, hm, hc⟩ :=
    (hΩ.and ((hh.uniform hδ).and
      ((eventually_ge_atTop r).and (hlim.eventually (gt_mem_nhds hδ))))).exists
  have he : r ≤ n + 3 := by omega
  obtain ⟨a, τ, ha, ht⟩ := sample_realization hq hr he hu (hh.traceNorm_eq_one hΩ) (hv he)
  refine ⟨_, Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos (by omega : 0 < q) _),
    a, ha.approximates hh (ht.trans ?_)⟩
  exact (add_le_add le_rfl hc.le).trans (add_halves ε).le

end TNLean.PEPS.Approximation.Periodic
