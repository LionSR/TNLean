/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeMaximum
public import TNLean.MPS.Examples.PVBS.WStateFiniteBounds
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.BalancedRing

/-!
# Scaling up the optimal W interaction

The normalized optimal gap grows by at least the mean block length
when the interaction range accommodates the expanded blocks.
In particular, at size `N = n*b` and range `2*b` one obtains at
least `b` times the optimal nearest-neighbour gap on `n` sites.
The same result holds for nonintegral mean width at an extra cost
of at most two sites in the range. These are project results.
-/

@[expose] public section

noncomputable section

open Fin.CommRing Matrix Finset ManyBody SpinChain BalancedIntervals
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Real

namespace MPSTensor.WState

open Dicke

variable {N n k L : ℕ} [NeZero N] [NeZero n] {δ : ℝ}

/-- Specialization of the general optimum to nearest neighbours. -/
theorem maximumGap_two (hN : 2 ≤ N) : maximumGap N 1 2 = optimalGap N :=
  (isGreatest_optimalGap hN).csSup_eq

theorem maximumGap_pos (hL : 2 ≤ L) (hle : L ≤ N) : 0 < maximumGap N 1 L :=
  (optimalGap_pos (hL.trans hle)).trans_le ((maximumGap_two (hL.trans hle)).ge.trans
    (maximumGap_mono (by omega) hL hle))

theorem maximumGap_admits (hL : 2 ≤ L) (hle : L ≤ N) : AdmitsGap N 1 L (maximumGap N 1 L) :=
  (admitsGap_iff_le_maximumGap (by omega) hle).mpr ⟨maximumGap_pos hL hle, le_rfl⟩

/-- A realization on `n` sites yields another one on `N` sites.
The factor `N / n` spends exactly the extensive width budget. -/
theorem admitsGap_of_blocks (h : AdmitsGap n 1 k δ) (hk : k ≤ n) (hL : L ≤ N)
    (hfit : Fits N n k L) : AdmitsGap N 1 L (N / (n : ℝ) * δ) := by
  have hn := NeZero.pos n
  have hN := NeZero.pos N
  obtain ⟨A, E, _, _, _, _, ha⟩ := h.exists_symmetric hn hk
  have he (m) [NeZero m] : amplitude (Fin m) 1 = oneMagnon (fun _ ↦ 1) :=
    congrArg WithLp.ofLp (state_one_eq_oneMagnon (Fin m))
  rw [he] at ha
  obtain ⟨S, Ψ, hs, hΨ⟩ := ha.exists_balanced_ring h.1
    (fun i ↦ ⟨i, Subset.rfl⟩) hfit
  rw [← he] at hΨ
  apply admitsGap_of_realizesGap (Φ := Ψ) _ hΨ h.1 (by positivity)
  · rw [Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
  · intro t
    obtain ⟨a, ha⟩ := hs t
    exact (fitsCyclicInterval_iff_ringWindow hL).mpr ⟨a, by rwa [map_ringWindow]⟩

/-- **Comparison of optima**, including for unequal blocks and arbitrary
logical ranges. -/
theorem maximumGap_blocks (hk : 2 ≤ k) (hkn : k ≤ n) (hL : L ≤ N) (hfit : Fits N n k L) :
    N / (n : ℝ) * maximumGap n 1 k ≤ maximumGap N 1 L :=
  (admitsGap_of_blocks (maximumGap_admits hk hkn) hkn hL hfit).le_maximumGap (NeZero.pos N) hL

theorem maximumGap_ge_optimalGap (hn : 2 ≤ n) (hL : L ≤ N) (hfit : Fits N n 2 L) :
    N / (n : ℝ) * optimalGap n ≤ maximumGap N 1 L := by
  rw [← maximumGap_two hn]
  exact maximumGap_blocks le_rfl hn hL hfit

/-- At integral block length the comparison has no boundary cost. -/
theorem maximumGap_mul (hn : 2 ≤ n) {b : ℕ} (he : N = n * b) :
    b * optimalGap n ≤ maximumGap N 1 (2 * b) := by
  have hle : 2 * b ≤ N := he ▸ Nat.mul_le_mul_right _ hn
  have hfit : Fits N n 2 (2 * b) := Or.inl ⟨⟨b, he⟩, by rw [he]; exact le_of_eq (by ring)⟩
  have hx : N / (n : ℝ) = b := by
    rw [he, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [← hx]
  exact maximumGap_ge_optimalGap hn hle hfit

end MPSTensor.WState
