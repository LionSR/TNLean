/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleVariance
public import TNLean.MPS.Examples.PVBS.DickeVariance

/-!
# Cubic range dependence for the Dicke spectral-gap bound

Each interaction of range `L` contributes at most a constant times
`L(L²-1)` times its centered norm. For bounded total strength per
site the gap vanishes whenever `L³/N²` tends to zero. The argument
allows arbitrary fillings and arbitrary frustrated interactions.
For a common eigenvector the fourth-moment cost disappears.

These are project estimates.
-/

@[expose] public section

noncomputable section

open ManyBody ZMod Finset
open scoped Matrix.Norms.L2Operator Real

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {N k L : ℕ} [NeZero N]
  {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T} {E Δ J : ℝ}

/-- **Cubic range bound.** The estimate retains the range and centered
norm of each term. Only the total Hamiltonian needs to be Hermitian. -/
theorem gap_ring_le_cubic (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough ψ.ofLp weight)
    (c : ι → ℂ) (r : ι → ℕ) (hT : ∀ t, FitsCyclicInterval e (T t) (r t)) :
    Δ * N ≤ (1 + √3) * cycleFourierGap N *
      ∑ t, ‖Φ.term t - c t • 1‖ * intervalVariance (r t) := by
  have hn : 2 ≤ N := by omega
  have hcard := (Fintype.card_congr e).trans (ZMod.card N)
  have hz : ∑ i, stdAddChar (e i) = 0 :=
    (e.sum_comp (stdAddChar (N := N))).trans (sum_stdAddChar_eq_zero hn)
  choose D hD hs hu using fun t ↦ (hT t).exists_fourier_bounds hn
  have h := gap_le_local_moments hk (by omega) hH hg hψ hsymm c _ hz D hD
  simp only [norm_stdAddChar, one_pow, sum_const, card_univ, hcard, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ ↦ ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hs t) (hu t)) (norm_nonneg _)).trans_eq ?_
  ring

/-- The better constant for common eigenvectors. For nearest neighbours
the estimate is sharp for ferromagnetic swap terms. -/
theorem gap_ring_le_cubic_of_eigenvector (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : ∀ t, (Φ.term t).IsHermitian) {a : ι → ℝ}
    (hψ : ∀ t, state V k ∈ groundSpace (Φ.term t) (a t))
    (hg : IsGapped Φ.hamiltonian (∑ t, a t) Δ)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian (∑ t, a t), Function.FactorsThrough ψ.ofLp weight)
    (r : ι → ℕ) (hT : ∀ t, FitsCyclicInterval e (T t) (r t)) :
    Δ * N ≤ cycleFourierGap N *
      ∑ t, ‖Φ.term t - (a t : ℂ) • 1‖ * intervalVariance (r t) := by
  have hn : 2 ≤ N := by omega
  have hcard := (Fintype.card_congr e).trans (ZMod.card N)
  have hz : ∑ i, stdAddChar (e i) = 0 :=
    (e.sum_comp (stdAddChar (N := N))).trans (sum_stdAddChar_eq_zero hn)
  choose D hD hs _ using fun t ↦ (hT t).exists_fourier_bounds hn
  have h := gap_le_local_variance hk (by omega) hH hψ hg hsymm _ hz D hD
  simp only [norm_stdAddChar, one_pow, sum_const, card_univ, hcard, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left (hs t) (norm_nonneg _)).trans_eq (by ring)

/-- Cubic range bound with a common range and a budget on the sum of
centered norms. The filling and the number of terms may depend on `N`. -/
theorem gap_ring_le_cubic_of_norm_sum (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough ψ.ofLp weight)
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    Δ ≤ (1 + √3) * cycleFourierGap N * J * intervalVariance L := by
  have h := gap_ring_le_cubic e hk hkN hH hg hψ hsymm c (fun _ ↦ L) hT
  have hN := (cycleFourierGap_pos (N := N) (by omega)).le
  have hL := intervalVariance_nonneg L
  rw [← sum_mul] at h
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (hk.trans hkN))
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ hL)
    (mul_nonneg (by positivity) hN)).trans_eq (by ring)

/-- Inverse-square size dependence with a cubic range factor. -/
theorem gap_mul_sq_le_cubic (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough ψ.ofLp weight)
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    3 * Δ * (N : ℝ) ^ 2 ≤ (1 + √3) * π ^ 2 * J * L * (L ^ 2 - 1) := by
  have h := gap_ring_le_cubic_of_norm_sum e hk hkN hH hg hψ hsymm c hT hJ
  have hj := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans hJ) (Nat.cast_pos.mpr (hk.trans hkN))
  have hl := intervalVariance_nonneg L
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (N : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (cycleFourierGap_mul_sq_le N)
    (show 0 ≤ (1 + √3) * J * intervalVariance L by positivity)
  unfold intervalVariance at h₁ h₂
  linarith only [h₁, h₂]

/-- A positive gap above a unique Dicke state forces at least order
`N^(2/3)` range at bounded strength density, uniformly in the filling. -/
theorem gap_mul_sq_le_cubic_of_unique (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k})
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    3 * Δ * (N : ℝ) ^ 2 ≤ (1 + √3) * π ^ 2 * J * L * (L ^ 2 - 1) := by
  apply gap_mul_sq_le_cubic e hk hkN hH hg _ _ c hT hJ
  · rw [hgs]
    exact Submodule.mem_span_singleton_self _
  · rw [hgs]
    exact fun _ ↦ factorsThrough_weight_of_mem_span_state

end MPSTensor.Dicke
