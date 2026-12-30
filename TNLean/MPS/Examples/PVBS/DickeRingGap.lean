/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleDirichlet
public import TNLean.MPS.Examples.PVBS.DickeGap

/-!
# Inverse-square gap bounds for a Dicke ground state on a ring

Take any number of terms with arbitrary (possibly overlapping) supports,
each contained in some cyclic interval of length `L`. If the sum of the
centered operator norms is at most `J N` and every ground state is
permutation invariant, the presence of a nontrivial Dicke ground state
forces `3 Δ N² ≤ π² J L²(L² − 1)` with a factor of two on the right
when two particles can move within one support. The Fourier version
keeps individual term strengths and ranges and the finite-size constant.

These are project results. They apply to open chains as well by using
only intervals that do not wind around the origin.
-/

@[expose] public section

noncomputable section

open ManyBody ZMod
open scoped BigOperators Matrix.Norms.L2Operator Real

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {N k L : ℕ}
  [NeZero N] {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}
  {E Δ J : ℝ}

private theorem pairFactor_nonneg (N k L : ℕ) : 0 ≤ pairFactor N k L := by
  unfold pairFactor
  split <;> norm_num

private theorem rangeCost_nonneg (L : ℕ) : 0 ≤ (L : ℝ) ^ 2 * (L ^ 2 - 1) := by
  rcases L.eq_zero_or_pos with rfl | hl
  · simp
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hl
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ h1))

/-- Energy of the first Fourier profile with the actual interaction
ranges and the operator norms after independent scalar shifts. -/
theorem gap_ring_le_fourier (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough (WithLp.ofLp ψ) weight)
    (c : ι → ℂ) (r : ι → ℕ) (hT : ∀ t, FitsCyclicInterval e (T t) (r t)) :
    6 * Δ * N ≤ cycleFourierGap N *
      ∑ t, pairFactor N k (T t).card * ‖Φ.term t - c t • 1‖ * ((r t : ℝ) ^ 2 * (r t ^ 2 - 1)) := by
  have hcard := (Fintype.card_congr e).trans (ZMod.card N)
  have hz : ∑ i, stdAddChar (e i) = 0 :=
    (e.sum_comp (stdAddChar (N := N))).trans (sum_stdAddChar_eq_zero (by omega))
  have h := gap_le_cliques hk (by omega) hH hgap hψ hsymm c _ hz
  simp only [norm_stdAddChar, one_pow, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, mul_one] at h
  calc
    _ = 3 * (2 * Δ * N) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hp := pairFactor_nonneg N k (T t).card
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hT t).sum_norm_sub_sq_le (mul_nonneg hp (norm_nonneg _)))
        (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
      ring

/-- It suffices to bound the *total* strength by `J N`. No translation
symmetry or fixed number of terms per site is needed. -/
theorem gap_ring_le_of_norm_sum (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough (WithLp.ofLp ψ) weight)
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    6 * Δ ≤ cycleFourierGap N * (pairFactor N k L * J * ((L : ℝ) ^ 2 * (L ^ 2 - 1))) := by
  have h := gap_ring_le_fourier e hk hkN hH hgap hψ hsymm c (fun _ ↦ L) hT
  have hg := (cycleFourierGap_pos (N := N) (by omega)).le
  have hL := rangeCost_nonneg L
  have hp := pairFactor_nonneg N k L
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (hk.trans hkN))
  refine h.trans ?_
  rw [← Finset.sum_mul]
  calc
    _ ≤ cycleFourierGap N * (pairFactor N k L * (J * N) * ((L : ℝ) ^ 2 * (L ^ 2 - 1))) := by
      gcongr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ hp)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (hT t).card_le
      unfold pairFactor
      split_ifs <;> norm_num
      omega
    _ = _ := by ring

/-- Inverse-square scaling for every nontrivial filling. -/
theorem gap_mul_sq_le (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough (WithLp.ofLp ψ) weight)
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    3 * Δ * (N : ℝ) ^ 2 ≤ π ^ 2 * (pairFactor N k L * J * ((L : ℝ) ^ 2 * (L ^ 2 - 1))) := by
  have h := gap_ring_le_of_norm_sum e hk hkN hH hgap hψ hsymm c hT hJ
  have hj := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hJ) (Nat.cast_pos.mpr (hk.trans hkN))
  have hp := pairFactor_nonneg N k L
  have hL := rangeCost_nonneg L
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (N : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (cycleFourierGap_mul_sq_le N)
    (mul_nonneg (mul_nonneg hp hj) hL)
  linarith only [h₁, h₂]

/-- A unique Dicke ground state at any filling forces inverse-square
gap collapse when range and strength density are uniformly bounded. -/
theorem gap_mul_sq_le_of_unique (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k})
    (c : ι → ℂ) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    3 * Δ * (N : ℝ) ^ 2 ≤ π ^ 2 * (pairFactor N k L * J * ((L : ℝ) ^ 2 * (L ^ 2 - 1))) := by
  apply gap_mul_sq_le e hk hkN hH hgap _ _ c hT hJ
  · rw [hgs]
    exact Submodule.mem_span_singleton_self _
  · rw [hgs]
    exact fun _ ↦ factorsThrough_weight_of_mem_span_state

/-- Uniform exclusion of a fixed positive gap, with the length threshold
independent of the filling, the number of terms and the interaction. -/
theorem exists_length_bound_of_unique (L : ℕ) (J : ℝ) (hΔ : 0 < Δ) :
    ∃ M : ℕ, ∀ {N : ℕ} [NeZero N] {k : ℕ} {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin N)} {Φ : Interaction (fun _ : Fin N ↦ Fin 2) T} {E : ℝ},
      0 < k → k < N → Φ.hamiltonian.IsHermitian → IsGapped Φ.hamiltonian E Δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) k} →
      (∀ t, FitsCyclicInterval (ZMod.finEquiv N).toEquiv (T t) L) →
      ∀ c : ι → ℂ, ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N → N < M := by
  let C := π ^ 2 * (2 * J * ((L : ℝ) ^ 2 * (L ^ 2 - 1)))
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (3 * Δ))
  refine ⟨M, ?_⟩
  intro N _ k ι _ T Φ E hk hkN hH hgap hgs hT c hJ
  have h := gap_mul_sq_le_of_unique (ZMod.finEquiv N).toEquiv hk hkN hH hgap hgs c hT hJ
  have hj := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hJ) (Nat.cast_pos.mpr (hk.trans hkN))
  have hL := rangeCost_nonneg L
  have hp : pairFactor N k L ≤ 2 := by unfold pairFactor; split <;> norm_num
  have hu : 3 * Δ * (N : ℝ) ^ 2 ≤ C := h.trans (by unfold C; gcongr)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hk.trans hkN
  have he : (N : ℝ) ^ 2 < M := by
    refine lt_of_le_of_lt ?_ hM
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hu
  exact_mod_cast (le_self_pow₀ hn (by decide : (2 : ℕ) ≠ 0)).trans_lt he

end MPSTensor.Dicke
