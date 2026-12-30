/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HypergeometricBounds
public import TNLean.MPS.Examples.PVBS.DickeHypergeometric
public import TNLean.MPS.Examples.PVBS.DickeMaximum
import TNLean.MPS.Examples.PVBS.DickeRange

/-!
# Exponential suppression in the minority population

Padding supports to a common arity and inverting the hypergeometric
transform eliminates the exponential loss from separately bounding the
alternating differences of every local term. Even for ranges approaching
half the ring from below, the bound decreases at least geometrically in
the minority count at rate `1/2`. These are project bounds.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset Hypergeometric
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}
  {k L N : ℕ} {E δ : ℝ}

/-- **Arity bound.** The local layer means must themselves vary
affinely through the selected layer. Only one new local mean can
supply the curvature at its upper neighbor. -/
theorem gap_arity_of_affine_sectorRow (b : Bool) (hk : 0 < k) (hk' : k < Fintype.card V)
    (hL : L ≤ Fintype.card V) (hT : ∀ t, (T t).card ≤ L)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)})
    {a : ℝ} (ha : ∀ A : Finset V, A.card ≤ k →
      sectorRow Φ.hamiltonian b A = E + ((A.card : ℝ) - k) * a) (c : ι → ℂ) :
    let n := Fintype.card V
    δ * (2 * L * (n.choose (k + 1) : ℝ) - n * (L.choose (k + 1) : ℝ)) ≤
      (2 * ∑ t, ‖Φ.term t - c t • 1‖) * L * (L.choose (k + 1) : ℝ) := by
  intro n
  rcases Nat.eq_zero_or_pos L with rfl | hp
  · simp
  obtain ⟨x, C, hx, he⟩ := exists_sectorRow_rewards Φ hL hT b c
  refine Hypergeometric.gap_choose hp hL hx (gap_le_neg_slope b hk hk' hH hg hs ha)
    (e := C - E) (fun i hi ↦ ?_) ?_
  · have h (A : Finset V) (hA : A ∈ (univ : Finset V).powersetCard i) :
        C - sectorRow Φ.hamiltonian b A = C - E + (i - (k : ℝ)) * -a := by
      have hAi := (mem_powersetCard.mp hA).2
      rw [ha A (hAi.trans_le hi), hAi]
      ring
    rw [he, sum_congr rfl h, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
  · have hu := layer_energy_lower b hk'.le hH hg hs (j := k + 1) hk' (by omega)
    rw [he]
    simp only [sectorRow_sub_smul_one, Complex.ofReal_re, sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_powersetCard, card_univ] at hu ⊢
    linarith only [hu]

/-- Common-arity version of the sparse hypergraph estimate. -/
theorem gap_arity (hs : SparseSupports T L) (b : Bool)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V) (hk : k + L ≤ Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hgs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)}) (c : ι → ℂ) :
    let n := Fintype.card V
    δ * (2 * L * (n.choose (k + 1) : ℝ) - n * (L.choose (k + 1) : ℝ)) ≤
      (2 * ∑ t, ‖Φ.term t - c t • 1‖) * L * (L.choose (k + 1) : ℝ) := by
  obtain ⟨a, ha⟩ := exists_affine_sectorRow hs b hk₀ hk' hk
    (Φ := Φ) (E := E) (by rw [hgs]; exact Submodule.mem_span_singleton_self _)
  exact gap_arity_of_affine_sectorRow b hk₀ hk' (by omega) hs.card_le hH hg hgs (a := a)
    (fun A hA ↦ ha A (Or.inl hA)) c

variable [NeZero N]

/-- Finite-volume bound with the exact ratio of binomial coefficients.
Combine this with `gap_ring_choose_le` when only a few terms have
maximal support. -/
theorem gap_ring_arity (e : V ≃ ZMod N) (hN : 2 * L < N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k}) (c : ι → ℂ) :
    let m := min k (N - k)
    δ * (2 * L * (N.choose (m + 1) : ℝ) - N * (L.choose (m + 1) : ℝ)) ≤
      (2 * ∑ t, ‖Φ.term t - c t • 1‖) * L * (L.choose (m + 1) : ℝ) := by
  intro m
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  have hm : 0 < m := by unfold m; omega
  have hm' : m < N := by unfold m; omega
  let b := decide (k ≤ N - k)
  have h₀ : sectorWeight b (Fintype.card V) m = k := by
    simp only [sectorWeight, b, decide_eq_true_eq, he, m]
    split <;> omega
  have hgs' : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) m)} := by rw [h₀, hgs]
  obtain ⟨a, ha⟩ := exists_affine_sectorRow_ring e hN hT b hm hm' (by unfold m; omega)
    (Φ := Φ) (E := E) (by rw [hgs']; exact Submodule.mem_span_singleton_self _)
  have h := gap_arity_of_affine_sectorRow b hm (by omega) (L := L) (by omega)
    (fun t ↦ (hT t).card_le) hH hg hgs' (a := a) (fun A hA ↦ ha A (Or.inl hA)) c
  simpa only [he] using h

/-- **Inverse powers of the volume.** The bound for centered strength
`JN` is `2JL (L/N)^m / (2 - (L/N)^m)`. This improves the earlier
`JL (2L/N)^m` by a factor `2^(m-1) (2 - (L/N)^m)`. -/
theorem gap_mul_pow_min_le (e : V ≃ ZMod N) (hN : 2 * L < N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k})
    (c : ι → ℂ) {J : ℝ} (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    let m := min k (N - k)
    δ * (2 * (N : ℝ) ^ m - L ^ m) ≤ 2 * J * L * (L : ℝ) ^ m := by
  intro m
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (hk.trans hkN)
  have hj : 0 ≤ J := nonneg_of_mul_nonneg_left
    ((sum_nonneg (fun _ _ ↦ norm_nonneg _)).trans hJ) hn
  rcases le_or_gt δ 0 with hd | hd
  · have ht : (L : ℝ) ^ m ≤ (N : ℝ) ^ m := by
      gcongr
      omega
    exact (mul_nonpos_of_nonpos_of_nonneg hd
      (by linarith [show 0 ≤ (N : ℝ) ^ m by positivity])).trans (by positivity)
  have hm := min_lt_range_of_unique e hT hk hkN (hg.posSemidef_sub_ground hH hd.le) hgs
  have h := Hypergeometric.gap_pow (m := m) (N := N) (L := L) (by unfold m; omega)
    (by omega) (by omega) (by positivity) hd.le (gap_ring_arity e hN hT hk hkN hH hg hgs c)
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = δ * N * (2 * (N : ℝ) ^ m - L ^ m) := by ring
    _ ≤ _ := h
    _ ≤ 2 * (J * N) * L * (L : ℝ) ^ m := by gcongr
    _ = _ := by ring

/-- Suppression at the optimum, including the case of an empty feasible set. -/
theorem maximumGap_mul_pow_min_le (hN : 2 * L < N) (hk : 0 < k) (hkN : k < N) :
    let m := min k (N - k)
    maximumGap N k L * (2 * (N : ℝ) ^ m - L ^ m) ≤ L * (L : ℝ) ^ m := by
  intro m
  by_cases hp : 0 < maximumGap N k L
  · obtain ⟨_, _, _, _, Φ, c, E, hT, hc, hh, hg, hs⟩ :=
      (admitsGap_iff_le_maximumGap hkN.le (by omega : L ≤ N)).mpr ⟨hp, le_rfl⟩
    have h := gap_mul_pow_min_le _ hN hT hk hkN hh hg hs c (J := 1 / 2) (by linarith only [hc])
    simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using h
  have h₀ : maximumGap N k L = 0 :=
    le_antisymm (not_lt.mp hp) (Real.sSup_nonneg fun _ (h : AdmitsGap N k L _) ↦ h.1.le)
  rw [h₀, zero_mul]
  positivity

end MPSTensor.Dicke
