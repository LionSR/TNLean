/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRigidity

/-!
# A particle-count bound on the gap above a unique Dicke ground state

A local Hamiltonian with a unique Dicke ground vector has to distinguish
the two adjacent weights. At minority count `m`, only terms seeing at
least `m+1` sites can give a second difference of the energy. Taking
averages on whole layers gives a ratio of binomial coefficients. With
bounded strength per site and fixed range the estimate decays as
`N^(-m)`. It complements the spin-wave estimate at small `m`.

These project bounds apply also to frustrated interactions. The norm
of each term may be taken after a separate scalar shift.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}
  {k L N : ℕ} {E Δ : ℝ}

/-- Different particle counts give orthogonal trial vectors. -/
theorem inner_state_eq_zero {j : ℕ} (h : k ≠ j) :
    ⟪state V k, state V j⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun σ _ ↦ ?_
  by_cases he : weight σ = k
  · simp [state, amplitude, he, h]
  · simp [state, amplitude, he]

private theorem layer_energy_lower (b : Bool) (hk : k ≤ Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)})
    {j : ℕ} (hj : j ≤ Fintype.card V) (hne : k ≠ j) :
    Δ * ((Fintype.card V).choose j : ℝ) ≤
      ∑ A ∈ (univ : Finset V).powersetCard j,
        sectorRow (Φ.hamiltonian - (E : ℂ) • 1) b A := by
  let u := state V (sectorWeight b (Fintype.card V) j)
  have hu : u ∈ (LinearMap.ker (toEuclideanLin (Φ.hamiltonian - (E : ℂ) • 1)))ᗮ := by
    rw [← groundSpace_eq_ker, hs, Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_left, inner_state_eq_zero (mt (sectorWeight_inj b hk hj).mp hne), mul_zero]
  have he : ‖u‖ ^ 2 = ((Fintype.card V).choose j : ℝ) := by
    unfold u
    rw [norm_state_sq]
    cases b <;> simp [sectorWeight, Nat.choose_symm hj]
  rw [← he, sum_sectorRow _ b hj]
  exact hg.sub_smul_one_self.mul_norm_sq_le_re_inner
    (hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))) hu

private theorem next_layer_upper (b : Bool) (hk : 0 < k) (c : ι → ℂ) {a : ℝ}
    (ha : ∀ A : Finset V, A.card ≤ k →
      sectorRow Φ.hamiltonian b A = E + ((A.card : ℝ) - k) * a) :
    (∑ A ∈ (univ : Finset V).powersetCard (k + 1),
      sectorRow (Φ.hamiltonian - (E : ℂ) • 1) b A) -
        ((Fintype.card V).choose (k + 1) : ℝ) * a ≤
      2 ^ (k + 1) * ∑ t, ((T t).card.choose (k + 1) : ℝ) * ‖Φ.term t - c t • 1‖ := by
  let g (t : ι) := sectorRow (Φ.term t - c t • 1) b
  have hloc (t) : Φ.term t - c t • 1 ∈ supportedOperators (fun _ : V ↦ Fin 2) (T t) :=
    sub_mem (Φ.mem t) (SMulMemClass.smul_mem (c t) (one_mem _))
  have he (A) : ∑ t, g t A = sectorRow Φ.hamiltonian b A - ∑ t, (c t).re := by
    simp only [g, sectorRow_sub_smul_one, sum_sub_distrib, LocalInteraction.hamiltonian,
      sectorRow_sum]
  have hc := abs_next_layer_of_affine (f := g) (fun t ↦ isLocalOn_sectorRow (hloc t) b)
    hk (a := a) (E := E - ∑ t, (c t).re)
    (fun A hA ↦ by rw [he, ha A hA]; ring)
    (J := fun t ↦ ‖Φ.term t - c t • 1‖) (fun t j ↦ abs_sum_sectorRow_le (hloc t) b j)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hc)
  simp only [he, sectorRow_sub_smul_one, Complex.ofReal_re, sum_sub_distrib, sum_const,
    card_powersetCard, card_univ, nsmul_eq_mul]
  ring

/-- **Adjacent layer estimate.** The prefactor counts only supports
large enough to contribute, and allows arbitrary scalar centering. -/
theorem gap_choose_le_of_affine_sectorRow (b : Bool) (hk : 0 < k) (hk' : k < Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)})
    {a : ℝ} (ha : ∀ A : Finset V, A.card ≤ k →
      sectorRow Φ.hamiltonian b A = E + ((A.card : ℝ) - k) * a) (c : ι → ℂ) :
    Δ * ((Fintype.card V).choose (k + 1) : ℝ) ≤
      2 ^ k * ∑ t, ((T t).card.choose (k + 1) : ℝ) * ‖Φ.term t - c t • 1‖ := by
  have hl := layer_energy_lower b hk'.le hH hg hs (j := k - 1) (by omega) (by omega)
  have h₀ : Δ ≤ -a := by
    have he (A : Finset V) (hA : A.card = k - 1) :
        sectorRow (Φ.hamiltonian - (E : ℂ) • 1) b A = -a := by
      rw [sectorRow_sub_smul_one, Complex.ofReal_re, ha A (by omega), hA, Nat.cast_sub hk,
        Nat.cast_one]
      ring
    rw [sum_congr rfl (fun A h ↦ he A (mem_powersetCard.mp h).2), sum_const,
      nsmul_eq_mul, card_powersetCard, card_univ, mul_comm] at hl
    exact le_of_mul_le_mul_left hl (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hu := layer_energy_lower b hk'.le hH hg hs (j := k + 1) hk' (by omega)
  have ht := next_layer_upper b hk c ha
  rw [pow_succ] at ht
  linarith only [hu, ht, mul_le_mul_of_nonneg_left h₀
    (Nat.cast_nonneg (α := ℝ) ((Fintype.card V).choose (k + 1)))]

/-- The binomial comparison on a general sparse hypergraph. -/
theorem gap_choose_le (hs : SparseSupports T L) (b : Bool)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V) (hk : k + L ≤ Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)}) (c : ι → ℂ) :
    Δ * ((Fintype.card V).choose (k + 1) : ℝ) ≤
      2 ^ k * ∑ t, ((T t).card.choose (k + 1) : ℝ) * ‖Φ.term t - c t • 1‖ := by
  obtain ⟨a, ha⟩ := exists_affine_sectorRow hs b hk₀ hk' hk
    (Φ := Φ) (E := E) (by rw [hgs]; exact Submodule.mem_span_singleton_self _)
  exact gap_choose_le_of_affine_sectorRow b hk₀ hk' hH hg hgs (a := a)
    (fun A hA ↦ ha A (Or.inl hA)) c

variable [NeZero N]

/-- **Minority-count estimate on a ring.** Count particles or holes,
whichever are fewer. Each term contributes in proportion to the
fraction of all `m+1` sets contained in its support. -/
theorem gap_ring_choose_le (e : V ≃ ZMod N) (hN : 2 * L < N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k}) (c : ι → ℂ) :
    let m := min k (N - k)
    Δ * (N.choose (m + 1) : ℝ) ≤
      2 ^ m * ∑ t, ((T t).card.choose (m + 1) : ℝ) * ‖Φ.term t - c t • 1‖ := by
  intro m
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  have hm : 0 < m := by unfold m; omega
  have hm' : m < N := by unfold m; omega
  have hml : m + L ≤ N := by unfold m; omega
  let b := decide (k ≤ N - k)
  have h₀ : sectorWeight b (Fintype.card V) m = k := by
    simp only [sectorWeight, b, decide_eq_true_eq, he, m]
    split <;> omega
  have hgs' : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) m)} := by rw [h₀, hgs]
  obtain ⟨a, ha⟩ := exists_affine_sectorRow_ring e hN hT b hm hm' hml
    (Φ := Φ) (E := E) (by rw [hgs']; exact Submodule.mem_span_singleton_self _)
  have h := gap_choose_le_of_affine_sectorRow b hm (by omega) hH hg hgs' (a := a)
    (fun A hA ↦ ha A (Or.inl hA)) c
  rwa [he] at h

omit [NeZero N] in
private theorem choose_scale {d n : ℕ} (hd : d ≤ n) (p : ℕ) :
    d.choose p * n ^ p ≤ n.choose p * d ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases h : d ≤ p
    · rw [Nat.choose_eq_zero_of_lt (by omega : d < p + 1), zero_mul]
      exact Nat.zero_le _
    have h' : (d - p) * n ≤ (n - p) * d := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n d]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _
    apply le_of_mul_le_mul_right _ (show 0 < p + 1 by omega)
    calc
      _ = d.choose p * n ^ p * ((d - p) * n) := by
        rw [mul_right_comm _ _ (p + 1), Nat.choose_succ_right_eq, pow_succ]
        ring
      _ ≤ n.choose p * d ^ p * ((n - p) * d) := Nat.mul_le_mul ih h'
      _ = _ := by
        rw [mul_right_comm (n.choose (p + 1)) _ (p + 1), Nat.choose_succ_right_eq, pow_succ]
        ring

/-- **Inverse powers of the volume.** With total centered strength
at most `J N`, the gap at minority count `m` is bounded by
`J L (2L/N)^m`. This has no size-dependent prefactor for fixed range.
It also gives exponential suppression if `L/N` stays strictly below
one half and the minority count grows proportionally to volume. -/
theorem gap_mul_pow_min_le (e : V ≃ ZMod N) (hN : 2 * L < N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L) (hk : 0 < k) (hkN : k < N)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k})
    (c : ι → ℂ) {J : ℝ} (hJ : ∑ t, ‖Φ.term t - c t • 1‖ ≤ J * N) :
    let m := min k (N - k)
    Δ * (N : ℝ) ^ m ≤ J * L * (2 * L : ℝ) ^ m := by
  intro m
  have h := gap_ring_choose_le e hN hT hk hkN hH hg hgs c
  have hp : 0 < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold m; omega))
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (hk.trans hkN)
  have hratio (t) : ((T t).card.choose (m + 1) : ℝ) * (N : ℝ) ^ (m + 1) ≤
      (N.choose (m + 1) : ℝ) * (L : ℝ) ^ (m + 1) := by
    have ht := (hT t).card_le
    exact_mod_cast (choose_scale (show (T t).card ≤ N by omega) (m + 1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
  apply le_of_mul_le_mul_right _ (mul_pos hp hn)
  calc
    _ = (Δ * (N.choose (m + 1) : ℝ)) * (N : ℝ) ^ (m + 1) := by ring
    _ ≤ 2 ^ m * ∑ t, (((T t).card.choose (m + 1) : ℝ) * (N : ℝ) ^ (m + 1)) *
        ‖Φ.term t - c t • 1‖ := by
      refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N : ℝ) ^ (m + 1))).trans_eq ?_
      rw [mul_assoc, sum_mul]
      exact congrArg ((2 : ℝ) ^ m * ·) (sum_congr rfl fun t _ ↦ mul_right_comm _ _ _)
    _ ≤ 2 ^ m * ∑ t, ((N.choose (m + 1) : ℝ) * (L : ℝ) ^ (m + 1)) *
        ‖Φ.term t - c t • 1‖ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hratio t) (norm_nonneg _))
        (by positivity)
    _ ≤ 2 ^ m * ((N.choose (m + 1) : ℝ) * (L : ℝ) ^ (m + 1) * (J * N)) := by
      rw [← mul_sum]
      gcongr
    _ = _ := by ring

end MPSTensor.Dicke
