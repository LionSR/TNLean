/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeParent

/-!
# Density fluctuations in a Dicke vector

Restricting a Dicke vector to configurations with a particle at site `i` gives
a vector `occupiedAt k i`. Its Gram matrix on mean-zero profiles is a scalar,
the number of configurations with a prescribed occupied and empty site. The
same scalar bounds the product of norms with two empty and two occupied
sites, by log-concavity of the binomial coefficients.

These identities prepare a variational gap bound. They are project results.
-/

@[expose] public section

noncomputable section

open ManyBody
open scoped BigOperators InnerProductSpace

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] {i j : V} {k : ℕ}

/-- The part of the Dicke vector with an excitation at `i`. -/
def occupiedAt (k : ℕ) (i : V) : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 fun σ ↦ if σ i = 1 then amplitude V k σ else 0

/-- The part of the Dicke vector with two specified bits. -/
def pinPair (k : ℕ) (i j : V) (a b : Fin 2) : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 fun σ ↦ if σ i = a ∧ σ j = b then amplitude V k σ else 0

/-- The total occupation on a Dicke vector is fixed. -/
theorem sum_occupiedAt (V : Type*) [Fintype V] (k : ℕ) :
    ∑ i : V, occupiedAt k i = (k : ℂ) • state V k := by
  ext σ
  simp only [occupiedAt, state, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold amplitude
  split <;> simp_all [weight]

/-- Permutation-invariant vectors pair equally with all site occupations. -/
theorem inner_occupiedAt_eq [DecidableEq V] {ψ : EuclideanSpace ℂ (V → Fin 2)}
    (hψ : Function.FactorsThrough (WithLp.ofLp ψ) weight) (k : ℕ) (i j : V) :
    ⟪ψ, occupiedAt k i⟫_ℂ = ⟪ψ, occupiedAt k j⟫_ℂ := by
  classical
  let e := Equiv.swap i j
  let f := Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))
  rw [PiLp.inner_apply, PiLp.inner_apply, ← f.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change ⟪ψ (σ ∘ e), occupiedAt k i (σ ∘ e)⟫_ℂ = _
  have hw := weight_comp_equiv σ e
  rw [show ψ (σ ∘ e) = ψ σ from hψ hw]
  simp only [occupiedAt, amplitude, WithLp.ofLp_toLp, hw, Function.comp_apply, e,
    Equiv.swap_apply_left]

theorem occupiedAt_left (k : ℕ) (i j : V) :
    occupiedAt k i = pinPair k i j 1 0 + pinPair k i j 1 1 := by
  ext σ
  rcases show σ j = 0 ∨ σ j = 1 by omega with h | h <;> simp [occupiedAt, pinPair, h]

theorem occupiedAt_right (k : ℕ) (i j : V) :
    occupiedAt k j = pinPair k i j 0 1 + pinPair k i j 1 1 := by
  ext σ
  rcases show σ i = 0 ∨ σ i = 1 by omega with h | h <;> simp [occupiedAt, pinPair, h]

theorem state_eq_sum_pinPair (k : ℕ) (i j : V) :
    state V k = pinPair k i j 0 0 + pinPair k i j 0 1 +
      pinPair k i j 1 0 + pinPair k i j 1 1 := by
  ext σ
  rcases show σ i = 0 ∨ σ i = 1 by omega with h | h <;>
    rcases show σ j = 0 ∨ σ j = 1 by omega with h' | h' <;>
    simp [state, pinPair, h, h']

variable [DecidableEq V]

/-- Distinct assignments to the same sites have orthogonal supports. -/
theorem inner_pinPair_eq_zero {a b c d : Fin 2} (h : a ≠ c ∨ b ≠ d) :
    ⟪pinPair k i j a b, pinPair k i j c d⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  simp only [pinPair, WithLp.ofLp_toLp]
  split_ifs with h₁ h₂ <;> simp
  grind

/-- Squared norm when two distinct sites have been fixed. -/
theorem norm_pinPair_sq (k : ℕ) (hij : i ≠ j) (a b : Fin 2) :
    ‖pinPair k i j a b‖ ^ 2 = if a.val + b.val ≤ k then
      (((Fintype.card V - 2).choose (k - (a.val + b.val))) : ℝ) else 0 := by
  let D : Finset V := {i, j}
  let e := cutEquiv (fun _ : V ↦ Fin 2) D
  let x : D → Fin 2 := fun p ↦ if p.val = i then a else b
  have hD : D.card = 2 := Finset.card_pair hij
  have hcard : Fintype.card {v : V // v ∉ D} = Fintype.card V - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hD]
  have hx : weight x = a.val + b.val := by
    have hs (p : D) : (if x p = 1 then 1 else 0) = (x p).val := by split <;> omega
    rw [weight_eq_sum]
    simp_rw [hs]
    rw [← Finset.sum_subtype D (fun _ ↦ Iff.rfl) (fun v ↦ (if v = i then a else b).val)]
    simp [D, Finset.sum_pair hij, hij.symm]
  have he (σ : V → Fin 2) : σ i = a ∧ σ j = b ↔ (e σ).1 = x := by
    constructor
    · rintro ⟨ha, hb⟩
      funext p
      change σ p.val = _
      have hp := p.property
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp <;> simp [x, hp, ha, hb, hij.symm]
    · intro h
      have hi := congrFun h ⟨i, by simp [D]⟩
      have hj := congrFun h ⟨j, by simp [D]⟩
      change σ i = _ at hi
      change σ j = _ at hj
      exact ⟨by simpa [x] using hi, by simpa [x, hij.symm] using hj⟩
  rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [pinPair, WithLp.ofLp_toLp, he, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, amplitude, e, weight_cutEquiv_symm, hx]
    split_ifs with h
    · have h' (τ : ComplConfig (fun _ : V ↦ Fin 2) D) :
          a.val + b.val + weight τ = k ↔ weight τ = k - (a.val + b.val) := by omega
      simp [h', apply_ite, ite_pow, card_weight, hcard]
    · have h' (τ : ComplConfig (fun _ : V ↦ Fin 2) D) :
          a.val + b.val + weight τ ≠ k := by omega
      simp [h']
  · intro y _ hy
    simp [hy]
  · simp

/-- Number of configurations with a prescribed occupied and a prescribed
empty site in the nontrivial sector `0 < k < N`. -/
def pairCount (N k : ℕ) : ℝ := ((N - 2).choose (k - 1) : ℝ)

theorem pairCount_pos {N : ℕ} (hk : 0 < k) (hkN : k < N) : 0 < pairCount N k := by
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- The mixed assignments give the exact normalization of fluctuations. -/
theorem norm_pinPair_mul_eq (hij : i ≠ j) (hk : 0 < k) :
    ‖pinPair k i j 1 0‖ * ‖pinPair k i j 0 1‖ = pairCount (Fintype.card V) k := by
  have h₁ : ‖pinPair k i j 1 0‖ ^ 2 = pairCount (Fintype.card V) k := by
    simp [norm_pinPair_sq k hij, pairCount, show 1 ≤ k from hk]
  have h₂ : ‖pinPair k i j 0 1‖ ^ 2 = pairCount (Fintype.card V) k := by
    simp [norm_pinPair_sq k hij, pairCount, show 1 ≤ k from hk]
  rw [show ‖pinPair k i j 0 1‖ = ‖pinPair k i j 1 0‖ from
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₂.trans h₁.symm), ← sq, h₁]

private theorem binomial_log_concave (n l : ℕ) :
    n.choose l * n.choose (l + 2) ≤ n.choose (l + 1) ^ 2 := by
  by_cases h : l < n
  · apply le_of_mul_le_mul_right _ (show 0 < (n - l) * (l + 2) by
      have := Nat.sub_pos_of_lt h
      positivity)
    calc
      _ = n.choose l * (n - l) * (n.choose (l + 2) * (l + 2)) := by ring
      _ = n.choose (l + 1) * (l + 1) * (n.choose (l + 1) * (n - (l + 1))) := by
        rw [← Nat.choose_succ_right_eq, Nat.choose_succ_right_eq n (l + 1)]
      _ ≤ n.choose (l + 1) * (l + 2) * (n.choose (l + 1) * (n - l)) := by
        gcongr <;> omega
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (show n < l + 2 by omega), mul_zero]
    exact Nat.zero_le _

/-- The same normalization controls the other two complementary
assignments. The bound is uniform even close to zero or full filling. -/
theorem norm_pinPair_mul_le (k : ℕ) (hij : i ≠ j) :
    ‖pinPair k i j 0 0‖ * ‖pinPair k i j 1 1‖ ≤ pairCount (Fintype.card V) k := by
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow, norm_pinPair_sq k hij, norm_pinPair_sq k hij]
  simp only [Fin.val_zero, Fin.val_one, add_zero, zero_le, ↓reduceIte, Nat.sub_zero]
  split
  · rw [mul_comm]
    have h₁ : k - 2 + 2 = k := by omega
    have h₂ : k - 2 + 1 = k - 1 := by omega
    exact_mod_cast (show (Fintype.card V - 2).choose (k - 2) * (Fintype.card V - 2).choose k ≤
      (Fintype.card V - 2).choose (k - 1) ^ 2 by
        simpa only [h₁, h₂] using binomial_log_concave (Fintype.card V - 2) (k - 2))
  · rw [mul_zero]
    exact sq_nonneg _

/-- The Gram matrix of the occupation vectors acts by `pairCount` on
mean-zero profiles. -/
theorem inner_occupiedAt_of_ne (hij : i ≠ j) (hk : 0 < k) :
    ⟪occupiedAt k i, occupiedAt k j⟫_ℂ =
      ⟪occupiedAt k i, occupiedAt k i⟫_ℂ - (pairCount (Fintype.card V) k : ℂ) := by
  have ht : ⟪pinPair k i j 1 0, pinPair k i j 1 0⟫_ℂ = (pairCount (Fintype.card V) k : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    simp [norm_pinPair_sq k hij, pairCount, show 1 ≤ k from hk]
  rw [occupiedAt_left k i j, occupiedAt_right k i j]
  simp only [inner_add_left, inner_add_right, ht,
    inner_pinPair_eq_zero (a := 1) (b := 0) (c := 0) (d := 1) (by decide),
    inner_pinPair_eq_zero (a := 1) (b := 0) (c := 1) (d := 1) (by decide),
    inner_pinPair_eq_zero (a := 1) (b := 1) (c := 0) (d := 1) (by decide),
    inner_pinPair_eq_zero (a := 1) (b := 1) (c := 1) (d := 0) (by decide)]
  ring

end MPSTensor.Dicke
