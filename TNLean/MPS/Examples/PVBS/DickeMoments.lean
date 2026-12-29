/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState

/-!
# The number of product states needed to isolate a weight

A nonzero amplitude at weight `k > 0` in a sum of `r` homogeneous product states
cannot be followed by `r` zero amplitudes. This extends the two-product-state
argument of arXiv:quant-ph/0608197, lines 2208–2210. Applied in both directions it
gives the sharp symmetric rank lower bound for binary Dicke states.
-/

@[expose] public section

namespace MPSTensor

variable {ι : Type*} {k N : ℕ}

/-- Eliminate one term at a time with the difference `yᵢ f(m) - xᵢ f(m+1)`.
Only as many consecutive zero amplitudes as summands are needed. -/
theorem sum_pow_mul_pow_eq_zero_of_consecutive (s : Finset ι) (a x y : ι → ℂ)
    (hk : 0 < k) (hN : k + s.card ≤ N)
    (h : ∀ m, k < m → m ≤ k + s.card →
      ∑ i ∈ s, a i * (y i ^ m * x i ^ (N - m)) = 0) :
    ∑ i ∈ s, a i * (y i ^ k * x i ^ (N - k)) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing N a
  · rename_i s ih
    by_contra hne
    obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hy : y i ≠ 0 := fun hy ↦ hterm (by rw [hy, zero_pow hk.ne', zero_mul, mul_zero])
    have hcard := Finset.card_erase_add_one hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    let b := fun j ↦ a j * (y i * x j - x i * y j)
    let f := fun m ↦ ∑ j ∈ s, a j * (y j ^ m * x j ^ (n + 1 - m))
    have key (m : ℕ) (hm : m ≤ n) :
        ∑ j ∈ s.erase i, b j * (y j ^ m * x j ^ (n - m)) = y i * f m - x i * f (m + 1) := by
      unfold f
      rw [Finset.sum_erase_eq_sub hi, show b i = 0 by unfold b; ring, zero_mul, sub_zero,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + 1 - m = n - m + 1 by omega, Nat.succ_sub_succ, pow_succ, pow_succ]
      unfold b
      ring
    have hz := ih (s.erase i) (Finset.erase_ssubset hi) (N := n) b (by omega)
      (fun m hm hms ↦ by
        rw [key m (by omega), show f m = 0 from h _ hm (by omega),
          show f (m + 1) = 0 from h _ (by omega) (by omega), mul_zero, mul_zero, sub_zero])
    rw [key k (by omega), show f (k + 1) = 0 from h _ (by omega) (by omega),
      mul_zero, sub_zero] at hz
    exact hne ((mul_eq_zero.mp hz).resolve_left hy)

/-- A nonzero amplitude at positive weight `k` and zero amplitudes at all higher
weights require at least `N - k + 1` homogeneous product states. -/
theorem sub_lt_card_of_sum_pow_mul_pow [Fintype ι] (a x y : ι → ℂ)
    (hk : 0 < k) (hkN : k ≤ N)
    (hne : ∑ i, a i * (y i ^ k * x i ^ (N - k)) ≠ 0)
    (h : ∀ m, k < m → m ≤ N → ∑ i, a i * (y i ^ m * x i ^ (N - m)) = 0) :
    N - k < Fintype.card ι := by
  by_contra! hn
  rw [← Finset.card_univ] at hn
  exact hne (sum_pow_mul_pow_eq_zero_of_consecutive _ _ _ _ hk (by omega)
    fun m hm hms ↦ h _ hm (by omega))

end MPSTensor
