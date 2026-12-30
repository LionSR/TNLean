/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.WStateConstruction
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
import TNLean.Algebra.CoprimeIntervals

/-!
# Sharp asymptotics for the periodic W state

The least bond dimension of an exact translation-invariant periodic W tensor is
asymptotic to `√N`, with leading constant one. In fact the error is
`O(N^(1/4+ε))` for every `ε > 0`, stated below using integer powers.

For `s = ⌈√N⌉`, write `N = s² - δ`. Take `a` just above `√δ` so that `s + a`
is coprime to `N`. Since `N = (s+a)(s-a) + (a²-δ)`, a cycle of length `s+a` and a
path of length at most `a²-δ` put the reset at the last label. The elementary sieve
in `CoprimeIntervals` bounds the gap from `√δ` to `a` uniformly in `N`.

These are project results on arXiv:2011.12127, Appendix A, line 2362, and
arXiv:quant-ph/0608197, lines 655–657.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace MPSTensor

variable {N p s a : ℕ}

/-- A coprime cycle with `p² ≥ N` requires only `N % p` extra labels.
In particular its reset needs a full traversal of the cycle. -/
theorem periodicWBond_le_add_mod (hN : 0 < N) (hp : 1 < p)
    (hc : p.Coprime N) (hs : N ≤ p ^ 2) :
    periodicWBond N ≤ p + N % p := by
  by_cases h : N ≤ p
  · have he := isPeriodicWState_periodicWTensor_div hN hp hc
    have hn : periodicWBond N ≤ p + N / (p + 1) :=
      periodicWBond_le he
    rw [Nat.div_eq_of_lt (by omega)] at hn
    omega
  have ht : N % p < N := (Nat.mod_lt _ (by omega)).trans (by omega)
  have hsize : N < (p + 1) * (p + N % p) := by
    apply lt_of_lt_of_le (b := (p + 1) * p) (by nlinarith only [hs, hp])
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact periodicWBond_le (isPeriodicWState_periodicWTensor_of_modEq hp ht hc
    (Nat.mod_modEq N p).symm hsize)

/-- The excess above the side of a bounding square is controlled by the
difference of two squares. -/
theorem periodicWBond_le_of_offset (hN : 0 < N) (hs : N ≤ s ^ 2)
    (ha : s ^ 2 - N < a ^ 2) (hc : (s + a).Coprime N) :
    periodicWBond N ≤ s + a + (a ^ 2 - (s ^ 2 - N)) := by
  have hp : 1 < s + a := by nlinarith
  refine (periodicWBond_le_add_mod hN hp hc (by nlinarith)).trans
    (Nat.add_le_add_left ?_ _)
  by_cases h : s ≤ a
  · have := Nat.pow_le_pow_left h 2
    exact (Nat.mod_le _ _).trans (by omega)
  have he : N = a ^ 2 - (s ^ 2 - N) + (s + a) * (s - a) := by
    have he' : (s + a) * (s - a) + a ^ 2 = s ^ 2 := by
      nlinarith [Nat.sub_add_cancel (show a ≤ s by omega)]
    omega
  calc
    _ = (a ^ 2 - (s ^ 2 - N) + (s + a) * (s - a)) % (s + a) := congrArg (· % (s + a)) he
    _ ≤ _ := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_le _ _

/-- On perfect squares the dimension differs from the lower bound by at most two. -/
theorem periodicWBond_sq_le (hs : 0 < s) : periodicWBond (s ^ 2) ≤ s + 2 := by
  have hc : (s + 1).Coprime (s ^ 2) := (Nat.coprime_self_add_left.mpr
    (Nat.coprime_one_left s)).pow_right _
  simpa [add_assoc] using periodicWBond_le_of_offset (pow_pos hs 2) le_rfl
    (show s ^ 2 - s ^ 2 < 1 ^ 2 by simp) hc

private lemma periodicWBond_error (hN : 0 < N) (hs : s = (N - 1).sqrt + 1)
    {b g : ℕ} (hb : b = (s ^ 2 - N).sqrt) (hg : 0 < g) (hc : (s + b + g).Coprime N) :
    (periodicWBond N - N.sqrt) ^ 4 ≤ 27648 * N * g ^ 8 := by
  have hlo : N ≤ s ^ 2 := by
    rw [hs]
    simpa [Nat.sub_add_cancel hN] using Nat.succ_le_succ_sqrt' (N - 1)
  have hhi : s ^ 2 ≤ N + 2 * s := by
    rw [hs]
    nlinarith [Nat.sqrt_le (N - 1), Nat.sub_add_cancel hN]
  have hsq : s ^ 2 ≤ 3 * N := by
    have := Nat.sqrt_le_self (N - 1)
    omega
  have hbsq : b ^ 2 ≤ s ^ 2 - N := by rw [hb, sq]; exact Nat.sqrt_le _
  have hnear : (b + 1) ^ 2 ≤ 6 * s := by
    have : b ^ 2 ≤ 2 * s := by omega
    have hspos : 1 ≤ s := by omega
    nlinarith only [this, hspos, Nat.le_self_pow (by decide : 2 ≠ 0) b]
  have hbound : (b + 1) ^ 4 ≤ 108 * N := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    nlinarith only [hsq, Nat.pow_le_pow_left hnear 2]
  have ha : s ^ 2 - N < (b + g) ^ 2 := by
    rw [sq (b + g), ← Nat.sqrt_lt, ← hb]
    omega
  rw [add_assoc] at hc
  have hu := periodicWBond_le_of_offset hN hlo ha hc
  have hgap : periodicWBond N - N.sqrt ≤ 4 * (b + 1) * g ^ 2 := by
    have hbase : s ≤ N.sqrt + 1 := by rw [hs]; exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (by omega))
    have ht : (b + g) ^ 2 - (s ^ 2 - N) ≤ 2 * b * g + g ^ 2 := by
      rw [add_sq]
      omega
    have hv : 1 + b + g + 2 * b * g + g ^ 2 ≤ 4 * (b + 1) * g ^ 2 := by
      have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) g
      nlinarith only [hg, h₂, Nat.mul_le_mul_left b h₂, Nat.le_mul_of_pos_right b hg]
    omega
  apply (Nat.pow_le_pow_left hgap 4).trans
  rw [mul_pow, mul_pow, ← pow_mul, show 2 * 4 = 8 by decide]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Subleading error.** For each positive integer `r`, the error above `⌊√N⌋`
is `O(N^((r+1)/(4r)))`. This gives every exponent greater than `1/4`. -/
theorem periodicWBond_error_pow (r : ℕ) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      (periodicWBond N - N.sqrt) ^ (4 * r) ≤ C * N ^ (r + 1) := by
  obtain ⟨C, hC⟩ := Nat.exists_coprime_pow_sub_le (8 * r)
  refine ⟨27648 ^ r * C, fun N hN ↦ ?_⟩
  let s := (N - 1).sqrt + 1
  let b := (s ^ 2 - N).sqrt
  obtain ⟨g, hg, hc, hpow⟩ := hC N hN (s + b)
  rw [pow_mul]
  apply (Nat.pow_le_pow_left (periodicWBond_error hN rfl rfl hg hc) r).trans
  rw [mul_pow, mul_pow, ← pow_mul, pow_succ]
  apply (Nat.mul_le_mul_left _ hpow).trans
  exact le_of_eq (by ring)

/-- **Sharp asymptotics.** The minimum periodic bond dimension for the W state
divided by the square root of the number of sites tends to one. -/
theorem periodicWBond_isEquivalent_sqrt :
    (fun N : ℕ ↦ (periodicWBond N : ℝ)) ~[atTop] (fun N : ℕ ↦ Real.sqrt N) := by
  have hn : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [hn] with N hN
    exact (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  exact tendsto_periodicWBond_div_sqrt

end MPSTensor
