/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.Clock
public import TNLean.MPS.Examples.Dicke.CoprimeInterval
public import TNLean.MPS.Examples.Dicke.LowerBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-root cost with leading constant one

Put \(M=\lfloor\sqrt N\rfloor+1\) and \(\delta=M^2-N\). A period \(p=M+j\)
just above \(M+\sqrt\delta\) has small remainder because
\(N=p(M-j)+(j^2-\delta)\). We can also require \(\gcd(p,N)=1\) by allowing
a subpower displacement in \(j\). This gives exact, nonnegative periodic W tensors
of dimension at most \(\sqrt N + N^{1/4+o(1)}\).
-/

@[expose] public section

open Filter

namespace MPSTensor

variable {N : ℕ}

namespace Dicke

/-- An explicit bound for the additive cost above the integer square root. -/
def clockOverhead (N : ℕ) : ℕ :=
  let b := Nat.sqrt ((N.sqrt + 1) ^ 2 - N)
  let H := 4 ^ N.primeFactors.card
  1 + b + H + 2 * b * H + H ^ 2

private lemma small_remainder {M j : ℕ} (hN : N ≤ M ^ 2) (hj : M ^ 2 - N ≤ j ^ 2) :
    N % (M + j) ≤ j ^ 2 - (M ^ 2 - N) := by
  have ht : N + (M + j) * j = (M + j) * M + (j ^ 2 - (M ^ 2 - N)) := by
    have h₁ := Nat.sub_add_cancel hN
    have h₂ := Nat.sub_add_cancel hj
    nlinarith
  have hm : N ≡ j ^ 2 - (M ^ 2 - N) [MOD M + j] :=
    (Nat.add_modulus_mul_modEq_iff (b := j)).mp <| by
      rw [ht, Nat.modulus_mul_add_modEq_iff]
  exact (show N % (M + j) = _ from hm).le.trans (Nat.mod_le _ _)

/-- The overhead is of order \(N^{1/4+o(1)}\), expressed using integer powers. -/
theorem eventually_clockOverhead_pow_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, clockOverhead N ^ (4 * k) ≤ N ^ (k + 1) := by
  let C := 6 ^ (4 * k) * 9 ^ k
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C ^ 2),
    eventually_coprime_interval_pow_le (4 * k * 2 * 2)] with N hN hC hH
  let b := Nat.sqrt ((N.sqrt + 1) ^ 2 - N)
  let H := 4 ^ N.primeFactors.card
  have hb : 1 ≤ b := Nat.sqrt_pos.mpr <| Nat.sub_pos_of_lt (Nat.lt_succ_sqrt' N)
  have hh : 0 < H := by dsimp [H]; positivity
  have h₁ : clockOverhead N ≤ 6 * H ^ 2 * b := by
    have hbH : b ≤ H ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
    have hH2 : H ≤ H ^ 2 := Nat.le_self_pow (by decide) H
    have hHb : H ^ 2 ≤ H ^ 2 * b := Nat.le_mul_of_pos_right _ hb
    have hb' : b * H ≤ H ^ 2 * b := by rw [mul_comm]; gcongr
    change 1 + b + H + 2 * b * H + H ^ 2 ≤ _
    nlinarith
  have h₂ : b ^ 4 ≤ 9 * N := by
    have hs := Nat.sqrt_le' N
    have hle : (N.sqrt + 1) ^ 2 - N ≤ 3 * N.sqrt := by
      have := Nat.sqrt_pos.mpr hN
      have := Nat.sub_add_cancel (Nat.lt_succ_sqrt' N).le
      nlinarith
    have hle' : b ^ 2 ≤ 3 * N.sqrt := (Nat.sqrt_le' _).trans hle
    calc
      _ = (b ^ 2) ^ 2 := by ring
      _ ≤ (3 * N.sqrt) ^ 2 := Nat.pow_le_pow_left hle' _
      _ ≤ 9 * N := by nlinarith
  have h₃ : C * H ^ (4 * k * 2) ≤ N := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow, ← pow_mul, sq N]
    exact Nat.mul_le_mul hC hH
  calc
    _ ≤ (6 * H ^ 2 * b) ^ (4 * k) := Nat.pow_le_pow_left h₁ _
    _ = 6 ^ (4 * k) * H ^ (4 * k * 2) * (b ^ 4) ^ k := by ring
    _ ≤ 6 ^ (4 * k) * H ^ (4 * k * 2) * (9 * N) ^ k := by gcongr
    _ = C * H ^ (4 * k * 2) * N ^ k := by dsimp [C]; rw [mul_pow]; ring
    _ ≤ N ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ h₃

end Dicke

open Dicke in
/-- An explicit finite-size upper bound with asymptotically optimal leading constant.
The witness is a clock with zero-one entries. -/
theorem exists_isPeriodicWState_le_sqrt_add_clockOverhead (hN : 0 < N) :
    ∃ D ≤ N.sqrt + clockOverhead N, ∃ c : WClock D, IsPeriodicWState c.tensor N := by
  let M := N.sqrt + 1
  let b := Nat.sqrt (M ^ 2 - N)
  let H := 4 ^ N.primeFactors.card
  obtain ⟨p, hp, hp', hc⟩ := exists_coprime_in_interval hN (M + b)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ p by omega)
  have hj : b < j := by omega
  have hj' : j ≤ b + H := by dsimp [H]; omega
  have hd : M ^ 2 - N < j ^ 2 := Nat.sqrt_lt'.mp hj
  obtain ⟨D, hD, c, he⟩ := WClock.exists_of_coprime hN
    (show N.sqrt < M + j by dsimp [M]; omega) hc
  have hr := small_remainder (M := M) (Nat.lt_succ_sqrt' N).le hd.le
  have hr' : N % (M + j) ≤ 2 * b * H + H ^ 2 := by
    have hb : b ^ 2 ≤ M ^ 2 - N := Nat.sqrt_le' _
    have hs : j ^ 2 ≤ (b + H) ^ 2 := by gcongr
    have := Nat.sub_add_cancel hd.le
    nlinarith
  refine ⟨D, ?_, c, he⟩
  change D ≤ N.sqrt + (1 + b + H + 2 * b * H + H ^ 2)
  dsimp [M] at *
  omega

/-- For every fixed positive integer \(k\) and all sufficiently large \(N\), the
additive cost above \(\lfloor\sqrt N\rfloor\) is at most \(N^{1/4+1/(4k)}\).
The universal lower bound and a constructive upper bound apply at the same length. -/
theorem eventually_isPeriodicWState_near_sqrt (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ D, N ≤ D ^ 2 ∧ (D - N.sqrt) ^ (4 * k) ≤ N ^ (k + 1) ∧
      ∃ c : WClock D, IsPeriodicWState c.tensor N := by
  filter_upwards [eventually_ge_atTop 1, Dicke.eventually_clockOverhead_pow_le k] with N hN h
  obtain ⟨D, hD, c, hc⟩ := exists_isPeriodicWState_le_sqrt_add_clockOverhead hN
  exact ⟨D, le_sq_of_isPeriodicWState _ hc,
    (Nat.pow_le_pow_left (show D - N.sqrt ≤ Dicke.clockOverhead N by omega) _).trans h, c, hc⟩

end MPSTensor
