/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCyclicWordSpan

/-!
# Length needed to force product structure

Let `D` be the minimum periodic bond and `K` an upper bound on all
Schmidt ranks. A small sector of size `s` in a block of period `m`
satisfies `sm ≤ D` and `s²m ≤ K`. It controls each repeated segment.
For the least `q` with `r^(2q) > K`, either `m > 2q` and `2qs²m` fits
in the bond threshold or `m ≤ 2q` and the exponential growth pays for
all repeated segments at a total cost at most `6K`.

Project result for exact MPS under permutations, arXiv:2410.19541.
-/

@[expose] public section

namespace MPSTensor

/-- A sufficient length for a minimum-bond ring with `D ≤ K` to split
into `D` products. It suffices to reach twice either the rank threshold
or the bond threshold with a linear allowance for alternating cuts. -/
def rankRigidityLength (D K : ℕ) : ℕ :=
  max (2 * periodicWordSpanBound D)
    (min (2 * periodicWordSpanBound K) (periodicWordSpanBound D + 6 * K))

variable {D K m s r q : ℕ}

/-- If the bond is at most the rank ceiling, a length depending on that
ceiling alone suffices. -/
theorem rankRigidityLength_le (hd : D ≤ K) :
    rankRigidityLength D K ≤ 2 * periodicWordSpanBound K :=
  max_le (Nat.mul_le_mul_left _ (blockInjectivityBound_mono hd)) (min_le_left _ _)

/-- Increasing the input bond can only increase the required length. -/
theorem rankRigidityLength_mono {E : ℕ} (he : E ≤ D) (K : ℕ) :
    rankRigidityLength E K ≤ rankRigidityLength D K :=
  max_le_max (Nat.mul_le_mul_left _ (blockInjectivityBound_mono he))
    (min_le_min le_rfl (Nat.add_le_add_right (blockInjectivityBound_mono he) _))


private lemma long_pairs (hr : 2 ≤ r) (hq : 4 ≤ q) :
    (2 * q) ^ 2 ≤ 6 * (r ^ 2) ^ (q - 2) := by
  have h : 4 ≤ r ^ 2 := by nlinarith
  induction q, hq using Nat.le_induction with
  | base =>
    exact le_trans (by decide : (2 * 4) ^ 2 ≤ 6 * 4 ^ 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
  | succ q hq ih =>
    rw [show q + 1 - 2 = q - 2 + 1 by omega, pow_succ (r ^ 2) (q - 2),
      ← mul_assoc 6]
    exact le_trans (by nlinarith : (2 * (q + 1)) ^ 2 ≤ (2 * q) ^ 2 * 4)
      (Nat.mul_le_mul ih h)

private lemma pairs_cost (hr : 2 ≤ r) (hs : s ≤ r) (hm : m ≤ 2 * q)
    (hk : s ^ 2 * m ≤ K) (he : (r ^ 2) ^ (q - 1) ≤ K) :
    2 * q * (s ^ 2 * m) ≤ 6 * K := by
  by_cases hq : q ≤ 3
  · exact Nat.mul_le_mul (by omega) hk
  calc
    _ = 2 * q * m * s ^ 2 := by ring
    _ ≤ (2 * q) ^ 2 * r ^ 2 :=
      Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul_left _ hm) (Nat.pow_le_pow_left hs _)
    _ ≤ 6 * (r ^ 2) ^ (q - 2) * r ^ 2 := Nat.mul_le_mul_right _ (long_pairs hr (by omega))
    _ = 6 * (r ^ 2) ^ (q - 1) := by
      rw [mul_assoc, ← pow_succ, show q - 2 + 1 = q - 1 by omega]
    _ ≤ 6 * K := Nat.mul_le_mul_left _ he

private lemma repeated_le_bond (hs : 0 < s) (hd : s * m ≤ D) (hm : 2 * q < m) :
    2 * q * (s ^ 2 * m) ≤ periodicWordSpanBound D := by
  have h := Nat.mul_lt_mul_of_pos_left hm hs
  have h' := Nat.mul_le_mul_right (s * m) h
  have := blockInjectivityBound_add (s * m)
  exact le_trans (by nlinarith : 2 * q * (s ^ 2 * m) ≤ blockInjectivityBound (s * m))
    (blockInjectivityBound_mono hd)

/-- A cut exceeding the rank ceiling fits at the stated length whenever
there is a sector of rank `r ≥ 2` and a control sector of size `s ≤ r`. -/
theorem exists_alternating_length (hr : 2 ≤ r) (hs : 0 < s) (hsr : s ≤ r)
    (hm : 0 < m) (hd : s * m ≤ D) (hk : s ^ 2 * m ≤ K) (hlt : D < K) :
    ∃ q, K < r ^ (2 * q) ∧
      2 * q * (s ^ 2 * m) + periodicWordSpanBound D ≤ rankRigidityLength D K := by
  have ha : 4 ≤ r ^ 2 := by nlinarith
  have hex : ∃ t, K < (r ^ 2) ^ t := ⟨K, Nat.lt_pow_self (by omega)⟩
  let q := Nat.find hex
  have hq : K < (r ^ 2) ^ q := Nat.find_spec hex
  refine ⟨q, by rwa [pow_mul], ?_⟩
  unfold rankRigidityLength
  by_cases hc : 2 * q < m
  · have := repeated_le_bond hs hd hc
    omega
  have hK : 2 ≤ K := by have := Nat.mul_pos hs hm; omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by rw [h, pow_zero] at hq; omega
  have he : (r ^ 2) ^ (q - 1) ≤ K := le_of_not_gt (Nat.find_min hex (by omega : q - 1 < q))
  have hcost := pairs_cost hr hsr (le_of_not_gt hc) hk he
  have hsq : 2 * q * (s ^ 2 * m) ≤ K ^ 2 := by
    by_cases h6 : 6 ≤ K
    · exact hcost.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h6)
    have hsmall : 2 * q ≤ K := by
      by_cases h4 : 4 ≤ K
      · have : q ≤ 2 := Nat.find_min' hex (by nlinarith)
        omega
      have : q ≤ 1 := Nat.find_min' hex (by rw [pow_one]; omega)
      omega
    rw [sq K]
    exact Nat.mul_le_mul hsmall hk
  have he' : blockInjectivityBound D + K ^ 2 ≤ 2 * blockInjectivityBound K := by
    have h₁ := blockInjectivityBound_mono (show D ≤ K - 1 by omega)
    have h₂ := blockInjectivityBound_add (K - 1)
    have h₃ := blockInjectivityBound_add K
    nlinarith [Nat.sub_add_cancel (show 1 ≤ K by omega)]
  unfold periodicWordSpanBound at *
  omega

end MPSTensor
