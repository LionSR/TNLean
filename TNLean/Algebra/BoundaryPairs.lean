/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.BalancedIntervals

/-!
# Equal masses on unequal blocks

Give each of `N` sites mass `n`. A transfer of the fractional
remainder at each rounded cut makes the mass of every block exactly
`N`. For `2*n ≤ N` the transfers are across pairwise disjoint edges.
We describe the pairing by a second partition whose classes have
diameter at most one, keeping total mass on each class unchanged.
These are project results.
-/

@[expose] public section

open Fin.CommRing Finset

namespace BalancedIntervals

variable {N n : ℕ} [NeZero N] [NeZero n]

/-- At a cut, the part of an indivisible site that must be moved to
the previous block, in units of `1/n` of a site. -/
def remainder (N n t : ℕ) := ((t + 1) * n - 1) / N * N - t * n

omit [NeZero N] in
theorem remainder_lt (N n : ℕ) [NeZero n] (t : ℕ) : remainder N n t < n := by
  have h := Nat.div_mul_le_self ((t + 1) * n - 1) N
  unfold remainder
  rw [add_mul, one_mul] at h ⊢
  have := NeZero.pos n
  omega

theorem remainder_cut (h : n ≤ N) (i : ℕ) :
    remainder N n (cut N n i) = i * N % n := by
  let x := cut N n i
  have he : i * N % n + x * n = i * N := Nat.mod_add_div' _ _
  have hr := Nat.mod_lt (i * N) (NeZero.pos n)
  have hx : ((x + 1) * n - 1) / N = i := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos N), Nat.succ_mul i, add_mul, one_mul]
      omega
    · rw [Nat.le_div_iff_mul_le (NeZero.pos N), add_mul, one_mul]
      omega
  change ((x + 1) * n - 1) / N * N - x * n = _
  rw [hx]
  omega

theorem remainder_zero (h : n ≤ N) : remainder N n 0 = 0 := by
  simpa using remainder_cut h 0

theorem remainder_end (h : n ≤ N) : remainder N n N = 0 := by
  simpa using remainder_cut h n

omit [NeZero n] in
/-- Positive transfers cannot be adjacent if each block has mean
length at least two. -/
theorem remainder_succ_eq_zero (h : 2 * n ≤ N) {t : ℕ} (ht : remainder N n t ≠ 0) :
    remainder N n (t + 1) = 0 := by
  let q := ((t + 1) * n - 1) / N
  have hq : t * n < q * N := Nat.lt_of_sub_ne_zero ht
  have h₀ : q * N ≤ (t + 1) * n - 1 := Nat.div_mul_le_self _ _
  have h₁ : ((t + 1 + 1) * n - 1) / N < q + 1 := by
    simp only [Nat.div_lt_iff_lt_mul (NeZero.pos N), add_mul, one_mul]
    omega
  exact Nat.sub_eq_zero_of_le ((Nat.mul_le_mul_right N (Nat.le_of_lt_succ h₁)).trans
    (h₀.trans (Nat.sub_le _ _)))

/-- Balanced mass at site `t`. -/
def mass (N n t : ℕ) := n + remainder N n (t + 1) - remainder N n t

theorem mass_add_remainder (N n : ℕ) [NeZero n] (t : ℕ) :
    mass N n t + remainder N n t = n + remainder N n (t + 1) :=
  Nat.sub_add_cancel ((remainder_lt N n t).le.trans (Nat.le_add_right _ _))

theorem mass_pos (N n : ℕ) [NeZero n] (t : ℕ) : 0 < mass N n t :=
  Nat.sub_pos_of_lt ((remainder_lt N n t).trans_le (Nat.le_add_right _ _))

theorem mass_Ico (N n : ℕ) [NeZero n] {a b : ℕ} (h : a ≤ b) :
    (∑ t ∈ Ico a b, mass N n t) + (a * n + remainder N n a) =
      b * n + remainder N n b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, Nat.succ_mul]
    have := mass_add_remainder N n b
    omega

/-- **Each block has exactly the same mass**, including when `n`
does not divide `N`. -/
theorem sum_mass_block (h : n ≤ N) (i : Fin n) :
    ∑ v : Fin N with block n v = i, mass N n v.val = N := by
  let a := cut N n i.val
  let b := cut N n (i.val + 1)
  have hab : a ≤ b := cut_mono N n (Nat.le_succ _)
  have hb : b ≤ N := (cut_mono N n (show i.val + 1 ≤ n from i.isLt)).trans_eq (cut_end N n)
  have he : ∑ v : Fin N with block n v = i, mass N n v.val =
      ∑ t ∈ Ico a b, mass N n t := by
    refine sum_bij (fun v _ ↦ v.val) ?_ (fun _ _ _ _ e ↦ Fin.ext e) ?_ (fun _ _ ↦ rfl)
    · intro v hv
      exact mem_Ico.mpr ((block_eq_iff v i).mp (mem_filter.mp hv).2)
    · intro t ht
      refine ⟨⟨t, (mem_Ico.mp ht).2.trans_le hb⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact (block_eq_iff _ _).mpr (mem_Ico.mp ht)
  have hr (j) : cut N n j * n + remainder N n (cut N n j) = j * N := by
    rw [remainder_cut h, add_comm]
    exact Nat.mod_add_div' _ _
  rw [he]
  have hm := mass_Ico N n hab
  unfold a b at hm ⊢
  rw [hr, hr, add_mul, one_mul] at hm
  omega

/-- Pair each site carrying a nonzero transfer with its predecessor.
Sites away from the adjusted cuts are singletons. -/
def pair (n : ℕ) (v : Fin N) : Fin N :=
  if remainder N n (v.val + 1) = 0 then v else v + 1

theorem pair_eq (n : ℕ) (v : Fin N) : pair n v = v ∨ pair n v = v + 1 := by
  unfold pair
  split <;> simp

theorem remainder_add_one (h : n ≤ N) (v : Fin N) :
    remainder N n (v.val + 1) = remainder N n (v + 1).val := by
  rw [show v + 1 = ((v.val + 1 : ℕ) : Fin N) by simp, Fin.val_natCast]
  rcases Nat.eq_or_lt_of_le (show v.val + 1 ≤ N from v.isLt) with e | h'
  · rw [e, Nat.mod_self, remainder_end h, remainder_zero h]
  rw [Nat.mod_eq_of_lt h']

/-- Transfers cancel exactly inside each class of the pairing.
This includes the case of an empty class. -/
theorem sum_mass_pair (h : 2 * n ≤ N) (i : Fin N) :
    ∑ v : Fin N with pair n v = i, mass N n v.val =
      ∑ _v : Fin N with pair n _v = i, n := by
  have hshift : ∑ v : Fin N with pair n v = i, remainder N n (v.val + 1) =
      ∑ v : Fin N with pair n v = i, remainder N n v.val := by
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun v ↦ ?_
    rw [Equiv.coe_addRight]
    have hn := remainder_add_one (show n ≤ N by omega) v
    by_cases hz : remainder N n (v.val + 1) = 0
    · simp only [← hn, hz, ite_self]
    have h₀ : pair n v = v + 1 := ite_eq_right hz
    have h₁ : pair n (v + 1) = v + 1 :=
      ite_eq_left (remainder_succ_eq_zero h (hn ▸ hz))
    rw [h₀, h₁, hn]
  have he := sum_congr (s₁ := {v : Fin N | pair n v = i}) rfl
    (fun v _ ↦ mass_add_remainder N n v.val)
  rw [sum_add_distrib, sum_add_distrib, hshift] at he
  exact Nat.add_right_cancel he

omit [NeZero N] in
theorem remainder_eq_zero_of_dvd (h : n ∣ N) (t : ℕ) : remainder N n t = 0 := by
  let q := ((t + 1) * n - 1) / N
  by_contra hn
  have he : t * n < q * N := Nat.lt_of_sub_ne_zero hn
  have hl : q * N ≤ (t + 1) * n - 1 := Nat.div_mul_le_self _ _
  obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right h q
  rw [hm, mul_comm n m] at he hl
  have h' := (Nat.mul_lt_mul_right (NeZero.pos n)).mp he
  have hp : 0 < (t + 1) * n := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos n)
  have := Nat.mul_le_mul_right n (show t + 1 ≤ m from h')
  omega

/-- No adjustment is made in the divisible case. -/
theorem pair_of_dvd (h : n ∣ N) (v : Fin N) : pair n v = v :=
  ite_eq_left (remainder_eq_zero_of_dvd h _)

end BalancedIntervals
