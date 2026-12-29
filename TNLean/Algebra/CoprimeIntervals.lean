/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intervals containing an integer coprime to a given modulus

An elementary inclusion-exclusion bound for the length of gaps between integers
coprime to `N`. In the W-state construction it lets us choose the length of the
virtual cycle within a subpolynomial distance of a prescribed label.
-/

@[expose] public section

open Finset

namespace Nat

private def sift (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Ioc 0 x).filter fun n ↦ ∀ p ∈ s, ¬ p ∣ n

private lemma card_sift_insert {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, Nat.Prime q) (x : ℕ) :
    #(sift (insert p s) x) + #(sift s (x / p)) = #(sift s x) := by
  have hrest : sift (insert p s) x = (sift s x).filter (fun n ↦ ¬ p ∣ n) := by
    ext
    simp only [sift, mem_filter, forall_mem_insert]
    tauto
  have hmul : #(sift s (x / p)) = #((sift s x).filter (fun n ↦ p ∣ n)) := by
    refine card_bij (fun n _ ↦ n * p) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hp.pos h) ?_
    · intro n hn
      obtain ⟨hn, hfree⟩ := mem_filter.mp hn
      obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨mul_pos hpos hp.pos, (le_div_iff_mul_le hp.pos).mp hle⟩, ?_⟩, dvd_mul_left _ _⟩
      intro q hq hdiv
      have hqp := ((hs q hq).dvd_mul.mp hdiv).resolve_left (hfree q hq)
      exact hps ((prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp ▸ hq)
    · intro m hm
      obtain ⟨hm, ⟨n, rfl⟩⟩ := mem_filter.mp hm
      obtain ⟨hn, hfree⟩ := mem_filter.mp hm
      obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
      refine ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
        (le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩, ?_⟩, mul_comm _ _⟩
      exact fun q hq hd ↦ hfree q hq (dvd_mul_of_dvd_right hd _)
  rw [hrest, hmul, add_comm, card_filter_add_card_filter_not]

private noncomputable def siftDensity (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - (p : ℝ)⁻¹)

private lemma siftDensity_bounds {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 ≤ siftDensity s ∧ siftDensity s ≤ 1 ∧ 1 ≤ 2 ^ s.card * siftDensity s := by
  induction s using Finset.induction_on with
  | empty => simp [siftDensity]
  | insert p s hp ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hpos : (2 : ℝ) ≤ p := by exact_mod_cast (hs p (mem_insert_self _ _)).two_le
    have hhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hpos
    have hzero : 0 ≤ (p : ℝ)⁻¹ := by positivity
    rw [card_insert_of_notMem hp, pow_succ,
      show siftDensity (insert p s) = (1 - (p : ℝ)⁻¹) * siftDensity s from prod_insert hp]
    refine ⟨mul_nonneg (by linarith) h₁, by nlinarith, h₃.trans ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 2 ^ s.card * siftDensity s by positivity)
      (show 0 ≤ 1 - 2 * (p : ℝ)⁻¹ by linarith)]

private lemma card_sift_bounds {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    (x : ℝ) * siftDensity s - (2 ^ s.card - 1) ≤ #(sift s x) ∧
    (#(sift s x) : ℝ) ≤ x * siftDensity s + (2 ^ s.card - 1) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [sift, siftDensity]
  | insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hcount : (#(sift (insert p s) x) : ℝ) + #(sift s (x / p)) = #(sift s x) := by
      exact_mod_cast card_sift_insert hprime hp hs' x
    have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hfloor : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) * (p : ℝ)⁻¹ :=
      (le_mul_inv_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self x p)
    have hceil : (x : ℝ) * (p : ℝ)⁻¹ ≤ (x / p : ℕ) + 1 := by
      apply (mul_inv_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ x hprime.pos).le
    obtain ⟨hd, hd', -⟩ := siftDensity_bounds hs'
    obtain ⟨hlo, hhi⟩ := ih hs' x
    obtain ⟨hlo', hhi'⟩ := ih hs' (x / p)
    rw [card_insert_of_notMem hp, pow_succ,
      show siftDensity (insert p s) = (1 - (p : ℝ)⁻¹) * siftDensity s from prod_insert hp]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hfloor hd,
      mul_le_mul_of_nonneg_right hceil hd]

/-- An elementary bound for gaps between integers coprime to `N`. -/
theorem exists_coprime_Ioc_primeFactors {N : ℕ} (hN : 0 < N) (a : ℕ) :
    ∃ p : ℕ, a < p ∧ p ≤ a + 2 * 4 ^ N.primeFactors.card ∧ p.Coprime N := by
  let s := N.primeFactors
  let b := a + 2 * 4 ^ s.card
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hlt : #(sift s a) < #(sift s b) := by
    obtain ⟨-, -, hd⟩ := siftDensity_bounds hs
    have h := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 2 * 2 ^ s.card by positivity)
    have hb : (b : ℝ) = a + 2 * 2 ^ s.card * 2 ^ s.card := by
      dsimp only [b]
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
    have hlo := (card_sift_bounds hs b).1
    rw [hb] at hlo
    have : (#(sift s a) : ℝ) < #(sift s b) := by
      linarith [(card_sift_bounds hs a).2]
    exact_mod_cast this
  obtain ⟨p, hp, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hp, hfree⟩ := mem_filter.mp hp
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp hp
  refine ⟨p, lt_of_not_ge fun h ↦ ha (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, h⟩, hfree⟩), hle, ?_⟩
  by_contra h
  obtain ⟨q, hq, hqp, hqN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hfree q (Nat.mem_primeFactors.mpr ⟨hq, hqN, hN.ne'⟩) hqp

/-- For each fixed base, the power indexed by the number of distinct prime
divisors is at most linear in the modulus. Primes at least the base pay for
their own factor. -/
private lemma pow_card_primeFactors_le {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    b ^ N.primeFactors.card ≤ b ^ b * N := by
  have hsub : N.primeFactors.filter (· < b) ⊆ range b :=
    fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  calc
    b ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, b := by simp
    _ ≤ ∏ p ∈ N.primeFactors, (if p < b then b else 1) * p := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      split
      · exact Nat.le_mul_of_pos_right b (Nat.prime_of_mem_primeFactors hp).pos
      · rw [one_mul]; omega
    _ ≤ b ^ b * N := by
      rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hb hcard)
        (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

/-- Uniform subpolynomial gaps. For every fixed exponent `r` there is a
constant `C` such that one of the next `g` integers after any `a` is coprime
to `N`, with `g^r ≤ C N`. -/
theorem exists_coprime_pow_sub_le (r : ℕ) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ a : ℕ,
      ∃ g : ℕ, 0 < g ∧ (a + g).Coprime N ∧ g ^ r ≤ C * N := by
  refine ⟨2 ^ r * (4 ^ r) ^ (4 ^ r), fun N hN a ↦ ?_⟩
  obtain ⟨p, hp, hle, hc⟩ := exists_coprime_Ioc_primeFactors hN a
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hp.le
  refine ⟨g, by omega, hc, (Nat.pow_le_pow_left (Nat.le_of_add_le_add_left hle) r).trans ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm _ r, pow_mul, mul_assoc]
  exact Nat.mul_le_mul_left _ (pow_card_primeFactors_le (by positivity) hN)

end Nat
