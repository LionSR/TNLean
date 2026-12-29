/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a coprime period in a short interval

For an integer \(N>0\) with \(k\) distinct prime factors, every interval of
\(4^k\) consecutive positive integers contains a number coprime to \(N\).
This elementary sieve bound suffices here because \(4^k=N^{o(1)}\).
-/

@[expose] public section

open Finset Filter

namespace MPSTensor.Dicke

variable {N p : ℕ}

private def sift (s : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  {x ∈ Ioc a b | ∀ q ∈ s, ¬q ∣ x}

private lemma sift_insert (a b : ℕ) {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (hp : Nat.Prime p) (hps : p ∉ s) :
    (sift (insert p s) a b).card + (sift s (a / p) (b / p)).card = (sift s a b).card := by
  have ht : sift (insert p s) a b = {x ∈ sift s a b | ¬p ∣ x} := by
    ext x
    simp only [sift, mem_filter, forall_mem_insert]
    tauto
  have he : (sift s (a / p) (b / p)).card = #{x ∈ sift s a b | p ∣ x} := by
    refine card_bij (fun k _ ↦ k * p) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hp.pos h) ?_
    · intro k hk
      simp only [sift, mem_filter, mem_Ioc] at hk ⊢
      refine ⟨⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).mp hk.1.1,
        (Nat.le_div_iff_mul_le hp.pos).mp hk.1.2⟩, ?_⟩, dvd_mul_left _ _⟩
      intro q hq hd
      have hqp := (Nat.coprime_primes (hs q hq) hp).mpr (show q ≠ p by rintro rfl; contradiction)
      exact hk.2 q hq (hqp.dvd_of_dvd_mul_right hd)
    · intro k hk
      simp only [sift, mem_filter, mem_Ioc] at hk
      obtain ⟨j, rfl⟩ := hk.2
      rw [mul_comm] at hk
      refine ⟨j, ?_, mul_comm _ _⟩
      simp only [sift, mem_filter, mem_Ioc]
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr hk.1.1.1,
        (Nat.le_div_iff_mul_le hp.pos).mpr hk.1.1.2⟩,
        fun q hq h ↦ hk.1.2 q hq (dvd_mul_of_dvd_left h _)⟩
  rw [ht, he, add_comm, card_filter_add_card_filter_not]

private lemma rounding (a b : ℕ) (hp : 0 < p) :
    |(((b / p : ℕ) : ℝ) - (a / p : ℕ)) - ((b : ℝ) - a) / p| ≤ 1 := by
  have h (t : ℕ) : ((t / p : ℕ) : ℝ) ≤ (t : ℝ) / p ∧
      (t : ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), add_mul, one_mul]
    exact ⟨by exact_mod_cast Nat.div_mul_le_self t p, by exact_mod_cast (Nat.lt_div_mul_add hp).le⟩
  rw [sub_div, abs_le]
  constructor <;> linarith [h a, h b]

private lemma sieve_error (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 ≤ 2 ^ s.card * ρ ∧
      ∀ a b : ℕ, a ≤ b →
        |((sift s a b).card : ℝ) - (b - (a : ℝ)) * ρ| ≤ 2 ^ s.card - 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_le_one, le_rfl, by simp, fun a b hab ↦ ?_⟩
    simp [sift, Nat.card_Ioc, Nat.cast_sub hab]
  | @insert p s hps ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨ρ, hρ, hρ', hd, he⟩ := ih hs.2
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast hs.1.two_le
    have hu : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    have hh : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by linarith
    have hl : 0 ≤ 1 - 1 / (p : ℝ) := by linarith
    have hm : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    rw [card_insert_of_notMem hps, pow_succ]
    refine ⟨ρ * (1 - 1 / p), mul_nonneg hρ hl,
      (mul_le_of_le_one_right hρ hm).trans hρ', ?_, fun a b hab ↦ ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hd hl]
    have hc : ((sift (insert p s) a b).card : ℝ) + (sift s (a / p) (b / p)).card =
        (sift s a b).card := by exact_mod_cast sift_insert a b hs.2 hs.1 hps
    have hround := mul_le_mul_of_nonneg_right (rounding a b hs.1.pos) hρ
    have he₁ := abs_le.mp (he a b hab)
    have he₂ := abs_le.mp (he (a / p) (b / p) (Nat.div_le_div_right hab))
    rw [← abs_of_nonneg hρ, ← abs_mul] at hround
    rw [abs_of_nonneg hρ] at hround
    rw [abs_le] at hround ⊢
    simp only [div_eq_mul_inv] at hround ⊢
    constructor <;> linarith

/-- An elementary coprime interval bound in terms of the number of distinct
prime divisors. No regularity assumption on the length is needed. -/
theorem exists_coprime_in_interval (hN : 0 < N) (a : ℕ) :
    ∃ p, a < p ∧ p ≤ a + 4 ^ N.primeFactors.card ∧ p.Coprime N := by
  obtain ⟨ρ, _, _, hd, he⟩ := sieve_error N.primeFactors (fun _ ↦ Nat.prime_of_mem_primeFactors)
  let H := 4 ^ N.primeFactors.card
  have hρ : (2 : ℝ) ^ N.primeFactors.card ≤ (H : ℝ) * ρ := by
    have hh : (H : ℝ) = (2 : ℝ) ^ N.primeFactors.card * 2 ^ N.primeFactors.card := by
      dsimp [H]
      rw [← mul_pow]
      norm_num
    rw [hh, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hd
  have hpos : 0 < (sift N.primeFactors a (a + H)).card := by
    have he' := (abs_le.mp (he a (a + H) (Nat.le_add_right _ _))).1
    rw [Nat.cast_add, add_sub_cancel_left] at he'
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero] at he'
    linarith
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  rw [sift, mem_filter, mem_Ioc] at hp
  refine ⟨p, hp.1.1, hp.1.2, ?_⟩
  by_contra h
  obtain ⟨q, hq, hqp, hqN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hp.2 q (hq.mem_primeFactors hqN hN.ne') hqp

/-- The interval length grows more slowly than every positive power.
The proof splits prime divisors at a fixed threshold depending only on the exponent. -/
theorem eventually_coprime_interval_pow_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (4 ^ N.primeFactors.card) ^ k ≤ N := by
  let B := 4 ^ (2 * k)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ B)] with N hN hlarge
  let s := N.primeFactors.filter (fun p ↦ B ≤ p)
  have hs : B ^ s.card ≤ N := by
    calc
      _ = ∏ _p ∈ s, B := (prod_const _).symm
      _ ≤ ∏ p ∈ s, p := prod_le_prod (fun p hp ↦ (mem_filter.mp hp).2)
      _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod_of_subset_of_one_le
        (filter_subset _ _) (fun _ hp _ ↦ Nat.pos_of_mem_primeFactors hp)
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hcard : N.primeFactors.card ≤ B + s.card := by
    have hsub : N.primeFactors ⊆ range B ∪ s := by
      intro p hp
      rcases lt_or_ge p B with h | h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rwa [card_range] at hu
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  calc
    _ = B ^ N.primeFactors.card := by
      dsimp [B]
      rw [← pow_mul, ← pow_mul, ← pow_mul, show N.primeFactors.card * (k * 2) =
        2 * k * N.primeFactors.card by ring]
    _ ≤ B ^ (B + s.card) := Nat.pow_le_pow_right (by dsimp [B]; positivity) hcard
    _ ≤ N ^ 2 := by rw [pow_add, sq]; exact Nat.mul_le_mul hlarge hs

end MPSTensor.Dicke
