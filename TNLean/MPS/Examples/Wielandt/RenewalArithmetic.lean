/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.RenewalIndex
import Mathlib.Data.Nat.ModEq

/-!
# Sharp upper bounds for arbitrary return profiles

For any return length `R` the conductor is at most `(R-1)(D-1)`.
Apply the classical residue argument for the Frobenius problem to
a factorization of the largest gap plus `R`. Two partial sums which
agree modulo `R` would allow us to fill the gap. This also proves
that the maximal indices for the two-letter renewal tensors require
exactly the two largest possible return lengths.

Project application to arXiv:1903.09439, `FinalversionOP.tex`,
lines 925–929 and 944–948.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

variable {s : Set ℕ} {m R : ℕ}

private lemma split_sum (hm : m ∈ AddSubmonoid.closure s) :
    m = 0 ∨ ∃ x ∈ AddSubmonoid.closure s, ∃ r ∈ s, 0 < r ∧ m = x + r := by
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact Or.inl rfl
  | mem r hr =>
    rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl h
    exact Or.inr ⟨0, zero_mem _, r, hr, h, (zero_add r).symm⟩
  | add x y hx _ ix ih =>
    rcases ih with rfl | ⟨t, ht, r, hr, hp, rfl⟩
    · simpa using ix
    exact Or.inr ⟨x + t, add_mem hx ht, r, hr, hp, (add_assoc _ _ _).symm⟩

omit [NeZero D] in
private lemma partial_sums (hs : ∀ r ∈ s, r ≤ D) (hm : m ∈ AddSubmonoid.closure s) :
    ∃ T : Finset ℕ, m + D ≤ T.card * D ∧
      ∀ x ∈ T, x ≤ m ∧ x ∈ AddSubmonoid.closure s ∧ m - x ∈ AddSubmonoid.closure s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases split_sum hm with rfl | ⟨x, hx, r, hr, hp, he⟩
    · exact ⟨{0}, by simp, by simp⟩
    obtain ⟨T, ht, hmem⟩ := ih x (by omega) hx
    have hn : m ∉ T := fun h ↦ by have := (hmem m h).1; omega
    refine ⟨insert m T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hn, Nat.succ_mul]
      have := hs r hr
      omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨le_rfl, hm, by simp⟩
      obtain ⟨hle, h₁, h₂⟩ := hmem y hy
      refine ⟨by omega, h₁, ?_⟩
      rw [show m - y = x - y + r by omega]
      exact add_mem h₂ (AddSubmonoid.subset_closure hr)

omit [NeZero D] in
/-- A generator `R` and a common upper bound `D` suffice for the
conductor bound, even when no pair of generators is coprime. -/
theorem conductor_le (hs : ∀ r ∈ s, r ≤ D) (hg : Nat.setGcd s = 1) (hr : R ∈ s)
    (hp : 0 < R) : conductor s ≤ (D - 1) * (R - 1) := by
  by_cases h1 : 1 ∈ s
  · rw [conductor_eq_zero h1]; exact Nat.zero_le _
  obtain ⟨g, hf⟩ := exists_frobeniusNumber_iff.mpr ⟨hg, h1⟩
  obtain ⟨hgap, hall⟩ := frobeniusNumber_iff.mp hf
  obtain ⟨T, ht, hmem⟩ := partial_sums hs (hall (g + R) (by omega))
  have hneq (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T) (hlt : x < y)
      (he : x % R = y % R) : False := by
    obtain ⟨m, hm⟩ := Nat.ModEq.dvd' (n := R) he
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by rintro rfl; simp at hm; omega)
    rw [Nat.mul_succ] at hm
    obtain ⟨hle, -, hc⟩ := hmem y hy
    have hmul : R * m ∈ AddSubmonoid.closure s := by
      simpa [Nat.mul_comm] using (AddSubmonoid.closure s).nsmul_mem
        (AddSubmonoid.subset_closure hr) m
    apply hgap
    rw [show g = (g + R - y) + x + R * m by omega]
    exact add_mem (add_mem hc (hmem x hx).2.1) hmul
  have hcard : T.card ≤ (Finset.range R).card := by
    apply Finset.card_le_card_of_injOn (fun x ↦ x % R)
      (fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hp))
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (hneq x y hx hy h he).elim
    · exact h
    · exact (hneq y x hy hx h he.symm).elim
  rw [Finset.card_range] at hcard
  have hle := ht.trans (Nat.mul_le_mul_right D hcard)
  have hd : 0 < D := hp.trans_le (hs _ hr)
  rw [Nat.mul_comm R D] at hle
  rw [conductor_eq_succ hf, Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
  omega

/-- Every individual return time gives a bound on the common index.
Only the collective gcd of the return times is required. -/
theorem indices_le_of_return (hn : Kraus.IsNormal (tensor u)) (hr : R ∈ returns u) :
    qIndex (tensor u) = iIndex (tensor u) ∧ iIndex (tensor u) ≤ D + (D - 1) * R := by
  have hc := conductor_le (fun _ h ↦ (return_bounds h).2) (normal_iff.mp hn).2 hr
    (return_bounds hr).1
  rw [Nat.mul_sub, mul_one] at hc
  have hp := (return_bounds hr).1
  have := Nat.le_mul_of_pos_right (D - 1) hp
  rw [(indices_eq hn).1, (indices_eq hn).2]
  omega

/-- Equality in the largest bound is rigid among these tensors. -/
theorem maximal_iff (hD : 2 ≤ D) (hn : Kraus.IsNormal (tensor u)) :
    iIndex (tensor u) = D * (D - 1) + 1 ↔ returns u = {D, D - 1} := by
  obtain ⟨hu, hg⟩ := normal_iff.mp hn
  have hd : D ∈ returns u := ⟨0, hu, by simp⟩
  constructor
  · intro he
    have hle (r : ℕ) (hr : r ∈ returns u) : r = D ∨ r = D - 1 := by
      have hh := (indices_le_of_return hn hr).2
      have := (return_bounds hr).2
      by_contra! h
      have hm := Nat.mul_lt_mul_of_pos_left (show r < D - 1 by omega)
        (show 0 < D - 1 by omega)
      nlinarith [show D - 1 + 1 = D by omega]
    have hp : D - 1 ∈ returns u := by
      by_contra h
      have hh : D ∣ Nat.setGcd (returns u) :=
        Nat.dvd_setGcd_iff.mpr fun r hr ↦ by
          rw [(hle r hr).resolve_right (by rintro rfl; exact h hr)]
      rw [hg, Nat.dvd_one] at hh
      omega
    ext r
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hle r, by rintro (rfl | rfl) <;> assumption⟩
  · intro he
    have hc : D.Coprime (D - 1) := (Nat.coprime_self_sub_right (by omega)).mpr
      (Nat.coprime_one_right _)
    rw [(indices_eq_of_pair hu (by omega) hc he).2.2]
    nlinarith [show D - 1 + 1 = D by omega]

end MPSTensor.Renewal
