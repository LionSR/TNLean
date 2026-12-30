/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateQuadraticBound
public import TNLean.MPS.Examples.Dicke.Minimum
public import Mathlib.Data.Nat.Sqrt
import QICLean.Kraus.Blocking
import Mathlib.NumberTheory.Bertrand

/-!
# A periodic W state with bond dimension of order the square root of the length

The vacuum letter advances along a path of length `t` into a cycle of length `p`.
The excitation returns from the site reached after `N - 1` vacuum steps to the start.
For a closed walk of length `N` with `k` returns, `k N ≡ N` modulo `p` and
`k (t + 1) ≤ N`. Choosing `p` coprime to `N` and `N < (p + 1) (t + 1)` forces `k = 1`.

The construction answers the scaling question for translation-invariant periodic
representations in arXiv:2011.12127, Appendix A, line 2362, together with the lower
bound in `WStateQuadraticBound`.
-/

@[expose] public section

open MPTensor Kraus Matrix

namespace MPSTensor

variable {p t N : ℕ}

namespace PeriodicW

/-- The vacuum transition follows the path, wrapping back to its last site after one cycle. -/
def vacuumStep (hp : 1 < p) (x : Fin (p + t)) : Fin (p + t) :=
  if h : x.val + 1 < p + t then ⟨x.val + 1, h⟩ else ⟨t, by omega⟩

/-- The virtual label after `n` vacuum letters starting from label zero. -/
def vacuumSite (hp : 1 < p) (t : ℕ) : ℕ → Fin (p + t)
  | 0 => ⟨0, by omega⟩
  | n + 1 => vacuumStep hp (vacuumSite hp t n)

end PeriodicW

open PeriodicW

/-- The two zero-one matrices of a periodic W state. The virtual labels
`0, …, p + t - 1` follow the path `0 → … → t` and the cycle
`t → … → p + t - 1 → t` on a vacuum letter. An excitation returns to `0`
from the label reached after `N - 1` vacuum letters. -/
def periodicWTensor (N p t : ℕ) (hp : 1 < p) : MPSTensor 2 (p + t) :=
  fun i ↦ if i = 0 then Matrix.of fun x y ↦ if vacuumStep hp x = y then 1 else 0
    else single (vacuumSite hp t (N - 1)) (vacuumSite hp t 0) 1

private lemma vacuumStep_spec (hp : 1 < p) (x : Fin (p + t)) :
    x.val + 1 ≡ (vacuumStep hp x).val [MOD p] ∧
    min (vacuumStep hp x).val t = min (x.val + 1) t := by
  unfold vacuumStep
  split
  · exact ⟨.rfl, rfl⟩
  · dsimp
    rw [show x.val + 1 = p + t by omega]
    exact ⟨Nat.add_modEq_left, by omega⟩

private lemma vacuumSite_spec (hp : 1 < p) (t n : ℕ) :
    n ≡ (vacuumSite hp t n).val [MOD p] ∧
    min (vacuumSite hp t n).val t = min n t := by
  induction n with
  | zero => exact ⟨.rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hmod, hmin⟩ := vacuumStep_spec hp (vacuumSite hp t n)
    rw [vacuumSite]
    exact ⟨(ih.1.add_right 1).trans hmod, by omega⟩

private lemma periodicWTensor_step (hp : 1 < p) (hN : 0 < N) (a : Fin 2)
    (x y : Fin (p + t)) (h : periodicWTensor N p t hp a x y ≠ 0) :
    x.val + 1 ≡ y.val + (if a = 1 then N else 0) [MOD p] ∧
    y.val + (if a = 1 then (vacuumSite hp t (N - 1)).val + 1 else 0) ≤ x.val + 1 := by
  fin_cases a
  · simp [periodicWTensor] at h
    subst y
    have hle : (vacuumStep hp x).val ≤ x.val + 1 := by
      unfold vacuumStep
      split <;> dsimp <;> omega
    simpa using And.intro (vacuumStep_spec hp x).1 hle
  · obtain ⟨rfl, rfl⟩ : vacuumSite hp t (N - 1) = x ∧ vacuumSite hp t 0 = y := by
      simpa [periodicWTensor, single_apply] using h
    have he := (vacuumSite_spec hp t (N - 1)).1.symm.add_right 1
    rw [Nat.sub_add_cancel hN] at he
    simpa [vacuumSite] using he

private lemma periodicWTensor_walk (hp : 1 < p) (hN : 0 < N) (w : List (Fin 2))
    (x y : Fin (p + t)) (h : evalWord (periodicWTensor N p t hp) w x y ≠ 0) :
    x.val + w.length ≡ y.val + w.count 1 * N [MOD p] ∧
    y.val + w.count 1 * ((vacuumSite hp t (N - 1)).val + 1) ≤ x.val + w.length := by
  induction w generalizing x with
  | nil =>
    simp [Matrix.one_apply] at h
    subst y
    simp [Nat.ModEq.refl]
  | cons a w ih =>
    rw [evalWord_cons, Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨ha, ha'⟩ := periodicWTensor_step hp hN a x z h₁
    obtain ⟨hw, hw'⟩ := ih z h₂
    have hmod := Nat.ModEq.add_left_cancel' z.val
      (a := x.val + w.length + 1) (b := y.val + w.count 1 * N + (if a = 1 then N else 0))
      (by convert ha.add hw using 1 <;> omega)
    fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, List.length_cons, zero_ne_one, ↓reduceIte,
        ne_eq, not_false_eq_true, List.count_cons_of_ne, List.count_cons_self,
        Nat.add_mul, one_mul, add_zero] at ha' hmod ⊢
    · exact ⟨hmod, by omega⟩
    · exact ⟨by convert hmod using 1; omega, by omega⟩

private lemma periodicWTensor_count (hp : 1 < p) (hN : 0 < N) (hc : Nat.Coprime p N)
    (hsize : N < (p + 1) * ((vacuumSite hp t (N - 1)).val + 1))
    (w : List (Fin 2)) (hw : w.length = N)
    (h : trace (evalWord (periodicWTensor N p t hp) w) ≠ 0) : w.count 1 = 1 := by
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hmod, hlen⟩ := periodicWTensor_walk hp hN w x x hx
  rw [hw] at hmod hlen
  have hkn : 1 * N ≡ w.count 1 * N [MOD p] := by
    rw [one_mul]
    exact Nat.ModEq.add_left_cancel' _ hmod
  have hk := hkn.cancel_right_of_coprime hc
  have hle := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_of_add_le_add_left hlen) hsize)
  by_cases he : w.count 1 = p
  · rw [he] at hk
    change 1 % p = p % p at hk
    rw [Nat.mod_eq_of_lt hp, Nat.mod_self] at hk
    contradiction
  exact (hk.eq_of_lt_of_lt hp (by omega)).symm

private lemma vacuum_pow (hp : 1 < p) (t n N : ℕ) (y : Fin (p + t)) :
    (periodicWTensor N p t hp 0 ^ n) (vacuumSite hp t 0) y =
      if vacuumSite hp t n = y then 1 else 0 := by
  induction n generalizing y with
  | zero => rw [pow_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [periodicWTensor, vacuumSite]
    rfl

private lemma trace_eq_single_excitation {D : ℕ} (A : MPSTensor 2 D) (w : List (Fin 2))
    (hw : w.count 1 = 1) :
    trace (evalWord A w) = trace (A 1 * A 0 ^ (w.length - 1)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < w.count 1))
  have he : t ++ s = List.replicate (t ++ s).length 0 := by
    have hn : (1 : Fin 2) ∉ t ++ s := by
      rw [← List.count_eq_zero, List.count_append]
      rw [List.count_append, List.count_cons_self] at hw
      omega
    apply List.eq_replicate_length.mpr
    intro b hb
    fin_cases b
    · rfl
    · exact (hn hb).elim
  rw [evalWord_append, trace_mul_comm, evalWord_cons, mul_assoc, ← evalWord_append]
  conv_lhs => rw [he, evalWord_replicate]
  rw [List.length_append, List.length_append, List.length_cons,
    show t.length + s.length = s.length + (t.length + 1) - 1 by omega]

/-- The shortest possible length between resets is one more than the index
of the reset site. It suffices that `p+1` such intervals do not fit in the ring. -/
theorem isPeriodicWState_periodicWTensor_of_site (hp : 1 < p) (hN : 0 < N)
    (hc : Nat.Coprime p N) (hsize : N < (p + 1) * ((vacuumSite hp t (N - 1)).val + 1)) :
    IsPeriodicWState (periodicWTensor N p t hp) N := by
  intro σ
  rw [mpv_eq, coeff_eq, wIndicator_apply]
  split_ifs with hw
  · rw [trace_eq_single_excitation _ _ hw, List.length_ofFn]
    have h1 : periodicWTensor N p t hp 1 =
        single (vacuumSite hp t (N - 1)) (vacuumSite hp t 0) 1 := by simp [periodicWTensor]
    rw [h1, trace_single_mul, one_smul, vacuum_pow, ite_eq_left rfl]
  · by_contra h
    exact hw (periodicWTensor_count hp hN hc hsize (List.ofFn σ) List.length_ofFn h)

/-- A path of length `t` followed by a coprime cycle of length `p` gives an exact periodic
representation when `t < N < (p + 1) (t + 1)`. -/
theorem isPeriodicWState_periodicWTensor (hp : 1 < p) (ht : t < N)
    (hc : Nat.Coprime p N) (hsize : N < (p + 1) * (t + 1)) :
    IsPeriodicWState (periodicWTensor N p t hp) N := by
  have hmin := (vacuumSite_spec hp t (N - 1)).2
  refine isPeriodicWState_periodicWTensor_of_site hp (by omega) hc (hsize.trans_le ?_)
  exact Nat.mul_le_mul_left _ (by omega)

/-- When `N ≡ t` modulo `p`, every reset costs at least `p + t` steps,
including a full traversal of the cycle. -/
theorem isPeriodicWState_periodicWTensor_of_modEq (hp : 1 < p) (ht : t < N)
    (hc : Nat.Coprime p N) (hm : N ≡ t [MOD p]) (hsize : N < (p + 1) * (p + t)) :
    IsPeriodicWState (periodicWTensor N p t hp) N := by
  obtain ⟨hmod, hmin⟩ := vacuumSite_spec hp t (N - 1)
  let b := (vacuumSite hp t (N - 1)).val
  have hbt : t ≤ b := by unfold b; omega
  have he : b + 1 ≡ t [MOD p] := by
    have he' := hmod.symm.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at he'
    exact he'.trans hm
  have hd : p ∣ b + 1 - t := (Nat.modEq_iff_dvd' (by omega : t ≤ b + 1)).mp he.symm
  have hle := Nat.le_of_dvd (show 0 < b + 1 - t by omega) hd
  refine isPeriodicWState_periodicWTensor_of_site hp (by omega) hc (hsize.trans_le ?_)
  exact Nat.mul_le_mul_left _ (by unfold b at *; omega)

/-- Every modulus coprime to the length gives an explicit bond dimension. -/
theorem isPeriodicWState_periodicWTensor_div (hN : 0 < N) (hp : 1 < p)
    (hc : Nat.Coprime p N) : IsPeriodicWState (periodicWTensor N p (N / (p + 1)) hp) N :=
  isPeriodicWState_periodicWTensor hp (Nat.div_lt_self hN (by omega)) hc
    (Nat.lt_mul_div_succ N (by omega))

/-- Pick a prime `p` between `s` and `2s`. When `p ∣ N`, replace it by `p + N/p`,
which is coprime to both factors of `N`. -/
private lemma exists_coprime_add_div_le {s : ℕ} (hN : 0 < N) (hs : N ≤ s ^ 2) :
    ∃ p : ℕ, 1 < p ∧ p.Coprime N ∧ p + N / (p + 1) ≤ 3 * s := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hs; omega
  obtain ⟨p, hp, hsp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul s hs0.ne'
  by_cases hd : p ∣ N
  · obtain ⟨q, rfl⟩ := hd
    have hq : q < s := by
      by_contra! h
      nlinarith
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ q from fun h ↦ (hq.trans hsp).not_ge (Nat.le_of_dvd (by nlinarith) h))
    refine ⟨p + q, by omega, (Nat.coprime_self_add_left.mpr hc.symm).mul_right
      (Nat.coprime_add_self_left.mpr hc), ?_⟩
    have hsum : 2 * (p + q) ≤ 5 * s := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      nlinarith
    have ht : 2 * (p * q / (p + q + 1)) ≤ s := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p + q + 1 by omega)
      nlinarith [Nat.div_mul_le_self (p * q) (p + q + 1)]
    omega
  · refine ⟨p, hp.one_lt, hp.coprime_iff_not_dvd.mpr hd, ?_⟩
    have ht : N / (p + 1) ≤ s := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
      nlinarith [Nat.div_mul_le_self N (p + 1)]
    omega

/-- **Upper bound for every length.** For any integer `s` with `N ≤ s²`, the `N`-site W
state has a periodic representation of bond dimension at most `3s`. -/
theorem exists_isPeriodicWState_le_three_mul {s : ℕ} (hN : 0 < N) (hs : N ≤ s ^ 2) :
    ∃ D ≤ 3 * s, ∃ A : MPSTensor 2 D, IsPeriodicWState A N := by
  obtain ⟨p, hp, hc, hd⟩ := exists_coprime_add_div_le hN hs
  exact ⟨_, hd, _, isPeriodicWState_periodicWTensor_div hN hp hc⟩

/-- The ceiling formula gives a factor of three for every positive length. -/
theorem periodicWBond_le_three_mul_ceil (hN : 0 < N) :
    periodicWBond N ≤ 3 * ((N - 1).sqrt + 1) := by
  have hs : N ≤ ((N - 1).sqrt + 1) ^ 2 := by
    simpa [Nat.sub_add_cancel hN] using Nat.succ_le_succ_sqrt' (N - 1)
  obtain ⟨D, hd, A, hA⟩ := exists_isPeriodicWState_le_three_mul hN hs
  exact (periodicWBond_le hA).trans hd

end MPSTensor
