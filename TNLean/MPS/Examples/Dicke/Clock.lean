/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePeriodic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand

/-!
# A periodic clock for a single excitation

On a zero the clock advances by one, wrapping the last \(p\) states into a cycle.
A one is allowed only at state \(T-1\) and resets the clock to zero. Thus every
closed path spelling a word of weight \(k\) has length \(N=kT+jp\) for \(j\ge0\).
Choosing \(T\equiv N\bmod p\), with \(p\) coprime to \(N\), forces \(k\equiv1\bmod p\).
If \(N<(p+1)T\) only \(k=1\) survives. Each such word has exactly one closed path.

The tensor entries are zeros and ones. The argument works over the full ring, including
composite lengths, without padding the physical system.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

variable {D N p : ℕ}

/-- A binary word without excitations gives the pure vacuum power. -/
theorem evalWord_eq_pow_of_count_one_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : MPTensor (Fin 2) ι) (w : List (Fin 2)) (hw : w.count 1 = 0) :
    Kraus.evalWord A w = A 0 ^ w.length := by
  have he : w = List.replicate w.length 0 := by
    apply List.eq_replicate_of_mem
    intro a ha
    match a with
    | 0 => rfl
    | 1 => exact (List.count_eq_zero.mp hw ha).elim
  exact (congrArg (Kraus.evalWord A) he).trans (Kraus.evalWord_replicate ..)

/-- A deterministic clock with a cycle on its last few states.
A physical one resets the clock at the marked state on the cycle. -/
structure WClock (D : ℕ) where
  period : ℕ
  mark : Fin D
  one_lt : 1 < period
  le_dim : period ≤ D
  on_cycle : D - period ≤ mark.val

namespace WClock

variable (c : WClock D)

/-- The minimum number of sites between successive resets, counting one endpoint. -/
def gap : ℕ := c.mark.val + 1

/-- The state reached immediately after a reset. -/
def start : Fin D := ⟨0, Nat.zero_lt_of_lt c.mark.isLt⟩

/-- The transition on a physical zero. -/
def next (i : Fin D) : Fin D :=
  if h : i.val + 1 < D then ⟨i.val + 1, h⟩ else
    ⟨D - c.period, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by have := c.one_lt; omega)⟩

/-- The unweighted adjacency matrices of the two transitions. -/
def tensor : MPSTensor 2 D :=
  fun a ↦ if a = 0 then fun i j ↦ if c.next i = j then 1 else 0
    else Matrix.single c.mark c.start 1

/-- The clock is a pair of zero-one matrices, without cancellation or phases. -/
theorem tensor_eq_zero_or_one (a : Fin 2) (i j : Fin D) :
    c.tensor a i j = 0 ∨ c.tensor a i j = 1 := by
  match a with
  | 0 => by_cases h : c.next i = j <;> simp [tensor, h]
  | 1 => by_cases h : c.mark = i ∧ c.start = j <;> simp [tensor, h]

private lemma next_bound (i : Fin D) :
    (c.next i).val ≤ i.val + 1 ∧ (c.next i).val ≡ i.val + 1 [MOD c.period] := by
  unfold next
  split
  · exact ⟨le_rfl, .refl _⟩
  · change D - c.period ≤ _ ∧ D - c.period ≡ _ [MOD c.period]
    have he : i.val + 1 = D := by omega
    rw [he, Nat.modEq_iff_dvd' (Nat.sub_le _ _), Nat.sub_sub_self c.le_dim]
    exact ⟨Nat.sub_le _ _, dvd_refl _⟩

private lemma step {i j : Fin D} {a : Fin 2} (h : c.tensor a i j ≠ 0) :
    j.val + [a].count 1 * c.gap ≤ i.val + 1 ∧
    j.val + [a].count 1 * c.gap ≡ i.val + 1 [MOD c.period] := by
  match a with
  | 0 =>
    have he : c.next i = j := by
      by_contra hn
      simp [tensor, hn] at h
    subst j
    simpa using c.next_bound i
  | 1 =>
    have he : c.mark = i ∧ c.start = j := by
      by_contra hn
      simp [tensor, hn] at h
    obtain ⟨rfl, rfl⟩ := he
    simp [start, gap, Nat.ModEq]

private lemma path {i j : Fin D} {w : List (Fin 2)} (h : Kraus.evalWord c.tensor w i j ≠ 0) :
    j.val + w.count 1 * c.gap ≤ i.val + w.length ∧
    j.val + w.count 1 * c.gap ≡ i.val + w.length [MOD c.period] := by
  induction w generalizing i with
  | nil =>
    have he : i = j := by
      by_contra hn
      simp [hn] at h
    simp [he, Nat.ModEq]
  | cons a w ih =>
    rw [Kraus.evalWord_cons, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hs, hs'⟩ := c.step (left_ne_zero_of_mul hk)
    obtain ⟨hw, hw'⟩ := ih (right_ne_zero_of_mul hk)
    rw [show a :: w = [a] ++ w from rfl, List.count_append, List.length_append,
      List.length_singleton, add_mul]
    constructor
    · omega
    · rw [add_comm (_ * _) (_ * _), ← add_assoc, ← add_assoc]
      exact (hw'.add_right _).trans (by
        rw [add_right_comm]
        exact hs'.add_right _)

private lemma reach (n : ℕ) :
    (c.next^[n] c.start).val ≡ n [MOD c.period] ∧
    min n (D - c.period) ≤ (c.next^[n] c.start).val := by
  induction n with
  | zero => simp [start, Nat.ModEq]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(c.next_bound _).2.trans (ih.1.add_right 1), ?_⟩
    generalize c.next^[n] c.start = i at *
    unfold next
    split <;> dsimp <;> omega

private lemma pow_zero (n : ℕ) (i j : Fin D) :
    (c.tensor 0 ^ n) i j = if c.next^[n] i = j then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp_all
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply]
    simp only [tensor, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ] at *
    exact ih _


private lemma hit {n : ℕ} (hmin : c.gap ≤ n + 1)
    (hmod : c.gap ≡ n + 1 [MOD c.period]) : (c.tensor 0 ^ n) c.start c.mark = 1 := by
  rw [c.pow_zero, ite_eq_left]
  apply Fin.ext
  obtain ⟨he, hl⟩ := c.reach n
  unfold gap at hmin hmod
  have hm := he.trans (Nat.ModEq.add_right_cancel (.refl 1) hmod).symm
  have := c.on_cycle
  exact le_antisymm (hm.le_of_lt_add (by omega)) (hm.symm.le_of_lt_add (by omega))

private lemma single (w : List (Fin 2)) (hw : w.count 1 = 1) (hmin : c.gap ≤ w.length)
    (hmod : c.gap ≡ w.length [MOD c.period]) : (Kraus.evalWord c.tensor w).trace = 1 := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < w.count 1 by omega))
  rw [List.count_append, List.count_cons_self] at hw
  have hlen : (u ++ 1 :: v).length = v.length + u.length + 1 := by simp; omega
  rw [hlen] at hmin hmod
  rw [Kraus.evalWord_append, Kraus.evalWord_cons, Matrix.trace_mul_comm,
    evalWord_eq_pow_of_count_one_eq_zero _ u (by omega),
    evalWord_eq_pow_of_count_one_eq_zero _ v (by omega), mul_assoc, ← pow_add,
    show c.tensor 1 = Matrix.single c.mark c.start 1 by simp [tensor],
    Matrix.trace_single_mul, one_smul]
  exact c.hit hmin hmod

private lemma weight {w : List (Fin 2)} (h : (Kraus.evalWord c.tensor w).trace ≠ 0)
    (hmod : c.gap ≡ w.length [MOD c.period]) (hcop : c.period.Coprime w.length)
    (hmax : w.length < (c.period + 1) * c.gap) : w.count 1 = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hle, hm⟩ := c.path (i := i) (j := i) (w := w) hi
  have hk : w.count 1 ≡ 1 [MOD c.period] := by
    apply Nat.ModEq.cancel_right_of_coprime hcop
    rw [one_mul]
    exact (hmod.symm.mul_left _).trans (Nat.ModEq.add_left_cancel (.refl _) hm)
  have hlt : w.count 1 < c.period + 1 :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_of_add_le_add_left hle) hmax)
  exact le_antisymm (hk.le_of_lt_add (by omega)) (hk.symm.le_of_lt_add (by have := c.one_lt; omega))

/-- The gap and the period certify every amplitude of the periodic W state. -/
theorem isPeriodicWState (hmin : c.gap ≤ N) (hmod : c.gap ≡ N [MOD c.period])
    (hcop : c.period.Coprime N) (hmax : N < (c.period + 1) * c.gap) :
    IsPeriodicWState c.tensor N := by
  intro σ
  rw [mpv_eq, coeff_eq, wIndicator_apply]
  rw [← show (List.ofFn σ).length = N from List.length_ofFn] at hmin hmod hcop hmax
  split_ifs with h
  · exact c.single _ h hmin hmod
  · by_contra hn
    exact h (c.weight hn hmod hcop hmax)

/-- A clock of dimension \(\max(p,T)\) with period \(p\) and gap \(T\). -/
def ofGap {T : ℕ} (hp : 1 < p) (hT : 0 < T) : WClock (max p T) where
  period := p
  mark := ⟨T - 1, by omega⟩
  one_lt := hp
  le_dim := le_max_left _ _
  on_cycle := by dsimp; omega

/-- An explicit sufficient condition at a prescribed bond dimension. -/
theorem isPeriodicWState_ofGap {T : ℕ} (hp : 1 < p) (hT : 0 < T)
    (hmin : T ≤ N) (hmod : T ≡ N [MOD p]) (hcop : p.Coprime N) (hmax : N < (p + 1) * T) :
    IsPeriodicWState (ofGap hp hT).tensor N := by
  have he : (ofGap hp hT).gap = T := Nat.sub_add_cancel hT
  apply isPeriodicWState
  · exact he.le.trans hmin
  · rw [he]; exact hmod
  · exact hcop
  · rw [he]; exact hmax

/-- A period larger than \(\sqrt N\) needs at most \(p+(N\bmod p)\) states. -/
theorem exists_of_coprime (hN : 0 < N) (hp : N.sqrt < p) (hcop : p.Coprime N) :
    ∃ D ≤ p + N % p, ∃ c : WClock D, IsPeriodicWState c.tensor N := by
  have hp' := Nat.sqrt_pos.mpr hN
  by_cases h : p ≤ N
  · have hT : 0 < p + N % p := by omega
    refine ⟨max p (p + N % p), by omega, ofGap (by omega) hT,
      isPeriodicWState_ofGap _ _ ?_ (Nat.modulus_add_modEq_iff.mpr (Nat.mod_modEq N p)) hcop ?_⟩
    · have hx : p ≤ p * (N / p) := Nat.le_mul_of_pos_right p (Nat.div_pos h (by omega))
      have := Nat.mod_add_div N p
      omega
    · exact (Nat.sqrt_lt.mp hp).trans_le (Nat.mul_le_mul (by omega) (by omega))
  · exact ⟨max p N, by omega, ofGap (by omega) hN, isPeriodicWState_ofGap _ _ le_rfl
      (.refl _) hcop (by
        rw [Nat.succ_mul]
        exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) hN))⟩

end WClock

private lemma exists_coprime_period (hN : 0 < N) :
    ∃ p, N.sqrt < p ∧ p ≤ 3 * N.sqrt ∧ p.Coprime N := by
  have hm := Nat.sqrt_pos.mpr hN
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul N.sqrt hm.ne'
  by_cases hd : p ∣ N
  · obtain ⟨q, hq⟩ := hd
    have hqp : q ≤ N.sqrt := by
      by_contra! hgt
      exact (Nat.lt_succ_sqrt N).not_ge ((Nat.mul_le_mul hl hgt).trans_eq hq.symm)
    have hpq : p.Coprime q := hp.coprime_iff_not_dvd.mpr <|
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mul_pos_left (hq ▸ hN)) (by omega)
    refine ⟨p + q, by omega, by omega, ?_⟩
    rw [hq]
    exact (Nat.coprime_self_add_left.mpr hpq.symm).mul_right (Nat.coprime_add_self_left.mpr hpq)
  · exact ⟨p, hl, by omega, hp.coprime_iff_not_dvd.mpr hd⟩

/-- Every positive ring length admits an exact periodic W representation of
bond dimension less than \(6\lfloor\sqrt N\rfloor\), using only zeros and ones. -/
theorem exists_isPeriodicWState_lt_six_mul_sqrt (hN : 0 < N) :
    ∃ D < 6 * N.sqrt, ∃ c : WClock D, IsPeriodicWState c.tensor N := by
  obtain ⟨p, hl, hu, hcop⟩ := exists_coprime_period hN
  obtain ⟨D, hd, c, h⟩ := WClock.exists_of_coprime hN hl hcop
  have := Nat.mod_lt N (show 0 < p by omega)
  exact ⟨D, by omega, c, h⟩

end MPSTensor
