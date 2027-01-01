/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderTransfer
import TNLean.Algebra.TracePowers
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness

/-!
# Vanishing momentum on unique periodic ground lines

A finite-order shift restricted to a line is a phase. The transfer matrix for a
block of width `n` has all its positive traces of powers of modulus one. Consequently
the phase at width `k * n` is the `k`th power of the phase at width `n`. Comparing
the two blockings of `n * (n + 1)` forces the phase to be one.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

/-- Apply power-sum rigidity to the nonzero eigenvalues with algebraic multiplicity. -/
theorem trace_pow_of_unit_traces {X : Type*} [Fintype X] [DecidableEq X] (D : Matrix X X ℂ)
    (h : ∀ k : ℕ, 0 < k → ‖trace (D ^ k)‖ = 1) {k : ℕ} (hk : 0 < k) :
    trace (D ^ k) = trace D ^ k := by
  classical
  let s := D.charpoly.roots.filter (· ≠ 0)
  let μ := s.toList.get
  have hμ (i) : μ i ≠ 0 := by
    have hi : μ i ∈ s := Multiset.mem_toList.mp (List.get_mem _ i)
    exact (Multiset.mem_filter.mp hi).2
  have he (l : ℕ) (hl : 0 < l) : trace (D ^ l) = ∑ i, μ i ^ l := by
    have hs : univ.val.map μ = s := by
      rw [Fin.univ_val_map, show μ = s.toList.get from rfl, List.ofFn_get, Multiset.coe_toList]
    rw [trace_pow_eq_sum_filter_roots_charpoly D hl]
    change (s.map (· ^ l)).sum = _
    conv_lhs => rw [← hs, Multiset.map_map]
    rfl
  obtain ⟨-, z, -, hz⟩ := Complex.exists_norm_eq_one_sum_pow_eq_pow μ hμ
    (fun l hl ↦ by rw [← he l hl, h l hl])
  have h1 := (he 1 one_pos).trans (hz 1)
  rw [pow_one, pow_one] at h1
  rw [he k hk, hz k, h1]

variable {n r B : ℕ} [NeZero n] {Y α ι : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ}

omit [NeZero n] [Fintype Y] [DecidableEq Y] in
theorem shift_pow (k : ℕ) : shift (1 : ZMod n) Y ^ k = shift (k : ZMod n) Y := by
  induction k with
  | zero =>
    ext1 ⟨x, y⟩
    rw [pow_zero, Nat.cast_zero]
    exact Prod.ext (zero_add x).symm rfl
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    ext1 ⟨x, y⟩
    exact Prod.ext (add_assoc (k : ZMod n) 1 x).symm rfl

theorem shift_mul_joint {hr : r ≤ n} (h : Compatible (ringTests hr P))
    (h1 : (joint (ringTests hr P)).rank = 1) (k : ℕ) :
    sitePermOp (shift (k : ZMod n) Y) * joint (ringTests hr P) =
      character hr P ^ k • joint (ringTests hr P) := by
  let T := sitePermOp (α := α) (shift (1 : ZMod n) Y)
  let J := joint (ringTests hr P)
  have he : T * J * Tᴴ = J := by
    rw [show T = sitePermOp _ from rfl, sitePermOp_mul_mul_conjTranspose,
      ← placeAlong_equiv]
    exact shift_joint h _
  have hu : Tᴴ * T = 1 := (sitePermOp_mem_unitary _).1
  have hc : T * J = J * T := by
    conv_rhs => lhs; rw [← he]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have ht : T * J = character hr P • J := by
    exact (show T * J = J * T * J by
      rw [← hc, Matrix.mul_assoc, h.isStarProjection.isIdempotentElem.eq]).trans
      (sandwich_of_rank_one h1 T)
  rw [← shift_pow, ← sitePermOp_pow]
  change T ^ k * J = character hr P ^ k • J
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ht, smul_smul, pow_succ]

theorem character_pow {hr : r ≤ n} (h : Compatible (ringTests hr P))
    (h1 : (joint (ringTests hr P)).rank = 1) :
    character hr P ^ n = 1 := by
  have he : shift (n : ZMod n) Y = 1 := by
    rw [ZMod.natCast_self, ← Nat.cast_zero (R := ZMod n), ← shift_pow, pow_zero]
  have hne : joint (ringTests hr P) ≠ 0 := fun hz ↦ by simp [hz] at h1
  apply smul_left_injective ℂ hne
  change character hr P ^ n • joint (ringTests hr P) = (1 : ℂ) • joint (ringTests hr P)
  rw [← shift_mul_joint h h1, he, sitePermOp_one, Matrix.one_mul, one_smul]


private theorem character_congr {m : ℕ} [NeZero m] {hr : r ≤ n} {hs : r ≤ m} (he : n = m) :
    character hr P = character hs P := by subst m; rfl

variable (hb : 2 * r ≤ B)
    (hc : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      Compatible (ringTests ((Nat.le_mul_of_pos_left r (Nat.succ_pos 1)).trans (hb.trans hm)) P))
    (hu : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      (joint (ringTests ((Nat.le_mul_of_pos_left r (Nat.succ_pos 1)).trans (hb.trans hm))
        P)).rank = 1)
include hb hc hu

/-- At every multiple of one period the phase is a power of its phase. -/
theorem character_mul (hn : B ≤ n) (hn' : 2 ≤ n) (k : ℕ) [NeZero k] :
    character (show r ≤ k * n by
      exact (show r ≤ n by omega).trans (Nat.le_mul_of_pos_left n (NeZero.pos k))) P =
      character (show r ≤ n by omega) P ^ k := by
  have hkn (l : ℕ) [NeZero l] : B ≤ l * n :=
    hn.trans (Nat.le_mul_of_pos_left n (NeZero.pos l))
  let D := shiftTransfer (show r ≤ n by omega) P
  have he (l : ℕ) [NeZero l] : character (show r ≤ l * n by have := hkn l; omega) P =
      trace (D ^ l) :=
    character_eq_trace_pow _ (by omega) hn' (hc _ (hkn l))
  have hmod (l : ℕ) (hl : 0 < l) : ‖trace (D ^ l)‖ = 1 := by
    let _ : NeZero l := ⟨hl.ne'⟩
    rw [← he]
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (l * n))).mp
    rw [← norm_pow, character_pow (hc _ (hkn l)) (hu _ (hkn l)), norm_one, one_pow]
  have h1 : character (show r ≤ n by omega) P = trace D := by
    rw [← pow_one D, ← he]
    exact character_congr (one_mul n).symm
  rw [he, h1, trace_pow_of_unit_traces D hmod (NeZero.pos k)]

/-- Consecutive widths force the translation character to be trivial. -/
theorem character_eq_one (hn : B ≤ n) (hn' : 2 ≤ n) :
    character (show r ≤ n by omega) P = 1 := by
  have he := (character_mul hb hc hu hn hn' (n + 1)).symm.trans
    ((character_congr (mul_comm (n + 1) n)).trans
      (character_mul hb hc hu (show B ≤ n + 1 by omega) (by omega) n))
  have hp := character_pow (hc n hn) (hu n hn)
  have hp' := character_pow (hc (n + 1) (by omega)) (hu (n + 1) (by omega))
  rw [pow_succ, hp, one_mul] at he
  have hf := congrArg (fun z : ℂ ↦ z ^ (n + 1)) he
  change character _ P ^ (n + 1) = (character _ P ^ n) ^ (n + 1) at hf
  rw [pow_succ, hp, one_mul, ← pow_mul, mul_comm, pow_mul, hp', one_pow] at hf
  exact hf

/-- On the joint line the one-site translation and every power act as identity. -/
theorem shift_joint_left (hn : B ≤ n) (hn' : 2 ≤ n) (x : ZMod n) :
    sitePermOp (shift x Y) * joint (ringTests (show r ≤ n by omega) P) =
      joint (ringTests (show r ≤ n by omega) P) := by
  have he := shift_mul_joint (hc n hn) (hu n hn) x.val
  rwa [ZMod.natCast_zmod_val, character_eq_one hb hc hu hn hn', one_pow, one_smul] at he


end TNLean.PEPS.CommutingTorus
