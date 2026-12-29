/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Words
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# First variation of a power on a line

If a linear constraint on a power holds for infinitely many pencil
parameters, it holds on the sum of the words with a single
replacement. We extract the coefficient in one-variable polynomials
after applying a separating functional.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {B : (End F V)ˣ} {D : ℕ}

omit [Module.Finite F V]

open Polynomial in
private theorem expansion (B : (End F V)ˣ) (Y : End F V) (n : ℕ)
    (f : Dual F (End F V)) :
    ∃ p : Polynomial F,
      (∀ t : F, p.eval t = f ((t • B.val + B.val * Y) ^ n)) ∧
      (∀ i > n, p.coeff i = 0) ∧ p.coeff n = f (B.val ^ n) ∧
      (0 < n → p.coeff (n - 1) =
        f (B.val ^ n * ∑ i ∈ Finset.range n, (turn B ^ i) Y)) := by
  induction n generalizing f with
  | zero =>
    exact ⟨C (f 1), by simp, fun i hi ↦ by simp [coeff_C, hi.ne'], by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, hp0, hd, hd'⟩ := ih (f.comp (mulLeft F B.val))
    obtain ⟨q, hq, hq0, he, _⟩ := ih (f.comp (mulLeft F (B.val * Y)))
    refine ⟨Polynomial.X * p + q, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [eval_add, eval_mul, eval_X, hp, hq, pow_succ', add_mul, smul_mul_assoc, map_add,
        map_smul]
      rfl
    · rintro (_ | i) hi
      · omega
      rw [coeff_add, coeff_X_mul, hp0 i (by omega), hq0 _ (by omega), add_zero]
    · rw [coeff_add, coeff_X_mul, hd, hq0 _ (by omega), add_zero, comp_apply,
        mulLeft_apply, ← pow_succ']
    intro _
    have hp' : (Polynomial.X * p).coeff n =
        f (B.val ^ (n + 1) * ∑ i ∈ Finset.range n, (turn B ^ i) Y) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_X_mul]
        simp only [Nat.add_sub_cancel, comp_apply, mulLeft_apply] at hd'
        rw [hd' (by omega), ← mul_assoc, ← pow_succ']
    rw [Nat.add_sub_cancel, coeff_add, hp', he, comp_apply, mulLeft_apply, Finset.sum_range_succ,
      mul_add, map_add, pow_succ' B.val n, mul_assoc B.val (B.val ^ n) ((turn B ^ n) Y), slide,
      mul_assoc B.val Y]

/-- The first variation after dividing on the left is precisely
the sum of the conjugate relative letters. -/
theorem sum_mem_of_pencil (hd : 0 < D)
    (hp : {t : F | (t • B.val + B.val * X) ^ D ∈ S}.Infinite) :
    B.val ^ D * (∑ i ∈ Finset.range D, (turn B ^ i) X) ∈ S := by
  by_contra hc
  obtain ⟨f, hne, hf⟩ := Submodule.exists_le_ker_of_notMem hc
  obtain ⟨p, he, _, _, hd'⟩ := expansion B X D f
  have hz : p = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (hp.mono fun t ht ↦ by
    rw [Set.mem_ofPred_eq, he, Polynomial.eval_zero]
    exact mem_ker.mp (hf ht))
  apply hne
  rw [← hd' hd, hz, Polynomial.coeff_zero]

end MPSTensor.WordGrowth.Regular
