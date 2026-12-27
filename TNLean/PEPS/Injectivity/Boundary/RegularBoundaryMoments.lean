/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCover
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
import QICLean.Representation.TensorPower.InjectionAverage

/-!
# Site permutations detect power counts

A closing configuration on a cycle propagates by left multiplication by `g`.
It can close precisely when the order of `g` divides the cycle length. Then
one label per cycle is free. We include fixed sites as cycles of length one.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation TensorPower Finset Equiv

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] {m : ℕ} (π : Perm (Fin m))

/-- The orbits, including fixed points. -/
abbrev Cycles := Quotient (Perm.SameCycle.setoid π)

/-- GCD of the cycle lengths. Repeating each length once per site does not affect it. -/
def periodGCD : ℕ := univ.gcd (Function.minimalPeriod π)

private def orbit (i : Fin m) : Cycles π := Quotient.mk _ i

private theorem orbit_step (i : Fin m) : orbit π (π i) = orbit π i :=
  Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl π i))

private theorem propagate {g : G} {x : Fin m → G} (h : ∀ i, x (π i) = g * x i)
    (i : Fin m) (t : ℕ) : x ((π ^ t) i) = g ^ t * x i := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Perm.mul_apply, h, ih, pow_succ', mul_assoc]

private theorem closes {g : G} {x : Fin m → G} (h : ∀ i, x (π i) = g * x i) :
    g ^ periodGCD π = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, periodGCD, Finset.dvd_gcd_iff]
  intro i _
  have hx := propagate π h i (Function.minimalPeriod π i)
  rw [Perm.coe_pow, Function.iterate_minimalPeriod] at hx
  exact orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel (hx.symm.trans (one_mul _).symm))

private theorem power_coherent {g : G} (h : g ^ periodGCD π = 1)
    {i : Fin m} {a b : ℕ} (he : (π ^ a) i = (π ^ b) i) : g ^ a = g ^ b := by
  wlog hab : b ≤ a generalizing a b
  · exact (this he.symm (le_of_not_ge hab)).symm
  have hp : (π ^ (a - b)) i = i := by
    apply (π ^ b).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, he]
  have hd : Function.minimalPeriod π i ∣ a - b :=
    Function.IsPeriodicPt.minimalPeriod_dvd (by rw [Perm.coe_pow] at hp; exact hp)
  have hg := (Finset.dvd_gcd_iff.mp (orderOf_dvd_iff_pow_eq_one.mpr h) i (mem_univ i)).trans hd
  calc
    g ^ a = g ^ (a - b) * g ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    _ = _ := by rw [orderOf_dvd_iff_pow_eq_one.mp hg, one_mul]

/-- At an admissible translation, restriction to one representative per cycle
is a bijection. The inverse propagates by the distance from that representative. -/
theorem exists_cycle_equiv {g : G} (h : g ^ periodGCD π = 1) :
    Nonempty ({x : Fin m → G // ∀ i, x (π i) = g * x i} ≃ (Cycles π → G)) := by
  have ho (i : Fin m) : π.SameCycle (orbit π i).out i :=
    Quotient.exact (Quotient.out_eq (orbit π i))
  choose t ht using fun i => (ho i).exists_nat_pow_eq
  have ht' (i : Fin m) : g ^ t (π i) = g * g ^ t i := by
    rw [← pow_succ']
    apply power_coherent π h (i := (orbit π i).out)
    rw [pow_succ', Perm.mul_apply, ht, ← orbit_step π i, ht]
  refine ⟨{
    toFun := fun x c => x.val c.out
    invFun := fun y => ⟨fun i => g ^ t i * y (orbit π i), fun i => by
      simp only [ht', orbit_step, mul_assoc]⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    apply Subtype.ext
    funext i
    exact (propagate π x.property (orbit π i).out (t i)).symm.trans (congrArg x.val (ht i))
  · intro y
    funext c
    have hc : orbit π c.out = c := Quotient.out_eq _
    have ht₀ := ht c.out
    rw [hc] at ht₀
    have hh : g ^ t c.out = g ^ 0 := power_coherent π h (i := c.out) (by simpa using ht₀)
    change g ^ t c.out * y (orbit π c.out) = y c
    rw [hh, pow_zero, one_mul, hc]

variable [Fintype G] [DecidableEq G]

theorem trace_translate_permutation (g : G) :
    (translate m g * permOp (copyPerm G m) π).trace =
      if g ^ periodGCD π = 1 then (Fintype.card G : ℂ) ^ Nat.card (Cycles π) else 0 := by
  classical
  have he (x : Fin m → G) : g • (copyPerm G m π x) = x ↔ ∀ i, x (π i) = g * x i := by
    rw [funext_iff, ← π.forall_congr_right]
    simp [copyPerm_apply, eq_comm]
  rw [trace_mul_permOp]
  simp only [translate_apply, he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun x : Fin m → G => ∀ i, x (π i) = g * x i)
    (by simp) (fun _ => (1 : ℂ))]
  rotate_left
  · infer_instance
  split_ifs with h
  · have hc := Nat.card_congr (exists_cycle_equiv π h).some
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card] at hc
    rw [sum_const, card_univ, hc, nsmul_eq_mul, mul_one, Nat.cast_pow]
  · have : IsEmpty {x : Fin m → G // ∀ i, x (π i) = g * x i} :=
      ⟨fun x => h (closes π x.property)⟩
    simp

/-- All permutation traces depend only on group size and the numbers of
solutions of `g ^ d = 1`. -/
theorem trace_permutation {n : ℕ} (τ : Perm (Fin (n + 1))) :
    (regularBoundaryDensity (G := G) n * permOp (copyPerm G (n + 1)) τ).trace =
      (Fintype.card G : ℂ) ^ Nat.card (Cycles τ) / (Fintype.card G : ℂ) ^ (n + 1) *
        (univ.filter fun g : G => g ^ periodGCD τ = 1).card := by
  rw [density_translation_sum, Matrix.smul_mul, trace_smul, Finset.sum_mul, trace_sum]
  simp only [trace_translate_permutation, ← sum_filter, sum_const, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, smul_eq_mul]
  ring

end TNLean.PEPS.RegularBoundary
