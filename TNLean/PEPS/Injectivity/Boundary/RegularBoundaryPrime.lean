/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryHeisenberg
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryMoments
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Equal permutation traces with different negativity

An odd-characteristic Heisenberg group has the same power counts as its
additive coordinate space. Already over the field of three elements, the
two curves differ by `(2/27) max(0, 10 v - 1)`.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation TensorPower Finset Equiv

namespace TNLean.PEPS.RegularBoundary

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] {p : ℕ} [Fact p.Prime]

theorem power_count_prime (h : ∀ g : G, g ^ p = 1) (k : ℕ) :
    (univ.filter fun g : G => g ^ k = 1).card = if p ∣ k then Fintype.card G else 1 := by
  split_ifs with hk
  · rw [← card_univ]
    exact card_filter_eq_iff.mpr fun g _ =>
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (h g)).trans hk)
  · apply Finset.card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext g
    by_cases hg : g = 1
    · simp [hg]
    · simp [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime (h g) hg, hg, hk]

/-- Given the same order and a common prime exponent bound, all permutation moments agree. -/
theorem trace_permutation_prime (hq : Fintype.card G = Fintype.card H)
    (hg : ∀ g : G, g ^ p = 1) (hh : ∀ g : H, g ^ p = 1) {n : ℕ} (τ : Perm (Fin (n + 1))) :
    (regularBoundaryDensity (G := G) n * permOp (copyPerm G (n + 1)) τ).trace =
      (regularBoundaryDensity (G := H) n * permOp (copyPerm H (n + 1)) τ).trace := by
  rw [trace_permutation, trace_permutation, power_count_prime hg, power_count_prime hh, hq]

/-- For abelian groups even the ideal density is fully separable. -/
theorem abelian_fullySeparable (B : Type*) [CommGroup B] [Fintype B] [DecidableEq B]
    (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := B) n)) := by
  have ha : AbelianSet (univ : Finset B) := by simp [AbelianSet, mul_comm]
  exact fullySeparable_of_cover univ (fun _ : Unit => univ) 0 ha (fun _ => ha)
    (by simp) n hv (by simpa)

variable {K A : Type*} [CommRing K] [AddCommGroup A] {φ : K →+ A}

theorem Heisenberg.pow_def (g : Heisenberg φ) (k : ℕ) :
    g ^ k = ⟨k • g.x, k • g.y, k • g.z + k.choose 2 • φ (g.x * g.y)⟩ := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    rw [pow_succ, ih, mul_def, Nat.choose_succ_succ]
    simp only [add_smul, one_smul, Nat.choose_one_right, smul_mul_assoc, map_nsmul,
      Heisenberg.mk.injEq, true_and]
    abel

variable [CharP K p]

/-- In odd characteristic the correction in the central power formula vanishes at the prime. -/
theorem Heisenberg.exponent (hp : 2 < p) (hφ : Function.Surjective φ) (g : Heisenberg φ) :
    g ^ p = 1 := by
  have hz (x : K) : p • x = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have ha (a : A) : p • a = 0 := by
    obtain ⟨x, rfl⟩ := hφ a
    rw [← map_nsmul, hz, map_zero]
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [pow_def, hm, mul_smul, ha, ha, hz, hz, add_zero, one_def]

variable [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]

/-- In odd characteristic every site permutation gives the same trace as on additive
coordinates. -/
theorem Heisenberg.trace_eq_additive (hp : 2 < p) (hφ : Function.Surjective φ)
    {n : ℕ} (τ : Perm (Fin (n + 1))) :
    (regularBoundaryDensity (G := Heisenberg φ) n *
      permOp (copyPerm (Heisenberg φ) (n + 1)) τ).trace =
    (regularBoundaryDensity (G := Multiplicative (K × K × A)) n *
      permOp (copyPerm (Multiplicative (K × K × A)) (n + 1)) τ).trace := by
  refine trace_permutation_prime ?_ (exponent hp hφ) ?_ τ
  · rw [card, Fintype.card_multiplicative, Fintype.card_prod, Fintype.card_prod]
    ring
  · intro g
    change p • g.toAdd = 0
    have hz (x : K) : p • x = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    obtain ⟨x, hx⟩ := hφ g.toAdd.2.2
    exact Prod.ext (hz _) (Prod.ext (hz _) (by
      change p • g.toAdd.2.2 = 0
      rw [← hx, ← map_nsmul, hz, map_zero]))

/-- The first odd prime yields ideal negativity two thirds. -/
theorem negativity_heisenberg_three {a b n : ℕ}
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v
      (cut (Heisenberg (K := ZMod 3) (A := ZMod 3) (AddMonoidHom.id _)) e)) =
      2 / 27 * max 0 (10 * v - 1) := by
  rw [Heisenberg.negativity_eq (K := ZMod 3) (A := ZMod 3) (φ := AddMonoidHom.id _)
    (fun x => ⟨x, rfl⟩) e hv hv',
    ZMod.card, contribution]
  norm_num
  ring_nf

end TNLean.PEPS.RegularBoundary
