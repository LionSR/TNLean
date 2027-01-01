/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# A reduced fraction from binary tests on the primes of its product

At rational squared radius a/b the squared dimension of a noninvertible
simple is N = ab. For a pair of distinct prime divisors of N, the
experiment asks whether the product of the primes divides a single
axis stabilizer. Equivalently, both prime powers are on one side of
the fraction. Varying just one prime recovers the fraction up to
reciprocation. See the circle defect notes for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum.Circle

variable {a b c d r s p q : ℕ}

/-- A test with one reference prime. The two numbers need not have
an ordering. -/
def OnOneAxis (a b p q : ℕ) : Prop := p * q ∣ a ∨ p * q ∣ b

private theorem prime_stable {p : ℕ} (hp : p.Prime) (small : r ∣ a)
    (large : a ∣ r ^ 2) : p ∣ r ↔ p ∣ a :=
  ⟨fun h ↦ h.trans small, fun h ↦ hp.dvd_of_dvd_pow (h.trans large)⟩

/-- Full stabilizers and their square roots give identical tests on
two distinct primes. The latter occur at rational radii. -/
theorem OnOneAxis.of_stabilizers (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q)
    (ra : r ∣ a) (ar : a ∣ r ^ 2) (sb : s ∣ b) (bs : b ∣ s ^ 2) :
    OnOneAxis r s p q ↔ OnOneAxis a b p q := by
  have split (z : ℕ) : p * q ∣ z ↔ p ∣ z ∧ q ∣ z :=
    ⟨fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h ↦ ((Nat.coprime_primes hp hq).mpr diff).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [OnOneAxis, split, prime_stable hp ra ar, prime_stable hq ra ar,
    prime_stable hp sb bs, prime_stable hq sb bs]

/-- With a marked axis, its stabilizer order recovers the entire
corresponding factor at once. -/
theorem gcd_sq_stabilizer (ab : a.Coprime b) (ra : r ∣ a) (ar : a ∣ r ^ 2) :
    (a * b).gcd (r ^ 2) = a := by
  rw [mul_comm a b]
  exact Nat.gcd_mul_of_coprime_of_dvd ((ab.coprime_dvd_left ra).symm.pow_right 2) ar

private theorem locate (ab : a.Coprime b) (hp : p.Prime) (hq : q.Prime)
    (diff : p ≠ q) (pa : p ∣ a) : OnOneAxis a b p q ↔ q ∣ a := by
  constructor
  · rintro (h | h)
    · exact (dvd_mul_left q p).trans h
    · have pb := (dvd_mul_right p q).trans h
      exact (hp.ne_one ((ab.coprime_dvd_left pa).eq_one_of_dvd pb)).elim
  · exact fun h ↦ Or.inl (((Nat.coprime_primes hp hq).mpr diff).mul_dvd_of_dvd_of_dvd pa h)

private theorem factor_dvd (ab : a.Coprime b) (cd : c.Coprime d)
    (hN : a * b = c * d) (hp : p.Prime) (pa : p ∣ a) (pc : p ∣ c)
    (tests : ∀ q, q.Prime → p ≠ q → q ∣ a * b →
      (OnOneAxis a b p q ↔ OnOneAxis c d p q)) : a ∣ c := by
  have ad : a.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro q hq qa qd
    have qc : q ∣ c := by
      by_cases diff : p = q
      · rwa [← diff]
      have ht := tests q hq diff (qa.trans (dvd_mul_right a b))
      exact (locate cd hp hq diff pc).mp (ht.mp ((locate ab hp hq diff pa).mpr qa))
    exact cd.gcd_eq_one ▸ Nat.dvd_gcd qc qd
  exact ad.dvd_of_dvd_mul_right (hN ▸ dvd_mul_right a b)

private theorem factor_eq (ab : a.Coprime b) (cd : c.Coprime d)
    (hN : a * b = c * d) (hpos : 0 < a * b)
    (hp : p.Prime) (pa : p ∣ a) (pc : p ∣ c)
    (tests : ∀ q, q.Prime → p ≠ q → q ∣ a * b →
      (OnOneAxis a b p q ↔ OnOneAxis c d p q)) : a = c ∧ b = d := by
  have eq := Nat.dvd_antisymm (factor_dvd ab cd hN hp pa pc tests)
    (factor_dvd cd ab hN.symm hp pc pa fun q hq diff h ↦
      (tests q hq diff (by rwa [hN])).symm)
  have ha : 0 < a := Nat.pos_of_mul_pos_right hpos
  exact ⟨eq, Nat.eq_of_mul_eq_mul_left ha (by rw [hN, eq])⟩

/-- With the product fixed, one binary test per other prime determines
a reduced fraction up to inversion. No coprimality between the two
candidate numerators is required. -/
theorem eq_or_swap_of_axis_tests (ab : a.Coprime b) (cd : c.Coprime d)
    (hN : a * b = c * d) (hpos : 0 < a * b)
    (hp : p.Prime) (ref : p ∣ a * b)
    (tests : ∀ q, q.Prime → p ≠ q → q ∣ a * b →
      (OnOneAxis a b p q ↔ OnOneAxis c d p q)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have other : p ∣ c * d := hN ▸ ref
  rcases hp.dvd_mul.mp ref with pa | pb <;>
    rcases hp.dvd_mul.mp other with pc | pd
  · exact Or.inl (factor_eq ab cd hN hpos hp pa pc tests)
  · right
    apply factor_eq ab cd.symm (hN.trans (mul_comm c d)) hpos hp pa pd
    exact fun q hq diff h ↦ (tests q hq diff h).trans or_comm
  · right
    apply And.symm
    apply factor_eq ab.symm cd ((mul_comm b a).trans hN) (by rwa [mul_comm]) hp pb pc
    exact fun q hq diff h ↦ or_comm.trans (tests q hq diff (by rwa [mul_comm]))
  · left
    apply And.symm
    apply factor_eq ab.symm cd.symm
      ((mul_comm b a).trans (hN.trans (mul_comm c d))) (by rwa [mul_comm]) hp pb pd
    exact fun q hq diff h ↦ or_comm.trans ((tests q hq diff (by rwa [mul_comm])).trans or_comm)

end ChargeSpectrum.Circle
