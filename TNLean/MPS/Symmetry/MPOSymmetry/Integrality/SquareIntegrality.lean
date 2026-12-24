/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FieldTheory.RootsOfUnityConjugation
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.NormBound
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StrictFusion

/-!
# Weakly integral fusion rings

A fusion ring whose global dimension `∑_a d_a²` is an integer has integral squares `d_a²`: a field
endomorphism `σ` of `ℂ` satisfies `|σ d_a| ≤ d_a`, because `σ d` is a character, and
`∑_a (σ d_a)² = ∑_a d_a²` forces `(σ d_a)² = d_a²`. This is the argument of Etingof, Nikshych and
Ostrik for weakly integral fusion categories (Proposition 8.27 of *On fusion categories*).

A label with `a × a = e + n a` and `n ≥ 1` has no integral `d_a²`. The case `n = 1` is the
Fibonacci rule.

## Main results

* `MPOTensor.IsFusionRing.exists_nat_eq_sq_perronFrobeniusDim_of_sum_sq`.
* `MPOTensor.IsFusionRing.eq_zero_of_sq_eq_unit_add`.
-/

@[expose] public section

namespace MPOTensor.IsFusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- The conjugates of a Perron–Frobenius dimension are at most the dimension in absolute value. -/
theorem norm_map_perronFrobeniusDim_le (hN : IsFusionRing N e dual) (σ : ℂ →+* ℂ) (a : ι) :
    ‖σ (perronFrobeniusDim N a)‖ ≤ perronFrobeniusDim N a := by
  refine hN.le_perronFrobeniusDim_of_sq_le (t := fun a => ‖σ (perronFrobeniusDim N a)‖)
    (fun _ => norm_nonneg _) (fun a => ?_) a
  have h1 : σ (perronFrobeniusDim N a) ^ 2 =
      ∑ c, (N (dual a) a c : ℂ) * σ (perronFrobeniusDim N c) := by
    have h2 := congrArg (fun x : ℝ => σ x) (hN.isFusionCharacter_perronFrobeniusDim.2 (dual a) a)
    rw [hN.perronFrobeniusDim_dual] at h2
    rw [sq, ← map_mul, ← Complex.ofReal_mul]
    refine Eq.trans ?_ (h2.trans ?_) <;> simp
  rw [← norm_pow, h1]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
    rw [norm_mul, Complex.norm_natCast])

/-- **Integral squares.** If the global dimension of a fusion ring is an integer, then so is the
square of every Perron–Frobenius dimension. -/
theorem exists_nat_eq_sq_perronFrobeniusDim_of_sum_sq (hN : IsFusionRing N e dual) {m : ℕ}
    (hm : ∑ a, perronFrobeniusDim N a ^ 2 = m) (a : ι) :
    ∃ n : ℕ, perronFrobeniusDim N a ^ 2 = n := by
  have hint := (isIntegral_perronFrobeniusDim N a).pow 2
  have hfix : ∀ σ : ℂ →+* ℂ, σ ((perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) =
      ((perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) := fun σ => by
    have hle : ∀ b, ‖σ ((perronFrobeniusDim N b ^ 2 : ℝ) : ℂ)‖ ≤ perronFrobeniusDim N b ^ 2 :=
      fun b => by
        rw [Complex.ofReal_pow, map_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN.norm_map_perronFrobeniusDim_le σ b) 2
    have hsum : ∑ b, (σ ((perronFrobeniusDim N b ^ 2 : ℝ) : ℂ)).re =
        ∑ b, perronFrobeniusDim N b ^ 2 := by
      rw [← Complex.re_sum, ← map_sum, ← Complex.ofReal_sum, hm]
      simp
    have hre := (Finset.sum_eq_sum_iff_of_le fun b _ =>
      (Complex.re_le_norm _).trans (hle b)).1 hsum a (Finset.mem_univ a)
    refine Complex.ext (by rw [hre, Complex.ofReal_re]) ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hle a) 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre] at h2
    rw [Complex.ofReal_im]
    nlinarith
  have halg : IsAlgebraic ℚ ((perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) :=
    ((hint.tower_top (A := ℚ)).map (Complex.ofRealAm.restrictScalars ℚ)).isAlgebraic
  obtain ⟨q, hq⟩ := Complex.exists_rat_eq_of_forall_ringHom halg hfix
  obtain ⟨n, hn⟩ := exists_int_eq_of_isIntegral hint ⟨q, by exact_mod_cast hq⟩
  have hn0 : (0 : ℝ) ≤ n := hn ▸ sq_nonneg _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hn0 : 0 ≤ n)
  exact ⟨k, by simpa using hn⟩

/-- **Exclusion of the Fibonacci rule.** In a fusion ring with integral global dimension, a label
with `a × a = e + n a` has `n = 0`. -/
theorem eq_zero_of_sq_eq_unit_add (hN : IsFusionRing N e dual) {m : ℕ}
    (hm : ∑ a, perronFrobeniusDim N a ^ 2 = m) {a : ι} {n : ℕ}
    (ha : ∀ c, N a a c = (if c = e then 1 else 0) + if c = a then n else 0) : n = 0 := by
  obtain ⟨k, hk⟩ := hN.exists_nat_eq_sq_perronFrobeniusDim_of_sum_sq hm a
  have h1 := hN.isFusionCharacter_perronFrobeniusDim.2 a a
  simp only [ha, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hN.perronFrobeniusDim_unit] at h1
  by_contra hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  -- the dimension is rational, hence an integer that divides one
  obtain ⟨x, hx⟩ := exists_int_eq_of_isIntegral (isIntegral_perronFrobeniusDim N a)
    ⟨(k - 1) / n, by push_cast; rw [← hk, sq, h1]; field_simp; ring⟩
  have hx0 : 0 < x := by
    have := hN.perronFrobeniusDim_pos a
    rw [hx] at this
    exact_mod_cast this
  rw [hx] at h1
  have h2 : x * x = 1 + n * x := by exact_mod_cast h1
  have h3 : x ∣ 1 := ⟨x - n, by linear_combination -h2⟩
  have h4 : x = 1 := Int.eq_one_of_dvd_one hx0.le h3
  subst h4
  lia

end MPOTensor.IsFusionRing
