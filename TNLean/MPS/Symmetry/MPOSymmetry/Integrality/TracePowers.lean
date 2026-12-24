/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Arbitrary.Proportional
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Trace powers and the multiplicity of one eigenvalue

The periodic operators of a matrix product operator have traces `tr M ^ L`, power sums of the
eigenvalues of one matrix `M`. A fixed linear combination of consecutive lengths isolates the
contribution of a single eigenvalue `μ`: there are coefficients `g_j` with `∑ g_j μ ^ j = 1` and
`∑ g_j tr M ^ (L + j) = m μ ^ L`, where `m` is the multiplicity of `μ`. Two consequences are used
for symmetry operators.

* If `|tr M ^ L| ≤ C R ^ L` for all positive `L`, every eigenvalue has modulus at most `R`.
* If a combination `∑_a e_a tr M_a ^ L`, with complex coefficients `e_a`, is rational for every
  positive `L`, then the combination `∑_a e_a m_a` of the multiplicities of a nonzero rational
  eigenvalue is rational. The numbers `tr M_a ^ L` themselves need not be rational.

## Main results

* `Matrix.exists_isolating_polynomial`.
* `Matrix.norm_le_of_forall_norm_trace_pow_le`.
* `Matrix.exists_rat_eq_sum_mul_rootMultiplicity`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {ι : Type*} {D : ι → ℕ}

/-- The trace of a polynomial in a matrix is the sum of its values at the eigenvalues. -/
theorem trace_aeval_eq_sum_roots_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) :
    (aeval M p).trace = (M.charpoly.roots.map fun x => p.eval x).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Multiset.sum_map_add]
  | monomial k a =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, MPSTensor.trace_pow_eq_sum_roots_charpoly,
      Multiset.sum_map_mul_left]

/-- **Isolating one eigenvalue.** For finitely many matrices and a number `μ` there is a polynomial
`g` with `g(μ) = 1` that vanishes at every other eigenvalue, so that `tr (M_a ^ L g(M_a))` is
`μ ^ L` times the multiplicity of `μ` in `M_a`. -/
theorem exists_isolating_polynomial [Finite ι] (M : ∀ a, Matrix (Fin (D a)) (Fin (D a)) ℂ) (μ : ℂ) :
    ∃ g : ℂ[X], g.eval μ = 1 ∧ ∀ a L,
      ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M a ^ (L + j)).trace =
        (M a).charpoly.rootMultiplicity μ * μ ^ L := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset ℂ := insert μ (Finset.univ.biUnion fun a => (M a).charpoly.roots.toFinset)
  have hs : Set.InjOn (id : ℂ → ℂ) s := Function.injective_id.injOn
  refine ⟨Lagrange.basis s id μ, Lagrange.eval_basis_self hs (Finset.mem_insert_self _ _),
    fun a L => ?_⟩
  set g := Lagrange.basis s id μ
  have hg : ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M a ^ (L + j)).trace =
      (aeval (M a) (X ^ L * g)).trace := by
    conv_rhs => rw [map_mul, map_pow, aeval_X, aeval_eq_sum_range, Finset.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_smul, trace_smul, pow_add, smul_eq_mul]
  rw [hg, trace_aeval_eq_sum_roots_charpoly, Finset.sum_multiset_map_count,
    ← count_roots]
  have h0 : ∀ x ∈ (M a).charpoly.roots.toFinset, x ≠ μ →
      (M a).charpoly.roots.count x • (X ^ L * g).eval x = 0 := fun x hx hne => by
    have hxs : x ∈ s := Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩)
    have : g.eval x = 0 := Lagrange.eval_basis_of_ne (v := id) hne.symm hxs
    simp [this]
  by_cases hμ : μ ∈ (M a).charpoly.roots.toFinset
  · rw [Finset.sum_eq_single_of_mem μ hμ h0]
    have : g.eval μ = 1 := Lagrange.eval_basis_self hs (Finset.mem_insert_self _ _)
    simp [this]
  · rw [Finset.sum_eq_zero fun x hx => h0 x hx fun h => hμ (h ▸ hx),
      Multiset.count_eq_zero.2 (by simpa using hμ)]
    simp

/-- If `tr M ^ L = q ^ L` at every positive length and `q ≠ 0`, then `q` is a simple eigenvalue. -/
theorem rootMultiplicity_eq_one_of_forall_trace_pow_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {q : ℂ} (hq : q ≠ 0) (h : ∀ L, 0 < L → (M ^ L).trace = q ^ L) :
    M.charpoly.rootMultiplicity q = 1 := by
  obtain ⟨g, hg1, hg⟩ := exists_isolating_polynomial (ι := Unit) (fun _ => M) q
  have h1 := hg () 1
  rw [Finset.sum_congr rfl fun j _ => by
    rw [h _ (by lia : 0 < 1 + j), pow_add, mul_left_comm], ← Finset.mul_sum, ← eval_eq_sum_range,
    hg1, mul_one, pow_one] at h1
  exact_mod_cast mul_right_cancel₀ hq (h1.symm.trans (one_mul _).symm)

/-- If `|tr M ^ L| ≤ C R ^ L` at every positive length, every eigenvalue of `M` has modulus at most
`R`. -/
theorem norm_le_of_forall_norm_trace_pow_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {C R : ℝ}
    (hR : 0 < R) (h : ∀ L, 0 < L → ‖(M ^ L).trace‖ ≤ C * R ^ L) {μ : ℂ}
    (hμ : μ ∈ M.charpoly.roots) : ‖μ‖ ≤ R := by
  obtain ⟨g, -, hg⟩ := exists_isolating_polynomial (ι := Unit) (fun _ => M) μ
  set C' := ∑ j ∈ Finset.range (g.natDegree + 1), ‖g.coeff j‖ * (C * R ^ j)
  have hm : (1 : ℝ) ≤ M.charpoly.rootMultiplicity μ := by
    rw [← count_roots]
    exact_mod_cast Multiset.one_le_count_iff_mem.2 hμ
  have hbound : ∀ L : ℕ, 0 < L → (‖μ‖ / R) ^ L ≤ C' := fun L hL => by
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc ‖μ‖ ^ L ≤ M.charpoly.rootMultiplicity μ * ‖μ‖ ^ L :=
          le_mul_of_one_le_left (by positivity) hm
      _ = ‖∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M ^ (L + j)).trace‖ := by
          rw [hg () L]; simp
      _ ≤ ∑ j ∈ Finset.range (g.natDegree + 1), ‖g.coeff j‖ * (C * R ^ (L + j)) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (h _ (by lia)) (norm_nonneg _)
      _ = C' * R ^ L := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  by_contra! hlt
  have hone : 1 < ‖μ‖ / R := (one_lt_div hR).2 hlt
  obtain ⟨L, hL⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hone).eventually_gt_atTop C').exists_forall_of_atTop
  exact absurd (hbound (L + 1) L.succ_pos) (not_le.2 (hL (L + 1) (Nat.le_succ L)))

/-- **Rationality of the leading coefficient.** If `∑_a e_a tr M_a ^ L` is rational at every
positive length, then so is `∑_a e_a m_a`, where `m_a` is the multiplicity of the nonzero rational
number `q` as an eigenvalue of `M_a`. The coefficients `e_a` are arbitrary complex numbers.

A combination of consecutive lengths with complex coefficients isolates `c q ^ L`. Applying a
`ℚ`-linear retraction of `ℂ` onto `ℚ` to these coefficients gives a rational combination, which
isolates the image of `c`. Applying both combinations shows that `c` equals its image. -/
theorem exists_rat_eq_sum_mul_rootMultiplicity [Fintype ι]
    (M : ∀ a, Matrix (Fin (D a)) (Fin (D a)) ℂ)
    (e : ι → ℂ) {q : ℚ} (hq : q ≠ 0)
    (h : ∀ L, 0 < L → ∃ r : ℚ, ∑ a, e a * (M a ^ L).trace = r) :
    ∃ c : ℚ, ∑ a, e a * (M a).charpoly.rootMultiplicity (q : ℂ) = c := by
  obtain ⟨g, hg1, hg⟩ := exists_isolating_polynomial M (q : ℂ)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have hφr : ∀ r : ℚ, φ r = r := fun r => by simpa using LinearMap.congr_fun hφ r
  have hφmul : ∀ (z : ℂ) (r : ℚ), φ (z * r) = φ z * r := fun z r => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  choose r hr using fun L : ℕ => h (L + 1) L.succ_pos
  set I := Finset.range (g.natDegree + 1)
  set c := ∑ a, e a * (M a).charpoly.rootMultiplicity (q : ℂ)
  have hg1' : ∑ j ∈ I, g.coeff j * (q : ℂ) ^ j = 1 := by rw [← hg1, eval_eq_sum_range]
  have hc : ∀ L, ∑ j ∈ I, g.coeff j * r (L + j) = c * (q : ℂ) ^ (L + 1) := fun L => by
    simp only [← hr, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← hg a (L + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [add_right_comm]; ring
  have hc' : ∀ L, ∑ j ∈ I, (φ (g.coeff j) : ℂ) * r (L + j) = φ c * (q : ℂ) ^ (L + 1) := fun L => by
    have := congrArg φ (hc L)
    rw [map_sum, show (q : ℂ) ^ (L + 1) = ((q ^ (L + 1) : ℚ) : ℂ) by push_cast; rfl, hφmul] at this
    simp only [hφmul] at this
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) this
  have hφ1 : ∑ j ∈ I, (φ (g.coeff j) : ℂ) * (q : ℂ) ^ j = 1 := by
    have := congrArg φ hg1'
    rw [map_sum, show (1 : ℂ) = ((1 : ℚ) : ℂ) by simp, hφr] at this
    simp only [show ∀ j, (q : ℂ) ^ j = ((q ^ j : ℚ) : ℂ) by intro j; push_cast; rfl, hφmul] at this
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) this
  refine ⟨φ c, mul_right_cancel₀ (Rat.cast_ne_zero.2 hq : (q : ℂ) ≠ 0) ?_⟩
  calc c * (q : ℂ)
      = ∑ i ∈ I, (φ (g.coeff i) : ℂ) * ∑ j ∈ I, g.coeff j * r (i + j) := by
        simp only [hc, pow_succ, ← mul_assoc]
        rw [← Finset.sum_mul]
        simp only [mul_right_comm _ c, ← Finset.sum_mul, hφ1, one_mul]
    _ = ∑ j ∈ I, g.coeff j * ∑ i ∈ I, (φ (g.coeff i) : ℂ) * r (j + i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [add_comm i j]; ring
    _ = φ c * (q : ℂ) := by
        simp only [hc', pow_succ, ← mul_assoc]
        rw [← Finset.sum_mul]
        simp only [mul_right_comm _ (φ c : ℂ), ← Finset.sum_mul, hg1', one_mul]

end Matrix
