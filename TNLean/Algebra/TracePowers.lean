/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import QICLean.Algebra.Polynomial.NewtonGirard
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Traces of powers and the roots of the characteristic polynomial

The traces of the powers of a complex matrix are the power sums of the roots of its characteristic
polynomial, counted with multiplicity. Two matrices, of any sizes, whose traces of powers agree
from some exponent on have the same nonzero roots with the same multiplicities, hence the same
trace.
For an endomorphism of a finite-dimensional complex space, a bound on the moduli of the
eigenvalues therefore bounds every trace power.

These statements concern matrices only. They belong in QICLean and move there with its next update.

## Main results

* `Matrix.trace_pow_eq_sum_roots_charpoly`.
* `Matrix.filter_roots_charpoly_eq_of_forall_le_trace_pow_eq`,
  `Matrix.rootMultiplicity_charpoly_eq_of_forall_le_trace_pow_eq`.
* `Matrix.trace_eq_of_forall_le_trace_pow_eq`.
* `LinearMap.norm_trace_pow_le_of_spectrum_norm_le`: a bound `q` on the moduli of the eigenvalues
  bounds the trace of the `N`-th power by `dim V · qᴺ`, whatever the Jordan structure.
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Matrices with the same characteristic polynomial have the same trace powers. -/
private theorem trace_pow_eq_of_charpoly_eq {A B : Matrix n n ℂ} (h : A.charpoly = B.charpoly)
    (k : ℕ) : trace (A ^ k) = trace (B ^ k) := by
  have hrev : A.charpolyRev = B.charpolyRev := by
    rw [← reverse_charpoly, ← reverse_charpoly, h]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · simp
    have hA := newton_girard_charpolyRev_coeff A m
    have hB := newton_girard_charpolyRev_coeff B m
    have h0 : B.charpolyRev.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
    rw [hrev, hB, neg_inj, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_congr rfl fun j hj => by
        rw [← ih (m + 1 - (j + 1)) (by have := Finset.mem_range.mp hj; omega)],
      add_right_inj, h0, one_mul, one_mul] at hA
    exact hA.symm

/-- The traces of the powers of a complex matrix are the power sums of the roots of its
characteristic polynomial, counted with multiplicity. -/
theorem trace_pow_eq_sum_roots_charpoly (A : Matrix n n ℂ) (k : ℕ) :
    trace (A ^ k) = (A.charpoly.roots.map (· ^ k)).sum := by
  have hsplits := IsAlgClosed.splits A.charpoly
  obtain ⟨v, hv⟩ : ∃ v : n → ℂ, Finset.univ.val.map v = A.charpoly.roots := by
    have hcard : A.charpoly.roots.toList.length = Fintype.card n := by
      rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
    let e : n ≃ Fin A.charpoly.roots.toList.length := Fintype.equivFinOfCardEq hcard.symm
    refine ⟨A.charpoly.roots.toList.get ∘ e, ?_⟩
    rw [← Multiset.map_map, ← e.coe_toEmbedding, ← Finset.map_val, Finset.map_univ_equiv,
      Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hchar : A.charpoly = (diagonal v).charpoly := by
    rw [hsplits.eq_prod_roots_of_monic A.charpoly_monic, charpoly_diagonal, ← hv,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [trace_pow_eq_of_charpoly_eq hchar, diagonal_pow, trace_diagonal, ← hv, Multiset.map_map]
  rfl

/-- At a positive exponent the zero roots do not contribute to the power sum. -/
theorem trace_pow_eq_sum_filter_roots_charpoly (A : Matrix n n ℂ) {k : ℕ} (hk : 0 < k) :
    trace (A ^ k) = ((A.charpoly.roots.filter (· ≠ 0)).map (· ^ k)).sum := by
  rw [trace_pow_eq_sum_roots_charpoly]
  conv_lhs => rw [← Multiset.filter_add_not (· ≠ 0) A.charpoly.roots]
  rw [Multiset.map_add, Multiset.sum_add, add_eq_left]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  have : a = 0 := by simpa using (Multiset.mem_filter.mp ha).2
  simp [this, hk.ne']

/-- Two complex matrices, of any sizes, whose traces of powers agree from some exponent on have
the same nonzero roots of the characteristic polynomial, with the same multiplicities. -/
theorem filter_roots_charpoly_eq_of_forall_le_trace_pow_eq (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (K : ℕ) (h : ∀ k, K ≤ k → trace (A ^ k) = trace (B ^ k)) :
    A.charpoly.roots.filter (· ≠ 0) = B.charpoly.roots.filter (· ≠ 0) :=
  Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq (by simp) (by simp)
    ⟨K + 1, fun L hL => by
      rw [← trace_pow_eq_sum_filter_roots_charpoly A (by omega),
        ← trace_pow_eq_sum_filter_roots_charpoly B (by omega), h L (by omega)]⟩

/-- Two complex matrices, of any sizes, whose traces of powers agree from some exponent on have
characteristic polynomials with equal multiplicities at every nonzero number. -/
theorem rootMultiplicity_charpoly_eq_of_forall_le_trace_pow_eq (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) (K : ℕ) (h : ∀ k, K ≤ k → trace (A ^ k) = trace (B ^ k)) {z : ℂ}
    (hz : z ≠ 0) : A.charpoly.rootMultiplicity z = B.charpoly.rootMultiplicity z := by
  have := congrArg (Multiset.count z) (filter_roots_charpoly_eq_of_forall_le_trace_pow_eq A B K h)
  rwa [Multiset.count_filter_of_pos (p := (· ≠ 0)) hz,
    Multiset.count_filter_of_pos (p := (· ≠ 0)) hz, Polynomial.count_roots,
    Polynomial.count_roots] at this

/-- Two complex matrices, of any sizes, whose traces of powers agree from some exponent on have the
same trace. -/
theorem trace_eq_of_forall_le_trace_pow_eq (A : Matrix m m ℂ) (B : Matrix n n ℂ) (K : ℕ)
    (h : ∀ k, K ≤ k → trace (A ^ k) = trace (B ^ k)) : trace A = trace B := by
  rw [← pow_one A, ← pow_one B, trace_pow_eq_sum_filter_roots_charpoly A one_pos,
    trace_pow_eq_sum_filter_roots_charpoly B one_pos,
    filter_roots_charpoly_eq_of_forall_le_trace_pow_eq A B K h]

end Matrix

/-- A bound `c` on the moduli of the eigenvalues of `f` bounds its trace by `dim V · c`. -/
theorem LinearMap.norm_trace_le_of_spectrum_norm_le
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) {c : ℝ} (hspec : ∀ z ∈ spectrum ℂ f, ‖z‖ ≤ c) :
    ‖LinearMap.trace ℂ V f‖ ≤ Module.finrank ℂ V * c := by
  have hcard : f.charpoly.roots.card = Module.finrank ℂ V := by
    rw [← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits f.charpoly), ← hcard]
  refine (norm_multiset_sum_le _).trans ?_
  simpa using Multiset.sum_le_card_nsmul (f.charpoly.roots.map (‖·‖)) c fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact hspec z ((Module.End.mem_spectrum_iff_isRoot_charpoly f z).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).mp hz))

/-- A bound `q` on the moduli of the eigenvalues of `f` bounds the trace of `fᴺ` by
`dim V · qᴺ`: traces of powers are power sums of the eigenvalues, whatever the Jordan
structure. -/
theorem LinearMap.norm_trace_pow_le_of_spectrum_norm_le
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) {q : ℝ} (hspec : ∀ z ∈ spectrum ℂ f, ‖z‖ ≤ q) (N : ℕ) :
    ‖LinearMap.trace ℂ V (f ^ N)‖ ≤ Module.finrank ℂ V * q ^ N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  refine LinearMap.norm_trace_le_of_spectrum_norm_le _ fun z hz => ?_
  rw [spectrum.map_pow_of_pos f hN] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg w) (hspec w hw) N
