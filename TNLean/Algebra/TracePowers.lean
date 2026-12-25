/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import QICLean.Algebra.Polynomial.NewtonGirard
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Traces of powers and the roots of the characteristic polynomial

The traces of the powers of a complex matrix are the power sums of the roots of its characteristic
polynomial, counted with multiplicity. Two matrices, of any sizes, whose traces of powers agree
from some exponent on have the same nonzero roots with the same multiplicities, hence the same
trace.
For an endomorphism of a finite-dimensional complex space, a bound on the moduli of the
eigenvalues therefore bounds every trace power.

These statements concern matrices and endomorphisms only. They belong in QICLean and move there with
its next update.

## Main results

* `Matrix.trace_pow_eq_sum_roots_charpoly`.
* `Matrix.filter_roots_charpoly_eq_of_forall_le_trace_pow_eq`,
  `Matrix.rootMultiplicity_charpoly_eq_of_forall_le_trace_pow_eq`.
* `Matrix.trace_eq_of_forall_le_trace_pow_eq`.
* `Module.End.finrank_maxGenEigenspace_eq_sum_of_trace_pow_eq`: multiplicities of the nonzero
  eigenvalues of an endomorphism whose traces of powers are sums of such traces.
* `Module.End.finrank_maxGenEigenspace_pow`: multiplicities of the eigenvalues of a power.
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

/-- At a positive exponent zeros do not contribute to a power sum. -/
private theorem sum_map_pow_filter_ne_zero (s : Multiset ℂ) {k : ℕ} (hk : 0 < k) :
    ((s.filter (· ≠ 0)).map (· ^ k)).sum = (s.map (· ^ k)).sum := by
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) s]
  rw [Multiset.map_add, Multiset.sum_add, left_eq_add]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  have : a = 0 := by simpa using (Multiset.mem_filter.mp ha).2
  simp [this, hk.ne']

/-- At a positive exponent the zero roots do not contribute to the power sum. -/
theorem trace_pow_eq_sum_filter_roots_charpoly (A : Matrix n n ℂ) {k : ℕ} (hk : 0 < k) :
    trace (A ^ k) = ((A.charpoly.roots.filter (· ≠ 0)).map (· ^ k)).sum := by
  rw [trace_pow_eq_sum_roots_charpoly, sum_map_pow_filter_ne_zero _ hk]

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

namespace Module.End

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]

/-- The trace of a power of an endomorphism is the power sum of the roots of its characteristic
polynomial, counted with multiplicity. -/
theorem trace_pow_eq_sum_roots_charpoly (f : End ℂ V) (k : ℕ) :
    LinearMap.trace ℂ V (f ^ k) = (f.charpoly.roots.map (· ^ k)).sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V), ← LinearMap.toMatrix_pow,
    Matrix.trace_pow_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]

/-- If the traces of the positive powers of `f` are the sums of those of finitely many
endomorphisms `F i`, then the multiplicity of a nonzero number as an eigenvalue of `f` is the sum
of its multiplicities for the `F i`. -/
theorem finrank_maxGenEigenspace_eq_sum_of_trace_pow_eq (f : End ℂ V) (F : ∀ i, End ℂ (W i))
    (h : ∀ k, 0 < k → LinearMap.trace ℂ V (f ^ k) = ∑ i, LinearMap.trace ℂ (W i) (F i ^ k))
    {z : ℂ} (hz : z ≠ 0) :
    finrank ℂ (f.maxGenEigenspace z) = ∑ i, finrank ℂ ((F i).maxGenEigenspace z) := by
  classical
  have key : f.charpoly.roots.filter (· ≠ 0) = (∑ i, (F i).charpoly.roots).filter (· ≠ 0) := by
    refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq (by simp) (by simp)
      ⟨1, fun k hk ↦ ?_⟩
    rw [Matrix.sum_map_pow_filter_ne_zero _ hk, Matrix.sum_map_pow_filter_ne_zero _ hk,
      ← trace_pow_eq_sum_roots_charpoly, h k hk]
    simp only [trace_pow_eq_sum_roots_charpoly]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))) _ _).symm
  have hcount := congrArg (Multiset.count z) key
  rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) hz,
    Multiset.count_filter_of_pos (p := (· ≠ 0)) hz, Multiset.count_sum'] at hcount
  simpa only [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.count_roots] using hcount

/-- The multiplicity of a nonzero number as an eigenvalue of `f ^ p` is the sum of the
multiplicities of its `p`-th roots among the eigenvalues of `f`. -/
theorem finrank_maxGenEigenspace_pow (f : End ℂ V) (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    finrank ℂ ((f ^ p).maxGenEigenspace z) =
      ∑ w ∈ f.charpoly.roots.toFinset with w ^ p = z, finrank ℂ (f.maxGenEigenspace w) := by
  classical
  have key : (f ^ p).charpoly.roots.filter (· ≠ 0) =
      (f.charpoly.roots.map (· ^ p)).filter (· ≠ 0) := by
    refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq (by simp) (by simp)
      ⟨1, fun k hk ↦ ?_⟩
    rw [Matrix.sum_map_pow_filter_ne_zero _ hk, Matrix.sum_map_pow_filter_ne_zero _ hk,
      ← trace_pow_eq_sum_roots_charpoly, ← pow_mul, trace_pow_eq_sum_roots_charpoly,
      Multiset.map_map]
    simp only [Function.comp_def, pow_mul]
  have hcount := congrArg (Multiset.count z) key
  rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) hz,
    Multiset.count_filter_of_pos (p := (· ≠ 0)) hz, Multiset.count_map,
    ← Multiset.toFinset_sum_count_eq, Multiset.toFinset_filter, Polynomial.count_roots] at hcount
  rw [LinearMap.finrank_maxGenEigenspace_eq, hcount]
  refine Finset.sum_congr (by ext; simp [eq_comm]) fun w hw ↦ ?_
  rw [LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots,
    Multiset.count_filter_of_pos (p := fun a ↦ z = a ^ p) (Finset.mem_filter.mp hw).2.symm]

end Module.End

/-- A bound `q` on the moduli of the eigenvalues of `f` bounds the trace of `fᴺ` by
`dim V · qᴺ`: traces of powers are power sums of the eigenvalues, whatever the Jordan
structure. -/
theorem LinearMap.norm_trace_pow_le_of_spectrum_norm_le
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) {q : ℝ} (hspec : ∀ z ∈ spectrum ℂ f, ‖z‖ ≤ q) (N : ℕ) :
    ‖LinearMap.trace ℂ V (f ^ N)‖ ≤ Module.finrank ℂ V * q ^ N := by
  rw [Module.End.trace_pow_eq_sum_roots_charpoly, ← LinearMap.charpoly_natDegree f,
    (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h := Multiset.sum_le_card_nsmul (f.charpoly.roots.map fun z ↦ ‖z ^ N‖) (q ^ N) fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) (hspec z
      ((Module.End.mem_spectrum_iff_isRoot_charpoly f z).mpr (Polynomial.isRoot_of_mem_roots hz))) N
  simpa using h
