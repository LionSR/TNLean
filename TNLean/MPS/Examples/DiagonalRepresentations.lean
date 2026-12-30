/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePeriodic
public import TNLean.MPS.Tensor.Words.Diagonal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Representations with diagonal matrices

A state on `N ≥ 1` sites has a translation-invariant matrix product representation with diagonal
matrices if and only if it does not change under permutations of the sites. On two sites the
translation-invariant states are the permutation-invariant ones, so all of them have such a
representation. A Fourier sum gives a
weight-`k` Dicke state in dimension `max k (N - k) + 1`. In particular dimension `N`
suffices for every positive-length W state.

The product states `x ⊗ ⋯ ⊗ x` span the permutation-invariant states: a linear functional that
vanishes on them is a homogeneous polynomial that vanishes everywhere.

## References

* [Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, lines 712–729 and 2157–2170]
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {d D N : ℕ}

/-- Sums of `N`-th tensor powers have a representation with diagonal matrices. -/
private lemma exists_mpv_diagonal_eq (hN : N ≠ 0) (c : Fin D → ℂ) (x : Fin D → Fin d → ℂ) :
    ∃ a : Fin d → Fin D → ℂ, ∀ σ : Cfg d N,
      mpv (fun i ↦ Matrix.diagonal (a i)) σ = ∑ e, c e * ∏ j, x e (σ j) := by
  choose r hr using fun e ↦ IsAlgClosed.exists_pow_nat_eq (c e) (Nat.pos_of_ne_zero hN)
  refine ⟨fun i e ↦ r e * x e i, fun σ ↦ ?_⟩
  rw [mpv_diagonal]
  simp [Finset.prod_mul_distrib, hr]

/-- The tensor powers span the permutation-invariant vectors. -/
private lemma mem_span_of_perm {ψ : Cfg d N → ℂ}
    (hψ : ∀ (π : Equiv.Perm (Fin N)) (σ : Cfg d N), ψ (σ ∘ π) = ψ σ) :
    ψ ∈ Submodule.span ℂ (Set.range fun (x : Fin d → ℂ) (σ : Cfg d N) ↦ ∏ j, x (σ j)) := by
  classical
  by_contra hnot
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine hφ ?_
  let c (σ : Cfg d N) : ℂ := φ (Pi.single σ 1)
  have hc (f : Cfg d N → ℂ) : φ f = ∑ σ, c σ * f σ := by
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  let m (σ : Cfg d N) : Fin d →₀ ℕ := ∑ j, Finsupp.single (σ j) 1
  have hP : ∑ σ, MvPolynomial.monomial (m σ) (c σ) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h0 : φ (fun σ ↦ ∏ j, x (σ j)) = 0 := hker (Submodule.subset_span ⟨x, rfl⟩)
    rw [map_zero, map_sum, ← h0, hc]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MvPolynomial.eval_monomial, ← Finsupp.prod_finsetSum_index (by simp)
      (by simp [pow_add])]
    simp
  have hm (σ τ : Cfg d N) (h : m σ = m τ) : ψ σ = ψ τ := by
    have h1 : (List.ofFn σ).Perm (List.ofFn τ) := by
      refine List.perm_iff_count.mpr fun i ↦ ?_
      have h0 (σ : Cfg d N) : (List.ofFn σ).count i = m σ i := by
        rw [List.count_ofFn]
        simp [m, Finsupp.single_apply, Finset.sum_boole, @eq_comm _ i]
      rw [h0, h0, h]
    have h2 : σ ∘ Tuple.sort σ = τ ∘ Tuple.sort τ := List.ofFn_injective <|
      (((Tuple.sort σ).ofFn_comp_perm σ).trans
        (h1.trans ((Tuple.sort τ).ofFn_comp_perm τ).symm)).eq_of_pairwise'
        (Tuple.monotone_sort σ).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort τ).sortedLE_ofFn.pairwise
    rw [← hψ (Tuple.sort σ), h2, hψ]
  rw [hc, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image m)
    (fun σ _ ↦ Finset.mem_image_of_mem m (Finset.mem_univ σ))]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp he
  have h2 := congrArg (MvPolynomial.coeffAddMonoidHom (m τ)) hP
  simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
    map_zero, @eq_comm _ (m τ)] at h2
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [hm σ τ (Finset.mem_filter.mp hσ).2],
    ← Finset.sum_mul, Finset.sum_filter, h2, zero_mul]

/-- **Diagonal matrices and permutation invariance.** A state on `N ≥ 1` sites has a
translation-invariant representation with diagonal matrices if and only if it is invariant under
permutations of the sites. Source: PGVWC07, lines 2163–2167. -/
theorem exists_mpv_diagonal_iff (hN : N ≠ 0) (ψ : Cfg d N → ℂ) :
    (∃ (D : ℕ) (a : Fin d → Fin D → ℂ), ∀ σ, mpv (fun i ↦ Matrix.diagonal (a i)) σ = ψ σ) ↔
      ∀ (π : Equiv.Perm (Fin N)) (σ : Cfg d N), ψ (σ ∘ π) = ψ σ := by
  constructor
  · rintro ⟨D, a, h⟩ π σ
    rw [← h, ← h, mpv_diagonal, mpv_diagonal]
    exact Finset.sum_congr rfl fun e _ ↦ Equiv.prod_comp π fun j ↦ a (σ j) e
  · intro hψ
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp (mem_span_of_perm hψ)
    choose x hx using fun e ↦ (g e).property
    obtain ⟨a, ha⟩ := exists_mpv_diagonal_eq hN c x
    refine ⟨n, a, fun σ ↦ ?_⟩
    rw [ha, ← hg, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Pi.smul_apply, ← hx, smul_eq_mul]

/-- Every translation-invariant state on two sites has a representation with diagonal matrices, in
particular every `∑ tr (A_i A_j) |ij⟩`. Source: PGVWC07, lines 718–726. -/
theorem exists_mpv_diagonal_two (A : MPSTensor d D) :
    ∃ (D' : ℕ) (a : Fin d → Fin D' → ℂ), ∀ σ : Cfg d 2,
      mpv (fun i ↦ Matrix.diagonal (a i)) σ = mpv A σ := by
  refine (exists_mpv_diagonal_iff two_ne_zero _).mpr fun π σ ↦ ?_
  have h (τ : Cfg d 2) : mpv A τ = (A (τ 0) * A (τ 1)).trace := by
    simp [mpv_eq, coeff_eq, List.ofFn_succ]
  rw [h, h]
  obtain rfl | rfl : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
  · rfl
  · simpa using Matrix.trace_mul_comm _ _

/-- A Fourier sum with `D` terms isolates weight `k` as soon as no other weight
from zero to `N` is congruent to `k` modulo `D`. This sharpens the construction in
arXiv:quant-ph/0608197, lines 2163–2170, and covers every excitation number. -/
theorem exists_mpv_diagonal_weightIndicator {k : ℕ} (hN : 0 < N)
    (hD : max k (N - k) < D) :
    ∃ a : Fin 2 → Fin D → ℂ, ∀ σ : Cfg 2 N,
      mpv (fun i ↦ Matrix.diagonal (a i)) σ = weightIndicator N k σ := by
  have hd : D ≠ 0 := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / D)
  have hω : IsPrimitiveRoot ω D := Complex.isPrimitiveRoot_exp _ hd
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨a, ha⟩ := exists_mpv_diagonal_eq hN.ne'
    (fun e : Fin D ↦ (D : ℂ)⁻¹ * ((ω ^ e.val) ^ k)⁻¹) fun e ↦ ![1, ω ^ e.val]
  refine ⟨a, fun σ ↦ ?_⟩
  have hprod (z : ℂ) : ∏ j, (![1, z] : Fin 2 → ℂ) (σ j) = z ^ (List.ofFn σ).count 1 := by
    have h (l : List (Fin 2)) : (l.map ![1, z]).prod = z ^ l.count 1 := by
      induction l with
      | nil => simp
      | cons i l ih => fin_cases i <;> simp [ih, pow_succ, mul_comm]
    rw [← h, List.map_ofFn, List.prod_ofFn]
    rfl
  have hcount : (List.ofFn σ).count 1 ≤ N := List.count_le_length.trans (by simp)
  rw [ha, weightIndicator]
  simp only [hprod]
  generalize (List.ofFn σ).count 1 = m at hcount
  have hterm (e : Fin D) : (D : ℂ)⁻¹ * ((ω ^ e.val) ^ k)⁻¹ * (ω ^ e.val) ^ m =
      (D : ℂ)⁻¹ * (ω ^ m * (ω ^ k)⁻¹) ^ e.val := by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m, mul_comm k]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun e ↦ (ω ^ m * (ω ^ k)⁻¹) ^ e]
  split_ifs with hm
  · rw [hm, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp [show (D : ℂ) ≠ 0 by exact_mod_cast hd]
  · have hlt {i j : ℕ} (hij : i < j) (hbound : j - i < D) : ω ^ i ≠ ω ^ j := by
      intro he
      refine hbound.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
        ((hω.pow_eq_one_iff_dvd _).mp ?_))
      apply mul_left_cancel₀ (pow_ne_zero i hω0)
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
    have hz : ω ^ m * (ω ^ k)⁻¹ ≠ 1 := by
      rw [Ne, mul_inv_eq_one₀ (pow_ne_zero _ hω0)]
      rcases lt_or_gt_of_ne hm with h | h
      · exact hlt h (by omega)
      · exact (hlt h (by omega)).symm
    rw [geom_sum_eq hz, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm k,
      pow_mul, pow_mul, hω.pow_eq_one]
    simp

/-- The W state on `N ≥ 1` sites has a diagonal representation of size `N`,
improving `N + 1` in arXiv:quant-ph/0608197, lines 2163–2170. -/
theorem exists_isPeriodicWState_diagonal (hN : N ≠ 0) :
    ∃ a : Fin 2 → Fin N → ℂ, IsPeriodicWState (fun i ↦ Matrix.diagonal (a i)) N := by
  by_cases h : N = 1
  · subst N
    refine ⟨fun i _ ↦ if i = 1 then 1 else 0, fun σ ↦ ?_⟩
    rw [mpv_diagonal, wIndicator_apply, List.ofFn_succ]
    have h : (if σ 0 = 1 then (1 : ℂ) else 0) =
        if [σ 0].count 1 = 1 then 1 else 0 := by
      generalize σ 0 = i
      fin_cases i <;> simp
    simpa using h
  exact exists_mpv_diagonal_weightIndicator (Nat.pos_of_ne_zero hN)
    (k := 1) (by omega)

end MPSTensor
