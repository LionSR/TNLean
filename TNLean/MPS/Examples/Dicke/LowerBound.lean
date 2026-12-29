/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePeriodic
import TNLean.MPS.Examples.Dicke.MixedPowers
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Excitation counts in a translation-invariant ring

A symmetric binary state has an amplitude \(f(k)\) for each excitation count \(k\).
If \(f\) vanishes above \(r\) and has some nonzero excited amplitude, then an exact
periodic matrix product with one tensor of bond dimension \(D\) requires \(N<D^2+r\).
For a Dicke state we can also count holes. For a single excitation this gives \(N\le D^2\).

The tensor may depend on the length. The argument uses neither injectivity nor a
choice of canonical form. For background see Florido-Llinàs et al., arXiv:2410.19541,
Section VIII, and Cirac et al., arXiv:2011.12127, Appendix A.
-/

@[expose] public section

noncomputable section

open Module LinearMap MPTensor

namespace MPSTensor

variable {D N r k : ℕ}

/-- The unnormalized Dicke amplitude with \(k\) excitations on \(N\) sites. -/
def dickeIndicator (N k : ℕ) (σ : Cfg 2 N) : ℂ :=
  if (List.ofFn σ).count 1 = k then 1 else 0

namespace Dicke

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If the marked trace depends only on the number of excitations, contraction against
the same covector at every site gives the binomial generating polynomial. -/
private lemma trace_pencil (A : Fin 2 → End ℂ V) (M : End ℂ V) (f : ℕ → ℂ)
    (h : ∀ w : List (Fin 2), w.length = N → trace ℂ V (M * (w.map A).prod) = f (w.count 1))
    (t : ℂ) : trace ℂ V (M * (A 0 + t • A 1) ^ N) =
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) * (t ^ i * f i) := by
  induction N generalizing M f with
  | zero => simpa using h [] rfl
  | succ n ih =>
    have hz (w : List (Fin 2)) (hw : w.length = n) :
        trace ℂ V (M * A 0 * (w.map A).prod) = f (w.count 1) := by
      simpa [List.count_cons, mul_assoc] using h (0 :: w) (by simp [hw])
    have ho (w : List (Fin 2)) (hw : w.length = n) :
        trace ℂ V (M * A 1 * (w.map A).prod) = f (w.count 1 + 1) := by
      simpa [mul_assoc] using h (1 :: w) (by simp [hw])
    rw [pow_succ', ← mul_assoc, mul_add, mul_smul_comm, add_mul, smul_mul_assoc, map_add,
      map_smul, smul_eq_mul, ih _ _ hz, ih _ (fun k ↦ f (k + 1)) ho,
      Finset.sum_choose_succ_mul (fun i _ ↦ t ^ i * f i) n, Finset.mul_sum]
    exact congrArg (_ + ·) <| Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring

/-- One difference deletes a physical site and forces an excitation there. -/
private lemma trace_difference (A : Fin 2 → End ℂ V) (M : End ℂ V) (f : ℕ → ℂ)
    (h : ∀ w : List (Fin 2), w.length = N → trace ℂ V (M * (w.map A).prod) = f (w.count 1))
    (s t : ℂ) (w : List (Fin 2)) (hw : w.length + 1 = N) :
    trace ℂ V (((A 0 + s • A 1) * M - M * (A 0 + t • A 1)) * (w.map A).prod) =
      (s - t) * f (w.count 1 + 1) := by
  have hr (b : Fin 2) := h (b :: w) hw
  have hl (b : Fin 2) := h (w ++ [b]) (by simpa using hw)
  simp only [List.map_cons, List.prod_cons, List.count_cons, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, mul_one, List.count_append, ← mul_assoc]
    at hr hl
  rw [sub_mul, map_sub, ← trace_mul_cycle, mul_add, mul_smul_comm, map_add, map_smul, hl, hl,
    mul_add, mul_smul_comm, add_mul, smul_mul_assoc, map_add, map_smul, hr, hr]
  simp [sub_mul]

private lemma trace_iterated_difference (A : Fin 2 → End ℂ V) (f : ℕ → ℂ)
    (h : ∀ w : List (Fin 2), w.length = N → trace ℂ V (w.map A).prod = f (w.count 1))
    (s t : ℂ) (i : ℕ) (w : List (Fin 2)) (hw : w.length + i = N) :
    trace ℂ V (((mulLeft ℂ (A 0 + s • A 1) - mulRight ℂ (A 0 + t • A 1)) ^ i) 1 *
      (w.map A).prod) = (s - t) ^ i * f (w.count 1 + i) := by
  induction i generalizing w with
  | zero => simpa using h w (by simpa using hw)
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, mulLeft_apply, mulRight_apply]
    rw [trace_difference (N := w.length + 1) A _ (fun k ↦ (s - t) ^ i * f (k + i))
      (fun u hu ↦ ih u (by omega)) s t w rfl, ← mul_assoc, ← pow_succ',
      show w.count 1 + 1 + i = w.count 1 + (i + 1) by omega]

open Polynomial in
private lemma infinite_range_pencil (A : Fin 2 → End ℂ V) (f : ℕ → ℂ)
    (h : ∀ w : List (Fin 2), w.length = N → trace ℂ V (w.map A).prod = f (w.count 1))
    (hk : 0 < k) (hkN : k ≤ N) (hne : f k ≠ 0) :
    (Set.range fun t : ℂ ↦ trace ℂ V ((A 0 + t • A 1) ^ N)).Infinite := by
  let p : ℂ[X] := ∑ i ∈ Finset.range (N + 1), C ((N.choose i : ℂ) * f i) * X ^ i
  have hcoeff : p.coeff k = (N.choose k : ℂ) * f k := by
    rw [show p = _ from rfl, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff, hkN,
      ite_true]
  have hdeg : p.natDegree ≠ 0 := by
    intro hdeg
    have hz := coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)
    rw [hcoeff] at hz
    exact (mul_ne_zero (by exact_mod_cast (Nat.choose_pos hkN).ne') hne) hz
  have heval : (fun t : ℂ ↦ trace ℂ V ((A 0 + t • A 1) ^ N)) = p.eval := by
    funext t
    have he := trace_pencil (N := N) A 1 f (fun w hw ↦ by simpa using h w hw) t
    rw [one_mul] at he
    rw [he, show p = _ from rfl, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [heval]
  have : Filter.TendstoCofinite p.eval := p.tendstoCofinite_of_natDegree_ne_zero hdeg
  intro hfin
  have hf := Filter.TendstoCofinite.finite_preimage p.eval hfin
  exact Set.infinite_univ (hf.subset fun x _ ↦ Set.mem_range_self x)

private lemma length_lt_of_trace [FiniteDimensional ℂ V] (A : Fin 2 → End ℂ V) (f : ℕ → ℂ)
    (h : ∀ w : List (Fin 2), w.length = N → trace ℂ V (w.map A).prod = f (w.count 1))
    (hs : ∀ i, r < i → i ≤ N → f i = 0) (hk : 0 < k) (hkN : k ≤ N) (hne : f k ≠ 0) :
    N < finrank ℂ V ^ 2 + r := by
  by_contra! hn
  refine infinite_range_pencil A f h hk hkN hne <|
    finite_range_trace_pow_of_mixed (fun t ↦ A 0 + t • A 1) hn ?_
  intro s t i j hij hi
  rw [trace_pencil (N := j) A _ (fun p ↦ (s - t) ^ i * f (p + i))
    (fun w hw ↦ trace_iterated_difference A f h s t i w (by omega)) t]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [hs (p + i) (by omega) (by omega), mul_zero, mul_zero, mul_zero]

end Dicke

/-- A non-vacuum symmetric state supported on at most \(r\) excitations costs
\(D^2 \ge N-r+1\) in a single-tensor periodic representation. The support may have
holes and the amplitudes may be complex. -/
theorem length_lt_sq_add_of_excitation_cutoff (A : MPSTensor 2 D) (f : ℕ → ℂ)
    (h : ∀ σ : Cfg 2 N, mpv A σ = f ((List.ofFn σ).count 1))
    (hs : ∀ i, r < i → i ≤ N → f i = 0)
    (hk : 0 < k) (hkN : k ≤ N) (hne : f k ≠ 0) : N < D ^ 2 + r := by
  let B : Fin 2 → End ℂ (Fin D → ℂ) := fun i ↦ Matrix.toLinAlgEquiv' (A i)
  have he (w : List (Fin 2)) : (w.map B).prod = Matrix.toLinAlgEquiv' (Kraus.evalWord A w) := by
    induction w with
    | nil => simp
    | cons a w ih => rw [List.map_cons, List.prod_cons, Kraus.evalWord_cons, map_mul, ih]
  have ht (w : List (Fin 2)) (hw : w.length = N) :
      trace ℂ (Fin D → ℂ) (w.map B).prod = f (w.count 1) := by
    subst N
    rw [he]
    exact (Matrix.trace_mulVecLin_eq _).trans (by simpa using h w.get)
  simpa using Dicke.length_lt_of_trace B f ht hs hk hkN hne

private lemma length_lt_sq_add_of_dicke (A : MPSTensor 2 D) {c : ℂ} (hc : c ≠ 0)
    (hk : 0 < k) (hkN : k ≤ N)
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * dickeIndicator N k σ) : N < D ^ 2 + k :=
  length_lt_sq_add_of_excitation_cutoff A (fun i ↦ c * if i = k then 1 else 0)
    h (fun _ hi _ ↦ by simp [hi.ne']) hk hkN (by simpa using hc)

private lemma count_complement (l : List (Fin 2)) :
    (l.map Fin.rev).count 1 + l.count 1 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, List.length_cons]
    match a with
    | 0 =>
      rw [show Fin.rev (0 : Fin 2) = 1 from rfl]
      simp only [beq_self_eq_true, ite_true, Fin.isValue, zero_ne_one, beq_iff_eq, ite_false]
      omega
    | 1 =>
      rw [show Fin.rev (1 : Fin 2) = 0 from rfl]
      simp only [beq_self_eq_true, ite_true, Fin.isValue, zero_ne_one, beq_iff_eq, ite_false]
      omega

/-- Interchanging the two physical letters exchanges holes and excitations. -/
theorem dickeIndicator_complement (hk : k ≤ N) (σ : Cfg 2 N) :
    dickeIndicator N k (Fin.rev ∘ σ) = dickeIndicator N (N - k) σ := by
  rw [dickeIndicator, dickeIndicator, ← List.map_ofFn]
  have hcount := count_complement (List.ofFn σ)
  rw [List.length_ofFn] at hcount
  simp only [show (List.map Fin.rev (List.ofFn σ)).count 1 = k ↔
    (List.ofFn σ).count 1 = N - k by omega]

/-- A nontrivial Dicke state, up to any nonzero scalar, has periodic bond dimension
\(D^2 \ge 1+\max(k,N-k)\). Counting excitations or holes gives the same statement. -/
theorem max_lt_sq_of_mpv_eq_smul_dickeIndicator (A : MPSTensor 2 D) {c : ℂ} (hc : c ≠ 0)
    (hk : 0 < k) (hkN : k < N)
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * dickeIndicator N k σ) :
    max k (N - k) < D ^ 2 := by
  have h₀ := length_lt_sq_add_of_dicke A hc hk hkN.le h
  have h₁ : N < D ^ 2 + (N - k) := by
    refine length_lt_sq_add_of_dicke (Kraus.reindexPhysical Fin.rev A) hc
      (by omega) (by omega) fun σ ↦ ?_
    rw [mpv_reindexPhysical, h, ← Function.comp_def Fin.rev σ, dickeIndicator_complement hkN.le]
  omega

/-- An exact periodic representation of a nonzero multiple of the \(N\)-site W state
requires \(D^2 \ge N\), including at composite lengths and for singular letters. -/
theorem le_sq_of_mpv_eq_smul_wIndicator (A : MPSTensor 2 D) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) : N ≤ D ^ 2 := by
  by_cases hn : 0 < N
  · exact Nat.lt_succ_iff.mp (length_lt_sq_add_of_dicke A hc one_pos hn h)
  · omega

/-- The single-length W-state bound for the unnormalized amplitudes of
Cirac et al., arXiv:2011.12127, Appendix A, equation (A3). -/
theorem le_sq_of_isPeriodicWState (A : MPSTensor 2 D) (h : IsPeriodicWState A N) : N ≤ D ^ 2 :=
  le_sq_of_mpv_eq_smul_wIndicator A one_ne_zero fun σ ↦ (h σ).trans (one_mul _).symm

end MPSTensor

