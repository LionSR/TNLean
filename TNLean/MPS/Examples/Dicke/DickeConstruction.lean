/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.WStateConstruction
import TNLean.MPS.Examples.PVBS.DickeCommuting
import TNLean.MPS.Tensor.Words.Basic
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Algebra.Matrix.MatrixReindex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Periodic Dicke states from a cyclic counter

A counter of size `r` marks every `r`th excitation. The trace over counter states
turns a tensor for a Dicke state of weight `k` into one for weight `r * k`, with an
overall factor `r`. Starting from a periodic W tensor and exchanging the two
physical letters when advantageous gives the square-root order of the minimum
bond dimension for each fixed number of particles or holes.

Project results extending the W-state question in arXiv:quant-ph/0608197,
lines 655–657, to the other Dicke states.
-/

@[expose] public section

open MPTensor Matrix Kraus

namespace MPSTensor

variable {D N k r : ℕ}

namespace Dicke

/-- Update the residue of the number of excitations. -/
def step (u : Fin r) (i : Fin 2) : Fin r :=
  if h : u.val + i.val < r then ⟨_, h⟩ else ⟨0, by omega⟩

/-- The carry to the next digit of the excitation count. -/
def mark (u : Fin r) (i : Fin 2) : Fin 2 :=
  if u.val + i.val < r then 0 else 1

/-- Feed the carry into the given tensor, keeping the residue as a bond label. -/
def cyclicCounter (A : MPSTensor 2 D) (r : ℕ) : MPTensor (Fin 2) (Fin r × Fin D) :=
  fun i ↦ Matrix.of fun p q ↦
    if step p.1 i = q.1 then A (mark p.1 i) p.2 q.2 else 0

private lemma balance (u : Fin r) (i : Fin 2) :
    u.val + (if i = 1 then 1 else 0) =
      (step u i).val + r * (if mark u i = 1 then 1 else 0) := by
  have hi : (if i = 1 then 1 else 0 : ℕ) = i.val := by fin_cases i <;> rfl
  rw [hi]
  by_cases h : u.val + i.val < r <;> simp [step, mark, h]
  omega

/-- Starting from a given residue the counter follows a unique path.
The initial residue plus the number of excitations is the final residue
plus `r` times the number of markers. -/
private lemma eval_counter (A : MPSTensor 2 D) (w : List (Fin 2)) (u : Fin r) :
    ∃ (v : Fin r) (l : List (Fin 2)), l.length = w.length ∧
      u.val + w.count 1 = v.val + r * l.count 1 ∧
      ∀ x (v' : Fin r) y, evalWord (cyclicCounter A r) w (u, x) (v', y) =
        if v = v' then evalWord A l x y else 0 := by
  induction w generalizing u with
  | nil =>
    refine ⟨u, [], rfl, by simp, fun x v y ↦ ?_⟩
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | cons i w ih =>
    obtain ⟨v, l, hl, hc, he⟩ := ih (step u i)
    refine ⟨v, mark u i :: l, by simp [hl], ?_, fun x v' y ↦ ?_⟩
    · have h := balance u i
      simp only [List.count_cons, beq_iff_eq, mul_add]
      omega
    rw [evalWord_cons, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single (step u i)]
    · by_cases hv : v = v' <;> simp [cyclicCounter, he, hv, Matrix.mul_apply]
    · intro z _ hz
      simp [cyclicCounter, Ne.symm hz]
    · simp

private lemma trace_counter (A : MPSTensor 2 D) (hr : 0 < r)
    (h : ∀ σ : Cfg 2 N, mpv A σ = weightIndicator N k σ)
    (σ : Cfg 2 N) (u : Fin r) :
    ∑ x, evalWord (cyclicCounter A r) (List.ofFn σ) (u, x) (u, x) =
      weightIndicator N (r * k) σ := by
  obtain ⟨v, l, hl, hc, he⟩ := eval_counter A (List.ofFn σ) u
  rw [List.length_ofFn] at hl
  have ht : trace (evalWord A l) = if l.count 1 = k then 1 else 0 := by
    subst N
    simpa [mpv, coeff, weightIndicator] using h l.get
  simp only [he, weightIndicator, Finset.sum_ite_irrel, Finset.sum_const_zero]
  change (if v = u then trace (evalWord A l) else 0) = _
  rw [ht]
  by_cases hv : v = u
  · subst v
    have hv' := Nat.add_left_cancel hc
    simp [hv', Nat.mul_right_inj hr.ne']
  · rw [ite_eq_right hv]
    refine (ite_eq_right ?_).symm
    intro hcount
    rw [hcount] at hc
    have heq := congrArg (· % r) hc
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt,
      Nat.mod_eq_of_lt v.isLt] at heq
    exact hv (Fin.ext heq.symm)

end Dicke

/-- On bond coordinates `(u,x)`, the counter records the number of ones modulo
`r` in `u` and passes a one to `A` exactly when the counter wraps. -/
def excitationCounter (A : MPSTensor 2 D) (r : ℕ) : MPSTensor 2 (r * D) :=
  fun i ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv (Dicke.cyclicCounter A r i)

/-- A cyclic counter multiplies both the excitation number and the coefficient
by its size. No root extraction or restriction on `N` is needed for this identity. -/
theorem mpv_excitationCounter (A : MPSTensor 2 D) (hr : 0 < r)
    (h : ∀ σ : Cfg 2 N, mpv A σ = weightIndicator N k σ) (σ : Cfg 2 N) :
    mpv (excitationCounter A r) σ = (r : ℂ) * weightIndicator N (r * k) σ := by
  unfold excitationCounter
  rw [mpv_eq, coeff_eq, evalWord_reindex, trace_reindex, trace,
    Fintype.sum_prod_type]
  simp only [diag_apply, Dicke.trace_counter A hr h σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Multiplying the desired excitation count by `r` costs at most a factor `r` in
bond dimension. A uniform scalar on the physical letters absorbs the trace factor. -/
theorem exists_mpv_eq_weightIndicator_mul (A : MPSTensor 2 D) (hN : 0 < N) (hr : 0 < r)
    (h : ∀ σ : Cfg 2 N, mpv A σ = weightIndicator N k σ) :
    ∃ B : MPSTensor 2 (r * D), ∀ σ : Cfg 2 N, mpv B σ = weightIndicator N (r * k) σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r : ℂ)⁻¹ hN
  refine ⟨fun i ↦ z • excitationCounter A r i, fun σ ↦ ?_⟩
  rw [mpv_smul, hz, mpv_excitationCounter A hr h, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr hr.ne'

/-- The least bond dimension representing the exact weight-`k` Dicke state on a ring. -/
noncomputable def periodicDickeBond (N k : ℕ) : ℕ :=
  sInf {D : ℕ | ∃ A : MPSTensor 2 D, ∀ σ : Cfg 2 N, mpv A σ = weightIndicator N k σ}

/-- The counter can count particles or vacancies. Choose the smaller number. -/
theorem exists_mpv_eq_weightIndicator_of_isPeriodicWState (hk : 0 < k) (hkN : k < N)
    {A : MPSTensor 2 D} (hA : IsPeriodicWState A N) :
    ∃ B : MPSTensor 2 (min k (N - k) * D), ∀ σ : Cfg 2 N, mpv B σ = weightIndicator N k σ := by
  have lift (r : ℕ) (hr : 0 < r) :
      ∃ B : MPSTensor 2 (r * D), ∀ σ : Cfg 2 N, mpv B σ = weightIndicator N r σ := by
    simpa only [mul_one] using exists_mpv_eq_weightIndicator_mul A (hk.trans hkN) hr (k := 1) hA
  rcases le_total k (N - k) with h | h
  · rw [min_eq_left h]
    exact lift _ hk
  rw [min_eq_right h]
  obtain ⟨B, hB⟩ := lift (N - k) (by omega)
  refine ⟨fun i ↦ B i.rev, fun σ ↦ ?_⟩
  simpa only [one_mul, Nat.sub_sub_self hkN.le] using
    mpv_rev_of_mpv_eq_smul_weightIndicator (A := B) (c := 1) (Nat.sub_le N k)
      (fun τ ↦ by rw [one_mul, hB]) σ

/-- **Two-sided bounds for Dicke states.** The lower bound applies to all tensors.
The smaller of the commuting construction and the cyclic counter gives the upper
bound. In particular the dimension is of order `√N` for fixed positive weight. -/
theorem periodicDickeBond_bounds (hk : 0 < k) (hkN : k < N) :
    (∃ A : MPSTensor 2 (periodicDickeBond N k),
      ∀ σ : Cfg 2 N, mpv A σ = weightIndicator N k σ) ∧
    (max k (N - k)).sqrt + 1 ≤ periodicDickeBond N k ∧
    periodicDickeBond N k ≤ min (max k (N - k) + 1) (min k (N - k) * periodicWBond N) := by
  obtain ⟨W, hW⟩ := exists_isPeriodicWState_periodicWBond (hk.trans hkN)
  obtain ⟨A, hA⟩ := exists_mpv_eq_weightIndicator_of_isPeriodicWState hk hkN hW
  let S := {d : ℕ | ∃ B : MPSTensor 2 d, ∀ σ : Cfg 2 N, mpv B σ = weightIndicator N k σ}
  have hmem : min k (N - k) * periodicWBond N ∈ S := ⟨A, hA⟩
  have hmin : periodicDickeBond N k ∈ S := Nat.sInf_mem (s := S) ⟨_, hmem⟩
  refine ⟨hmin, ?_, le_min ?_ (Nat.sInf_le hmem)⟩
  · obtain ⟨B, hB⟩ := hmin
    apply Nat.sqrt_lt.mpr
    rw [← sq]
    exact max_lt_sq_of_mpv_eq_smul_weightIndicator (A := B) hk hkN one_ne_zero
      (fun σ ↦ by rw [hB, one_mul])
  · obtain ⟨B, -, hB⟩ := (exists_commuting_mpv_eq_smul_weightIndicator_iff hk hkN
      (one_ne_zero : (1 : ℂ) ≠ 0)).mpr (Nat.lt_succ_self _)
    exact Nat.sInf_le (s := S) ⟨B, fun σ ↦ by rw [hB, one_mul]⟩

end MPSTensor
