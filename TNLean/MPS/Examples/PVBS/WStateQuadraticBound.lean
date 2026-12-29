/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePeriodic
public import TNLean.MPS.Tensor.Words.Defect
import QICLean.Kraus.Blocking

/-!
# Square-root lower bounds for periodic W and Dicke states

For a periodic representation of a nonzero multiple of the W state, the number of
sites is at most the square of the bond dimension. More generally, a Dicke state with
`k` excitations on `N` sites, `0 < k < N`, requires `max k (N - k) < D²`.
Only the amplitude of the contiguous block of excitations and the absence of higher
weights are needed to bound `N - k`.

These are project results on the question in arXiv:quant-ph/0608197, lines 655–657,
and arXiv:2011.12127, Appendix A, line 2362.
-/

@[expose] public section

open MPTensor Kraus Matrix

namespace MPSTensor

variable {D N k : ℕ} {A : MPSTensor 2 D}

private lemma exists_cfg_of_length (w : List (Fin 2)) (hw : w.length = N) :
    ∃ σ : Cfg 2 N, List.ofFn σ = w := by
  subst N
  exact ⟨w.get, List.ofFn_get w⟩

/-- The amplitudes of the ordered words of a Dicke state are concentrated
at a single weight. -/
theorem trace_pow_mul_pow_of_mpv_eq_smul_weightIndicator {c : ℂ}
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * weightIndicator N k σ) {m : ℕ} (hm : m ≤ N) :
    trace (A 1 ^ m * A 0 ^ (N - m)) = if m = k then c else 0 := by
  let v := List.replicate m (1 : Fin 2) ++ List.replicate (N - m) 0
  have hv : v.length = N := by simp [v, Nat.add_sub_of_le hm]
  obtain ⟨σ, hσ⟩ := exists_cfg_of_length v hv
  have ht := h σ
  rw [mpv_eq, coeff_eq, weightIndicator, hσ] at ht
  simpa [v, evalWord_append, evalWord_replicate, List.count_replicate, mul_ite] using ht

/-- Swapping the two letters of a Dicke representation exchanges particles
and vacancies. -/
theorem mpv_rev_of_mpv_eq_smul_weightIndicator {c : ℂ} (hk : k ≤ N)
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * weightIndicator N k σ) (σ : Cfg 2 N) :
    mpv (fun i ↦ A i.rev) σ = c * weightIndicator N (N - k) σ := by
  have hcount (w : List (Fin 2)) : (w.map Fin.rev).count 1 + w.count 1 = w.length := by
    induction w with
    | nil => rfl
    | cons i w ih => fin_cases i <;> simp <;> omega
  have ht := h (Fin.rev ∘ σ)
  rw [mpv_eq, coeff_eq, weightIndicator, ← List.map_ofFn] at ht
  rw [show mpv (fun i ↦ A i.rev) σ = mpv A (Fin.rev ∘ σ) from
    mpv_reindexPhysical Fin.rev A σ, mpv_eq, coeff_eq, ← List.map_ofFn, ht, weightIndicator]
  have hsum := hcount (List.ofFn σ)
  rw [List.length_ofFn] at hsum
  split_ifs <;> first | rfl | omega

/-- A nonzero amplitude on `1^k 0^(N-k)` and vanishing amplitudes above weight `k`
force `N - k < D²`. Weights below `k` are unrestricted. -/
theorem sub_lt_sq_of_weight_le (hk : 0 < k) (hkN : k ≤ N)
    (hne : trace (A 1 ^ k * A 0 ^ (N - k)) ≠ 0)
    (hzero : ∀ σ : Cfg 2 N, k < (List.ofFn σ).count 1 → mpv A σ = 0) :
    N - k < D ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply lt_sq_of_trace_evalWord_eq_zero A 0 1 (List.replicate j 1)
  · rwa [← List.replicate_succ, evalWord_replicate]
  intro w hw
  let v := (1 :: w) ++ List.replicate (j + 1) 1 ++
    List.replicate (N - (j + 1) - (w.length + 1)) 0
  have hv : v.length = N := by
    simp only [v, List.length_append, List.length_cons, List.length_replicate]
    omega
  obtain ⟨σ, hσ⟩ := exists_cfg_of_length v hv
  have hc : j + 1 < (List.ofFn σ).count 1 := by
    simp [hσ, v, List.count_replicate]
  have htrace := hzero σ hc
  rw [mpv_eq, coeff_eq, hσ] at htrace
  rw [← List.replicate_succ]
  simpa only [v, evalWord_append, evalWord_cons, evalWord_replicate] using htrace

/-- The length of the unexcited interval of a periodic Dicke state is less than `D²`. -/
theorem sub_lt_sq_of_mpv_eq_smul_weightIndicator (hk : 0 < k) (hkN : k ≤ N)
    {c : ℂ} (hc : c ≠ 0) (h : ∀ σ : Cfg 2 N, mpv A σ = c * weightIndicator N k σ) :
    N - k < D ^ 2 := by
  apply sub_lt_sq_of_weight_le (A := A) hk hkN
  · rwa [trace_pow_mul_pow_of_mpv_eq_smul_weightIndicator h hkN, ite_eq_left rfl]
  · intro σ hσ
    rw [h, weightIndicator, ite_eq_right hσ.ne', mul_zero]

/-- Both the number of excitations and the number of vacancies are strictly less than
`D²` for a nontrivial periodic Dicke state. -/
theorem max_lt_sq_of_mpv_eq_smul_weightIndicator (hk : 0 < k) (hkN : k < N)
    {c : ℂ} (hc : c ≠ 0) (h : ∀ σ : Cfg 2 N, mpv A σ = c * weightIndicator N k σ) :
    max k (N - k) < D ^ 2 := by
  refine max_lt ?_ (sub_lt_sq_of_mpv_eq_smul_weightIndicator hk hkN.le hc h)
  simpa [Nat.sub_sub_self hkN.le] using
    sub_lt_sq_of_mpv_eq_smul_weightIndicator (by omega) (Nat.sub_le N k) hc
      (mpv_rev_of_mpv_eq_smul_weightIndicator hkN.le h)

/-- An exact periodic representation of a nonzero multiple of the \(N\)-site W state
requires \(D^2 \ge N\), including at composite lengths and for singular letters. -/
theorem le_sq_of_mpv_eq_smul_wIndicator (A : MPSTensor 2 D) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) : N ≤ D ^ 2 := by
  by_cases hn : 0 < N
  · exact Nat.le_of_pred_lt (sub_lt_sq_of_mpv_eq_smul_weightIndicator Nat.one_pos hn hc h)
  · omega

/-- The single-length W-state bound for the unnormalized amplitudes of
Cirac et al., arXiv:2011.12127, Appendix A, equation (A3). -/
theorem le_sq_of_isPeriodicWState (A : MPSTensor 2 D) (h : IsPeriodicWState A N) : N ≤ D ^ 2 :=
  le_sq_of_mpv_eq_smul_wIndicator A one_ne_zero fun σ ↦ (h σ).trans (one_mul _).symm

end MPSTensor
