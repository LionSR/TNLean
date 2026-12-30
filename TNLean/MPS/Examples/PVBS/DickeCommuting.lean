/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateQuadraticBound
import TNLean.MPS.Examples.PVBS.DickeMoments
import TNLean.MPS.Examples.DiagonalRepresentations
import TNLean.MPS.Examples.CommutingRepresentations
import TNLean.MPS.Tensor.Words.ScaledNormality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact commuting bond dimension of the Dicke states

If the two matrices commute, the minimum bond dimension of a nontrivial
weight-`k` Dicke state is `max k (N - k) + 1`. Non-diagonal Jordan blocks
cannot improve it. In particular, the minimum commuting dimension of the
W state is exactly `N`, in contrast to the square-root growth without this
restriction. Project strengthening of arXiv:quant-ph/0608197, lines 2163–2170.
-/

@[expose] public section

open MPTensor Matrix

namespace MPSTensor

variable {N k D : ℕ} {c : ℂ}

private lemma sub_lt_of_diagonal {a : Fin 2 → Fin D → ℂ} (hk : 0 < k) (hkN : k ≤ N)
    (hc : c ≠ 0) (h : ∀ σ : Cfg 2 N, mpv (fun i ↦ diagonal (a i)) σ =
      c * weightIndicator N k σ) : N - k < D := by
  have he (m : ℕ) (hm : m ≤ N) :
      ∑ i, (1 : ℂ) * (a 1 i ^ m * a 0 i ^ (N - m)) = if m = k then c else 0 := by
    simpa only [diagonal_pow, diagonal_mul_diagonal, trace_diagonal, Pi.pow_apply, one_mul]
      using trace_pow_mul_pow_of_mpv_eq_smul_weightIndicator h hm
  rw [← Fintype.card_fin D]
  apply sub_lt_card_of_sum_pow_mul_pow (fun _ ↦ 1) (a 0) (a 1) hk hkN
  · rwa [he k hkN, ite_eq_left rfl]
  · intro m hm hN
    rw [he m hN, ite_eq_right hm.ne']

/-- **Exact commuting dimension.** For any nonzero multiple of the Dicke state
with `0 < k < N`, commuting matrices of dimension `D` exist precisely when
`D > max k (N-k)`. -/
theorem exists_commuting_mpv_eq_smul_weightIndicator_iff
    (hk : 0 < k) (hkN : k < N) (hc : c ≠ 0) :
    (∃ A : MPSTensor 2 D, Commute (A 0) (A 1) ∧
      ∀ σ : Cfg 2 N, mpv A σ = c * weightIndicator N k σ) ↔ max k (N - k) < D := by
  constructor
  · rintro ⟨A, hA, h⟩
    have hcomm (i j : Fin 2) : Commute (A i) (A j) := by
      fin_cases i <;> fin_cases j <;> first | exact Commute.refl _ | exact hA | exact hA.symm
    obtain ⟨a, ha⟩ := exists_diagonal_sameMPV_of_commute A hcomm
    have hd (σ : Cfg 2 N) : mpv (fun i ↦ diagonal (a i)) σ = c * weightIndicator N k σ :=
      (ha N σ).symm.trans (h σ)
    refine max_lt ?_ (sub_lt_of_diagonal hk hkN.le hc hd)
    simpa [Nat.sub_sub_self hkN.le] using
      sub_lt_of_diagonal (a := fun i ↦ a i.rev) (by omega) (Nat.sub_le N k) hc
        (mpv_rev_of_mpv_eq_smul_weightIndicator hkN.le hd)
  · intro hD
    obtain ⟨a, ha⟩ := exists_mpv_diagonal_weightIndicator (hk.trans hkN) hD
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (hk.trans hkN)
    refine ⟨fun i ↦ z • diagonal (a i), ?_, fun σ ↦ ?_⟩
    · change z • diagonal (a 0) * z • diagonal (a 1) = z • diagonal (a 1) * z • diagonal (a 0)
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
      simp only [diagonal_mul_diagonal, mul_comm]
    · rw [mpv_smul, hz, ha]

/-- The exact commuting dimension of the W state is the number of sites.
Thus the `N+1` diagonal construction of PGVWC07, lines 2163–2170, has one
redundant coordinate. -/
theorem exists_commuting_isPeriodicWState_iff (hN : 0 < N) :
    (∃ A : MPSTensor 2 D, Commute (A 0) (A 1) ∧ IsPeriodicWState A N) ↔ N ≤ D := by
  by_cases h : N = 1
  · subst N
    constructor
    · rintro ⟨A, -, hA⟩
      have := le_sq_of_isPeriodicWState A hA
      by_contra! hD
      simp [show D = 0 by omega] at this
    · intro hD
      let A : MPSTensor 2 D := fun i ↦ if i = 1 then (D : ℂ)⁻¹ • 1 else 0
      refine ⟨A, by simp [A], fun σ ↦ ?_⟩
      rw [mpv_eq, coeff_eq, wIndicator_apply, List.ofFn_succ, List.ofFn_zero]
      generalize σ 0 = i
      have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      fin_cases i <;> simp [A, trace_smul, hd]
  have he := exists_commuting_mpv_eq_smul_weightIndicator_iff (D := D) Nat.one_pos
    (show 1 < N by omega) (one_ne_zero : (1 : ℂ) ≠ 0)
  simpa only [one_mul, IsPeriodicWState, wIndicator, show max 1 (N - 1) < D ↔ N ≤ D by omega]
    using he

end MPSTensor
