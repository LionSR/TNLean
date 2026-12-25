/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePeriodic
import QICLean.Kraus.Blocking
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Translation-invariant matrix product representations of the W state with bond dimension two

The W state on `N` sites has a translation-invariant matrix product representation with periodic
boundary conditions and bond dimension two for `N = 1, 2, 3`, and for no other `N`.

Diagonalize `A⁰`, with eigenvalues `λ` and `μ`; since `tr (A⁰)^N = 0` and `(A⁰)^{N-1} ≠ 0`, they are
different and nonzero, and after rescaling `μ = 1` and `λ^N = -1`. If `N ≥ 4`, the vanishing of the
amplitudes with two and three excitations contradicts the one with a single excitation.

**Local fix (short chains):** the source says that there is no representation with `D = 2` that has
the translation symmetry. This holds for `N ≥ 4` only; see
`docs/paper-gaps/pgvwc07_w_state_bond_dimension_two.tex`.

## References

* [Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, lines 385–396]
-/

@[expose] public section

open Kraus (evalWord evalWord_cons evalWord_nil evalWord_append evalWord_replicate)
open Matrix MPTensor

namespace MPSTensor

/-- The conditions on the amplitudes that the proof uses; they do not change under a change of basis
of the bond space and under rescaling of the two matrices together. -/
private structure IsWLike (A B : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) : Prop where
  vacuum : (A ^ N).trace = 0
  single : (B * A ^ (N - 1)).trace ≠ 0
  double (k m : ℕ) (h : k + m + 2 = N) : (B * A ^ k * B * A ^ m).trace = 0
  triple (m : ℕ) (h : m + 3 = N) : (B * B * B * A ^ m).trace = 0
  split (m : ℕ) (h : m + 5 = N) : (A * B * A * B * B * A ^ m).trace = 0

private lemma IsPeriodicWState.trace_evalWord {A : MPSTensor 2 2} {N : ℕ}
    (h : IsPeriodicWState A N) (w : List (Fin 2)) (hw : w.length = N) :
    (evalWord A w).trace = if w.count 1 = 1 then 1 else 0 := by
  subst hw
  have := h w.get
  rwa [mpv_eq, coeff_eq, wIndicator_apply, List.ofFn_get] at this

private lemma IsPeriodicWState.isWLike {A : MPSTensor 2 2} {N : ℕ} (hN : 1 ≤ N)
    (h : IsPeriodicWState A N) : IsWLike (A 0) (A 1) N where
  vacuum := trace_pow_eq_zero_of_isPeriodicWState h
  single := by
    have := h.trace_evalWord (1 :: List.replicate (N - 1) 0) (by simp; omega)
    simp [List.count_replicate, evalWord_cons, evalWord_replicate] at this
    simp [this]
  double k m hk := by
    have := h.trace_evalWord (1 :: List.replicate k 0 ++ 1 :: List.replicate m 0) (by simp; omega)
    simpa [List.count_replicate, evalWord_cons, evalWord_append, evalWord_replicate, mul_assoc]
      using this
  triple m hm := by
    have := h.trace_evalWord (1 :: 1 :: 1 :: List.replicate m 0) (by simp; omega)
    simpa [List.count_replicate, evalWord_cons, evalWord_replicate, mul_assoc] using this
  split m hm := by
    have := h.trace_evalWord (0 :: 1 :: 0 :: 1 :: 1 :: List.replicate m 0) (by simp; omega)
    simpa [List.count_replicate, evalWord_cons, evalWord_replicate, mul_assoc] using this

private lemma IsWLike.conj {A B A' B' P : Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ} (h : IsWLike A B N)
    (hP : IsUnit P.det) (hA : A * P = P * A') (hB : B * P = P * B') : IsWLike A' B' N := by
  have hpow (k : ℕ) : A ^ k * P = P * A' ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hA, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have htr {W W' : Matrix (Fin 2) (Fin 2) ℂ} (hW : W * P = P * W') : W.trace = W'.trace := by
    rw [← trace_conj' ((isUnit_iff_isUnit_det P).mpr hP) W, mul_assoc, hW, ← mul_assoc,
      nonsing_inv_mul _ hP, one_mul]
  have hmul {W W' X X' : Matrix (Fin 2) (Fin 2) ℂ} (hW : W * P = P * W') (hX : X * P = P * X') :
      (W * X) * P = P * (W' * X') := by rw [mul_assoc, hX, ← mul_assoc, hW, mul_assoc]
  exact {
    vacuum := (htr (hpow N)).symm.trans h.vacuum
    single := fun h0 ↦ h.single ((htr (hmul hB (hpow _))).trans h0)
    double := fun k m hk ↦
      (htr (hmul (hmul (hmul hB (hpow k)) hB) (hpow m))).symm.trans (h.double k m hk)
    triple := fun m hm ↦ (htr (hmul (hmul (hmul hB hB) hB) (hpow m))).symm.trans (h.triple m hm)
    split := fun m hm ↦ (htr (hmul (hmul (hmul (hmul (hmul hA hB) hA) hB) hB) (hpow m))).symm.trans
      (h.split m hm) }

private lemma IsWLike.of_smul {A B : Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ} {t : ℂ} (ht : t ≠ 0)
    (h : IsWLike (t • A) B N) : IsWLike A B N where
  vacuum := by simpa [smul_pow, ht] using h.vacuum
  single := fun h0 ↦ h.single (by simp [smul_pow, h0])
  double k m hk := by simpa [smul_pow, ht] using h.double k m hk
  triple m hm := by simpa [smul_pow, ht] using h.triple m hm
  split m hm := by simpa [smul_pow, ht] using h.split m hm

/-- The core of the proof, with `A⁰` diagonal. -/
private lemma not_isWLike_diagonal {N : ℕ} (hN : 4 ≤ N) (r a b c e : ℂ) :
    ¬ IsWLike (diagonal ![r, 1]) !![a, b; c, e] N := by
  intro h
  have hpow (k : ℕ) : (diagonal ![r, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ k = !![r ^ k, 0; 0, 1] := by
    rw [diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : r ^ N = -1 := by
    have := h.vacuum
    rw [hpow, trace_fin_two_of] at this
    exact eq_neg_of_add_eq_zero_left this
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h0
    norm_num at h0
  have h1 : a * r ^ (N - 1) + e ≠ 0 := by
    have := h.single
    rwa [hpow, mul_fin_two, trace_fin_two_of, mul_zero, add_zero, mul_zero, zero_add, mul_one]
      at this
  have h2 (k m : ℕ) (hk : k + m + 2 = N) :
      a ^ 2 * r ^ (k + m) + e ^ 2 + b * c * (r ^ k + r ^ m) = 0 := by
    have := h.double k m hk
    simp only [hpow, mul_fin_two, trace_fin_two_of] at this
    linear_combination this
  have h3 : r ^ (N - 3) * (a ^ 3 + 2 * a * (b * c) + e * (b * c)) +
      (e ^ 3 + 2 * e * (b * c) + a * (b * c)) = 0 := by
    have := h.triple (N - 3) (by omega)
    simp only [hpow, mul_fin_two, trace_fin_two_of] at this
    linear_combination this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 3 = n + 1 by omega]
    at h1 h3
  have hk0 := h2 0 (n + 2) (by omega)
  have hk1 := h2 1 (n + 1) (by omega)
  have hk2 := h2 2 n (by omega)
  -- the case of commuting off-diagonal parts
  have hbc : b * c ≠ 0 := by
    intro hbc
    rw [hbc] at hk0 h3
    have e2 : a ^ 2 = r ^ 2 * e ^ 2 := by linear_combination (-r ^ 2) * hk0 + a ^ 2 * h0
    have e3 : a ^ 3 = r ^ 3 * e ^ 3 := by linear_combination (-r ^ 3) * h3 + a ^ 3 * h0
    have e1 : a = r * e := by
      rcases eq_or_ne e 0 with rfl | he
      · simpa using e2
      · refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 he)) ?_
        linear_combination e3 - a * e2
    exact h1 (by rw [e1]; linear_combination e * h0)
  have hr1 : r ≠ 1 := by
    rintro rfl
    norm_num at h0
  have hrn : r ^ (n + 1) = 1 := by
    have : b * c * ((r - 1) * (r ^ (n + 1) - 1)) = 0 := by linear_combination hk0 - hk1
    simpa [hbc, sub_eq_zero, hr1] using this
  have hr3 : r ^ 3 = -1 := by linear_combination h0 - r ^ 3 * hrn
  have hr2 : r = -1 := by
    by_contra hne
    have : b * c * (r * (r + 1)) = 0 := by
      linear_combination r * hk0 - r * hk2 + b * c * hr3 + b * c * (1 - r ^ 2) * hrn
    simp [hbc, hr, add_eq_zero_iff_eq_neg, hne] at this
  subst hr2
  have hn : (-1 : ℂ) ^ n = -1 := by linear_combination -hrn
  have h4 : a = e := by
    have h5 : (a - e) * (a + e) = 0 := by linear_combination -hk0 + (a ^ 2 + b * c) * hn
    have h6 : a + e ≠ 0 := fun h6 ↦ h1 (by linear_combination h6 - a * hn)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right h6)
  subst h4
  have ha : a ≠ 0 := by
    rintro rfl
    exact h1 (by simp)
  have h7 : a ^ 2 = -3 * (b * c) := by
    refine mul_left_cancel₀ ha ?_
    linear_combination (h3 - (a ^ 3 + 3 * a * (b * c)) * hrn) / 2
  have h8 : a ^ 2 = b * c := by
    rcases n with _ | n
    · norm_num at hn
    have := h.split n (by omega)
    have hn' : (-1 : ℂ) ^ n = 1 := by linear_combination -hn
    rw [hpow, hn', ← pow_one (diagonal _), hpow] at this
    simp only [mul_fin_two, trace_fin_two_of] at this
    refine mul_left_cancel₀ ha ?_
    linear_combination this / 2
  exact hbc (by linear_combination (h7 - h8) / 4)

private lemma trace_pow_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) {l m : ℂ} (ht : A.trace = l + m)
    (hd : A.det = l * m) (k : ℕ) : (A ^ k).trace = l ^ k + m ^ k := by
  have h2 : A * A = (l + m) • A - (l * m) • 1 := by
    rw [← ht, ← hd, trace_fin_two, det_fin_two]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  induction k using Nat.twoStepInduction with
  | zero => rw [pow_zero, pow_zero, pow_zero, trace_one, Fintype.card_fin]; norm_num
  | one => simpa using ht
  | more k h0 h1 =>
    have h3 : A ^ (k + 2) = (l + m) • A ^ (k + 1) - (l * m) • A ^ k := by
      rw [pow_add, pow_two, h2, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ]
    rw [h3, trace_sub, trace_smul, trace_smul, h0, h1]
    simp only [smul_eq_mul]
    ring

/-- The W state on `N ≥ 4` sites has no translation-invariant representation with bond dimension
two. Source: PGVWC07, lines 392–396. -/
theorem not_isPeriodicWState_two {N : ℕ} (hN : 4 ≤ N) (A : MPSTensor 2 2) :
    ¬ IsPeriodicWState A N := by
  intro hA
  have h := hA.isWLike (by omega)
  generalize A 0 = A₀ at h
  generalize A 1 = B at h
  -- the eigenvalues
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 - A₀.trace * l + A₀.det = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A₀.trace ^ 2 - 4 * A₀.det) two_pos
    exact ⟨(A₀.trace + s) / 2, by linear_combination hs / 4⟩
  obtain ⟨m, ht⟩ : ∃ m, A₀.trace = l + m := ⟨A₀.trace - l, by ring⟩
  have hd : A₀.det = l * m := by linear_combination hl + l * ht
  have hsum : l ^ N + m ^ N = 0 := by rw [← trace_pow_fin_two A₀ ht hd]; exact h.vacuum
  have hnil : ¬ (l = 0 ∧ m = 0) := by
    rintro ⟨rfl, rfl⟩
    have h2 : A₀ ^ 2 = 0 := by
      rw [det_fin_two, mul_zero] at hd
      rw [trace_fin_two, add_zero] at ht
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply]
      · linear_combination A₀ 0 0 * ht - hd
      · linear_combination A₀ 0 1 * ht
      · linear_combination A₀ 1 0 * ht
      · linear_combination A₀ 1 1 * ht - hd
    refine h.single ?_
    rw [show N - 1 = 2 + (N - 3) by omega, pow_add, h2]
    simp
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), add_zero] at hsum
    exact hnil ⟨eq_zero_of_pow_eq_zero hsum, rfl⟩
  have hlm : l ≠ m := by
    rintro rfl
    have : (2 : ℂ) * l ^ N = 0 := by linear_combination hsum
    simp [hm] at this
  -- a basis of eigenvectors
  have hdet (x : ℂ) (hx : x ^ 2 - (l + m) * x + l * m = 0) : ∃ v ≠ 0, A₀ *ᵥ v = x • v := by
    obtain ⟨v, hv, h0⟩ := (exists_mulVec_eq_zero_iff (M := A₀ - x • 1)).mpr (by
      rw [det_fin_two] at hd ⊢
      rw [trace_fin_two] at ht
      simp
      linear_combination hx + hd - x * ht)
    exact ⟨v, hv, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0⟩
  obtain ⟨v, hv, hAv⟩ := hdet l (by ring)
  obtain ⟨w, hw, hAw⟩ := hdet m (by ring)
  let P : Matrix (Fin 2) (Fin 2) ℂ := of fun i ↦ ![v i, w i]
  have hP : P.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hPx⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have e1 : x 0 • v + x 1 • w = 0 := by
      ext i
      have := congrFun hPx i
      simpa [P, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
    have e2 : (x 0 * l) • v + (x 1 * m) • w = 0 := by
      have := congrArg (A₀ *ᵥ ·) e1
      simpa [mulVec_add, mulVec_smul, hAv, hAw, smul_smul] using this
    have e3 : (x 0 * (l - m)) • v = 0 := by
      have : (x 0 * (l - m)) • v = ((x 0 * l) • v + (x 1 * m) • w) - m • (x 0 • v + x 1 • w) := by
        module
      rw [this, e1, e2, smul_zero, sub_zero]
    have e4 : x 0 = 0 := by simpa [hv, sub_eq_zero, hlm] using e3
    have e5 : x 1 = 0 := by simpa [e4, hw] using e1
    exact hx (by ext i; fin_cases i <;> assumption)
  have hPu : IsUnit P.det := hP.isUnit
  have hAP : A₀ * P = P * (m • diagonal ![l / m, 1]) := by
    ext i j
    have e1 := congrFun hAv i
    have e2 := congrFun hAw i
    fin_cases j
    · simpa [P, Matrix.mul_apply, mulVec, dotProduct, mul_div_cancel₀ _ hm, mul_comm] using e1
    · simpa [P, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using e2
  have hBP : B * P = P * (P⁻¹ * B * P) := by
    rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hPu, one_mul]
  have h' := (h.conj hPu hAP hBP).of_smul hm
  rw [eta_fin_two (P⁻¹ * B * P)] at h'
  exact not_isWLike_diagonal hN _ _ _ _ _ h'

/-- The tensors of the representations on two and on three sites. -/
private lemma exists_isPeriodicWState_two_of_le {N : ℕ} (h1 : 1 ≤ N) (h3 : N ≤ 3) :
    ∃ A : MPSTensor 2 2, IsPeriodicWState A N := by
  obtain rfl | rfl | rfl : N = 1 ∨ N = 2 ∨ N = 3 := by omega
  · refine ⟨![0, !![1, 0; 0, 0]], fun σ ↦ ?_⟩
    rw [mpv_eq, coeff_eq, wIndicator_apply]
    generalize h0 : σ 0 = i
    fin_cases i <;> simp [List.ofFn_succ, h0, evalWord_cons, trace_fin_two]
  · refine ⟨![!![0, 1; 0, 0], !![0, 0; 1, 0]], fun σ ↦ ?_⟩
    rw [mpv_eq, coeff_eq, wIndicator_apply]
    generalize h0 : σ 0 = i
    generalize h1 : σ 1 = j
    fin_cases i <;> fin_cases j <;>
      simp [List.ofFn_succ, h0, h1, evalWord_cons, trace_fin_two]
  · refine ⟨![!![1, 0; 0, -1], !![1 / 2, 1; -1 / 12, 1 / 2]], fun σ ↦ ?_⟩
    rw [mpv_eq, coeff_eq, wIndicator_apply]
    generalize h0 : σ 0 = i
    generalize h1 : σ 1 = j
    generalize h2 : σ 2 = k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [List.ofFn_succ, h0, h1, h2, evalWord_cons, trace_fin_two] <;> norm_num

/-- **The W state and bond dimension two.** The W state on `N` sites has a translation-invariant
representation with periodic boundary conditions and bond dimension two if and only if
`1 ≤ N ≤ 3`. Source: PGVWC07, lines 392–396, where it is said that there is none. -/
theorem exists_isPeriodicWState_two_iff {N : ℕ} :
    (∃ A : MPSTensor 2 2, IsPeriodicWState A N) ↔ 1 ≤ N ∧ N ≤ 3 := by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨?_, ?_⟩, fun h ↦ exists_isPeriodicWState_two_of_le h.1 h.2⟩
  · rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    simpa using trace_pow_eq_zero_of_isPeriodicWState hA
  · by_contra h
    exact not_isPeriodicWState_two (by omega) A hA

end MPSTensor
