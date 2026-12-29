/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.LowerBound
import TNLean.MPS.Examples.Dicke.Clock
import TNLean.MPS.Examples.Dicke.Delay
import TNLean.MPS.Tensor.Words.Basic
import QICLean.Algebra.Matrix.MatrixReindex
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A local excitation forces a growing periodic bond

Suppose a covector on \(m\) sites kills the background matrices \(A\) but maps a
given state to a nonzero open-boundary state of \(A\) on the remaining sites.
Contract the unmarked sites against the complex conjugate of the background.
Use a counter to ensure that marked blocks do not overlap. A single mark then has
a strictly positive amplitude and two or more marks give zero. The vacuum amplitude
does not matter. The one-site translation symmetry is preserved at every length.
-/

@[expose] public section

noncomputable section

open MPTensor
open scoped Kronecker ComplexConjugate

namespace MPSTensor

variable {d D R N n m : ℕ}

/-- The vacuum amplitude of a W state can be changed arbitrarily. It is enough to test
words starting with a mark because the trace is cyclic. -/
theorem le_sq_of_single_mark (T : MPSTensor 2 R) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ w : List (Fin 2), w.length + 1 = N →
      (Kraus.evalWord T (1 :: w)).trace = if w.count 1 = 0 then c else 0) :
    N ≤ R ^ 2 := by
  let f : ℕ → ℂ := fun k ↦ if k = 0 then (T 0 ^ N).trace else if k = 1 then c else 0
  refine Nat.lt_succ_iff.mp (length_lt_sq_add_of_excitation_cutoff (r := 1) T f ?_
    (fun k hk _ ↦ by simp [f, show k ≠ 0 by omega, hk.ne']) one_pos hN (by simpa [f] using hc))
  intro σ
  rw [mpv_eq, coeff_eq]
  have hw : (List.ofFn σ).length = N := List.length_ofFn
  generalize List.ofFn σ = w at *
  by_cases hz : w.count 1 = 0
  · rw [evalWord_eq_pow_of_count_one_eq_zero _ w hz, hw]
    simp [f, hz]
  obtain ⟨u, v, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (Nat.pos_of_ne_zero hz))
  rw [Kraus.evalWord_append, Matrix.trace_mul_comm, ← Kraus.evalWord_append, List.cons_append,
    h _ (by simp only [List.length_append, List.length_cons] at *; omega)]
  unfold f
  rw [ite_eq_right hz, List.count_append, List.count_append, List.count_cons_self]
  simp only [show v.count 1 + u.count 1 = 0 ↔ u.count 1 + (v.count 1 + 1) = 1 by omega]

namespace Dicke

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

/-- Contraction on ordinary sites with the conjugate background. -/
private def idle (T : MPSTensor d R) (A : MPSTensor d D) :
    Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
  ∑ i, T i ⊗ₖ (A i).map conj

/-- The square of the norm of the open-boundary state. -/
private def signal (A : MPSTensor d D) (C : Mat D) (n : ℕ) : ℝ :=
  ∑ σ : Fin n → Fin d, Complex.normSq (C * Kraus.evalWord A (List.ofFn σ)).trace

private lemma signal_succ (A : MPSTensor d D) (C : Mat D) (n : ℕ) :
    signal A C (n + 1) = ∑ i, signal A (C * A i) n := by
  unfold signal
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, Fin.consEquiv, mul_assoc]

/-- After the first mark, the remaining open chain is exactly the background. -/
private def reads (T : MPSTensor d R) (A : MPSTensor d D) (X : Mat R) (C : Mat D) (n : ℕ) :=
  ∀ u : List (Fin d), u.length = n →
    (X * Kraus.evalWord T u).trace = (C * Kraus.evalWord A u).trace

private lemma reads_cons {T : MPSTensor d R} {A : MPSTensor d D} {X : Mat R} {C : Mat D}
    (h : reads T A X C (n + 1)) (i : Fin d) : reads T A (X * T i) (C * A i) n := by
  intro u hu
  simpa only [Kraus.evalWord_cons, mul_assoc] using h (i :: u) (by simp [hu])

private lemma trace_idle {T : MPSTensor d R} {A : MPSTensor d D} {X : Mat R} {C : Mat D}
    (h : reads T A X C n) :
    (X ⊗ₖ C.map conj * idle T A ^ n).trace = (signal A C n : ℂ) := by
  induction n generalizing X C with
  | zero =>
    have ht : X.trace = C.trace := by simpa using h [] rfl
    rw [pow_zero, mul_one, Matrix.trace_kronecker, ht, ← AddMonoidHom.map_trace, Complex.mul_conj]
    simp [signal]
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, signal_succ, Complex.ofReal_sum]
    unfold idle
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.map_mul]
    exact ih (reads_cons h i)

private def markedBlock (T : MPSTensor d R) (x : (Fin m → Fin d) → ℂ) : Mat R :=
  ∑ u, x u • Kraus.evalWord T (List.ofFn u)

private lemma reads_insert {T : MPSTensor d R} {A : MPSTensor d D} {X : Mat R} {C : Mat D}
    {x : (Fin m → Fin d) → ℂ} (hx : markedBlock A x = 0) (h : reads T A X C (m + n)) :
    reads T A (X * markedBlock T x) 0 n := by
  intro v hv
  have h₀ (u : Fin m → Fin d) :
      (X * Kraus.evalWord T (List.ofFn u) * Kraus.evalWord T v).trace =
        (C * Kraus.evalWord A (List.ofFn u) * Kraus.evalWord A v).trace := by
    simpa only [Kraus.evalWord_append, mul_assoc] using h (List.ofFn u ++ v) (by simp [hv])
  calc
    _ = (C * markedBlock A x * Kraus.evalWord A v).trace := by
      simp only [markedBlock, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, h₀]
    _ = _ := by rw [hx, mul_zero]

variable [NeZero m]

/-- A second disjoint insertion annihilates the chain. Overlaps already have zero
weight by the skip rule. -/
private lemma vanish {T : MPSTensor d R} {A : MPSTensor d D}
    {x : (Fin m → Fin d) → ℂ} (hx : markedBlock A x = 0) (Z : Mat D)
    (w : List (Fin 2)) {X : Mat R} {C : Mat D} (Q : Mat D)
    (h : reads T A X C w.length) (hz : w.count 1 ≠ 0 ∨ C = 0) :
    (X ⊗ₖ Q * Delay.segment m (idle T A) (markedBlock T x ⊗ₖ Z) w).trace = 0 := by
  generalize hl : w.length = k at h
  induction k using Nat.strong_induction_on generalizing w X C Q with
  | ind k ih =>
  subst k
  cases w with
  | nil =>
    have he : C = 0 := hz.resolve_left (by simp)
    have ht : X.trace = 0 := by simpa [he] using h [] rfl
    rw [Delay.segment_nil, mul_one, Matrix.trace_kronecker, ht, zero_mul]
  | cons a w =>
    match a with
    | 0 =>
      rw [Delay.segment_zero, ← mul_assoc]
      unfold idle
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Matrix.mul_kronecker_mul]
      refine ih w.length (by simp) w _ ?_ rfl (reads_cons h i)
      rcases hz with hz | rfl
      · exact Or.inl (by simpa using hz)
      · exact Or.inr (zero_mul _)
    | 1 =>
      rw [Delay.segment_one]
      split
      · rename_i hskip
        rw [← mul_assoc, ← Matrix.mul_kronecker_mul]
        have he : (1 :: w).length = m + (w.drop (m - 1)).length := by
          rw [List.length_cons, List.length_drop]
          have := NeZero.pos m
          omega
        rw [he] at h
        exact ih (w.drop (m - 1)).length (by rw [List.length_cons, List.length_drop]; omega)
          (w.drop (m - 1)) _ (Or.inr rfl) rfl (reads_insert hx h)
      · rw [mul_zero, Matrix.trace_zero]


private lemma segment_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] (E P : Matrix ι ι ℂ)
    (w : List (Fin 2)) (hw : w.count 1 = 0) :
    Delay.segment m E P w = E ^ w.length := by
  induction w with
  | nil => simp [Delay.segment_nil]
  | cons a w ih =>
    match a with
    | 0 => rw [Delay.segment_zero, ih (by simpa using hw), List.length_cons, pow_succ']
    | 1 => simp at hw

/-- The counter starts in its free state immediately before a mark. Once the first
block is consumed, an unmarked suffix gives the squared norm of the residual state. -/
private lemma trace_one {T : MPSTensor d R} {A : MPSTensor d D} {C : Mat D}
    {x : (Fin m → Fin d) → ℂ} (hx : markedBlock A x = 0) (h : reads T A (markedBlock T x) C n)
    (w : List (Fin 2)) (hw : w.length + 1 = m + n) :
    (Kraus.evalWord (Delay.tensor m (idle T A) (markedBlock T x ⊗ₖ C.map conj)) (1 :: w)).trace =
      if w.count 1 = 0 then (signal A C n : ℂ) else 0 := by
  have hm := NeZero.pos m
  have hl : (w.drop (m - 1)).length = n := by rw [List.length_drop]; omega
  have hc : (w.take (m - 1)).count 1 + (w.drop (m - 1)).count 1 = w.count 1 := by
    rw [← List.count_append, List.take_append_drop]
  rw [Delay.trace_one, Delay.segment_one]
  split
  · rename_i hs
    split
    · rename_i hz
      rw [segment_vacuum _ _ _ (by omega), hl, trace_idle h]
    · rename_i hz
      rw [← hl] at h
      exact vanish hx _ _ _ h (Or.inl (by omega))
  · rename_i hs
    rw [Matrix.trace_zero, ite_eq_right (by omega)]

end Dicke

open Dicke in
/-- Suppose a covector on \(m\) sites annihilates the background tensor \(A\).
If applying it to a periodic state of bond \(R\) gives a nonzero open-boundary
state of \(A\), the original ring length is at most \((mRD)^2\).
The remaining length need not be a multiple of the block size. -/
theorem le_sq_of_local_excitation {m n : ℕ} (hm : 0 < m)
    (T : MPSTensor d R) (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ)
    (x : Cfg d m → ℂ) (hx : (∑ u, x u • Kraus.evalWord A (List.ofFn u)) = 0)
    (h : ∀ v : Cfg d n, (∑ u, x u * mpv T (Fin.append u v)) =
      (C * Kraus.evalWord A (List.ofFn v)).trace)
    (hne : ∃ v : Cfg d n, (C * Kraus.evalWord A (List.ofFn v)).trace ≠ 0) :
    m + n ≤ (m * (R * D)) ^ 2 := by
  let : NeZero m := ⟨hm.ne'⟩
  have hr : reads T A (markedBlock T x) C n := by
    intro v hv
    subst n
    simpa only [markedBlock, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, mpv_eq, coeff_eq, List.ofFn_fin_append, List.ofFn_get, Kraus.evalWord_append]
      using h v.get
  have hs : 0 < signal A C n := by
    obtain ⟨v, hv⟩ := hne
    exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨v, Finset.mem_univ _, Complex.normSq_pos.mpr hv⟩
  let e : Fin m × (Fin R × Fin D) ≃ Fin (m * (R * D)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let S := Delay.tensor m (idle T A) (markedBlock T x ⊗ₖ C.map conj)
  refine le_sq_of_single_mark (fun i ↦ Matrix.reindex e e (S i)) (by omega)
    (Complex.ofReal_ne_zero.mpr hs.ne') fun w hw ↦ ?_
  rw [evalWord_reindex, Matrix.trace_reindex]
  exact Dicke.trace_one hx hr w hw

end MPSTensor
