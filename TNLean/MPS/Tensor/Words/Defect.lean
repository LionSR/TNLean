/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Words.Basic
public import QICLean.Spectral.Jordan.FittingDecomposition
public import Mathlib.LinearAlgebra.Matrix.Rank
import QICLean.Algebra.Matrix.MatrixMulRange
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Kraus.Blocking
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A local obstruction to long periodic matrix product vectors

Consider a word beginning with a distinguished letter, followed by a run of vacuum letters.
Suppose its periodic amplitude is nonzero, but inserting another distinguished letter and an
arbitrary word in place of part of the run always gives zero. The run has length less than
the square of the bond dimension. The proof uses the rank of a power of the vacuum matrix,
so the bound improves when that matrix is singular.

The motivating example is the periodic W state of arXiv:2011.12127, Appendix A, line 2362.
-/

@[expose] public section

open Matrix Module Wielandt
open scoped Matrix

namespace MPTensor

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Removing a right factor from a trace test -/

/-- If `R` has image in the stable image of `Y`, and `Y - R` takes values in the generalized
zero eigenspace of `Y`, then `Y - R` is nilpotent. -/
private lemma isNilpotent_sub_of_mul_eq_zero {Y R : Mat} {m : ℕ}
    (hm : nilpIndex (LinearMap.mulLeft ℂ Y) ≤ m)
    (hr : R ∈ LinearMap.range (LinearMap.mulLeft ℂ (Y ^ m)))
    (h : Y ^ m * (Y - R) = 0) : IsNilpotent (Y - R) := by
  obtain ⟨U, hU⟩ := hr
  change Y ^ m * U = R at hU
  have hright : (Y - R) * Y ^ m = 0 := by
    have heq : (Y - R) * Y ^ m = Y ^ m * (Y - U * Y ^ m) := by
      rw [sub_mul, mul_sub, ← mul_assoc, hU, ← pow_succ, pow_succ']
    have hker := (ker_pow_eq_of_nilpIndex_le (LinearMap.mulLeft ℂ Y)
      (show nilpIndex (LinearMap.mulLeft ℂ Y) ≤ m + m by omega)).trans
        (ker_pow_eq_of_nilpIndex_le _ hm).symm
    simp only [LinearMap.pow_mulLeft] at hker
    rw [heq]
    apply (LinearMap.mem_ker (f := LinearMap.mulLeft ℂ (Y ^ m))).mp
    rw [← hker, LinearMap.mem_ker, LinearMap.mulLeft_apply, pow_add, mul_assoc, ← heq,
      ← mul_assoc, h, zero_mul]
  have hR : (Y - R) * R = 0 := by
    calc
      _ = (Y - R) * (Y ^ m * U) := congrArg ((Y - R) * ·) hU.symm
      _ = 0 := by rw [← mul_assoc, hright, zero_mul]
  have hpow (k : ℕ) : (Y - R) ^ (k + 1) = (Y - R) * Y ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (Y - R), ih, ← mul_assoc, mul_sub (Y - R) Y R, hR, sub_zero,
        mul_assoc, ← pow_succ']
  exact ⟨m + 1, (hpow m).trans hright⟩

/-- An invertible right factor cannot hide a nonzero trace at the first power, even
when it does not commute with `Y`. -/
private lemma trace_eq_zero_of_trace_pow_mul_pow {Y Z : Mat} (hZ : IsUnit Z)
    (h : ∀ k : ℕ, 0 < k → trace (Y ^ (k + 1) * Z ^ k) = 0) : trace Y = 0 := by
  let f (k : ℕ) := Y ^ (k + 1) * Z ^ k
  let S (n : ℕ) := Submodule.span ℂ (f '' Set.Ici n)
  have hanti : Antitone S := fun _ _ hle ↦
    Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hle))
  -- Choose a tail of minimal dimension, far enough out for left multiplication by Y.
  obtain ⟨n, hn⟩ := Nat.sInf_mem (Set.range_nonempty fun i ↦ finrank ℂ (S i))
  let m := n + nilpIndex (LinearMap.mulLeft ℂ Y) + 1
  have hm : 0 < m := by unfold m; omega
  have heq : S (m + m) = S n := by
    apply Submodule.eq_of_le_of_finrank_le (hanti (by unfold m; omega))
    dsimp only at hn
    rw [hn]
    exact Nat.sInf_le (Set.mem_range_self (m + m))
  have hmem : f m ∈ S (m + m) := by
    rw [heq]
    exact Submodule.subset_span ⟨m, show n ≤ m by unfold m; omega, rfl⟩
  -- Every term in this tail comes from a traceless matrix with image in im(Y^m).
  let T := (LinearMap.mulLeft ℂ (Y ^ m)).comp (LinearMap.mulRight ℂ (Z ^ m))
  have hle : S (m + m) ≤ Submodule.map T
      ((traceLinearMap (Fin D) ℂ ℂ).ker ⊓ LinearMap.range (LinearMap.mulLeft ℂ (Y ^ m))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    change m + m ≤ k at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨f (m + j), ⟨LinearMap.mem_ker.mpr (h _ (by omega)), ?_⟩, ?_⟩
    · refine ⟨Y ^ (j + 1) * Z ^ (m + j), ?_⟩
      simp only [LinearMap.mulLeft_apply, f, ← mul_assoc, ← pow_add, add_assoc]
    · change Y ^ m * (f (m + j) * Z ^ m) = _
      simp only [f, ← mul_assoc, ← pow_add]
      rw [mul_assoc, ← pow_add]
      congr 2 <;> omega
  obtain ⟨R, ⟨htr, hr⟩, hR⟩ := hle hmem
  have hzero : Y ^ m * (Y - R) = 0 := by
    change Y ^ m * (R * Z ^ m) = Y ^ (m + 1) * Z ^ m at hR
    rw [← mul_assoc, (hZ.pow m).mul_left_inj] at hR
    rw [mul_sub, hR, ← pow_succ, sub_self]
  have hnil := isNilpotent_sub_of_mul_eq_zero (by unfold m; omega) hr hzero
  have ht : trace R = 0 := LinearMap.mem_ker.mp htr
  simpa only [trace_sub, ht, sub_zero] using
    isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hnil)

/-! ### Finite tests with a fixed right boundary -/

variable {α : Type*}

/-- A linear test which vanishes on all short words vanishes on the whole orbit.
Only the short words have to lie in the given subspace. -/
private lemma forall_eq_zero_of_short {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : List α → V) (T : α → Module.End ℂ V)
    (hT : ∀ i w, F (i :: w) = T i (F w)) (g : V →ₗ[ℂ] ℂ)
    (P : Submodule ℂ V) {q : ℕ} (hq : finrank ℂ P ≤ q)
    (hne : ∃ y ∈ P, g y ≠ 0) (h : ∀ w : List α, w.length < q → F w ∈ P ∧ g (F w) = 0) :
    ∀ w, g (F w) = 0 := by
  let S (n : ℕ) := Submodule.span ℂ {x | ∃ w : List α, w.length < n ∧ F w = x}
  have hmem {n : ℕ} (w : List α) (hw : w.length < n) : F w ∈ S n :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have hmono : Monotone S := by
    intro a b hab
    refine Submodule.span_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans_le hab, rfl⟩
  have hle : S q ≤ P ⊓ g.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(h w hw).1, LinearMap.mem_ker.mpr (h w hw).2⟩
  have hlt : S q < P := by
    obtain ⟨y, hy, hgy⟩ := hne
    exact lt_of_le_not_ge (hle.trans inf_le_left)
      fun hge ↦ hgy (LinearMap.mem_ker.mp (hle (hge hy)).2)
  obtain ⟨n, hn, hstable⟩ : ∃ n < q, S (n + 1) ≤ S n := by
    by_contra! hstrict
    have hgrow (i : ℕ) (hi : i ≤ q) : i ≤ finrank ℂ (S i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (hmono (Nat.le_succ i)) (hstrict i hi)))
    exact (Nat.not_lt_of_ge (hgrow q le_rfl)) ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hq)
  have hall (w : List α) : F w ∈ S n := by
    induction w with
    | nil => exact hstable (hmem _ (by simp))
    | cons i w ih =>
      rw [hT]
      suffices S n ≤ (S (n + 1)).comap (T i) from hstable (this ih)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ← hT]
      exact hmem _ (by simpa)
  exact fun w ↦ LinearMap.mem_ker.mp (hle (hmono hn.le (hall w))).2

/-- Right multiplication by an invertible matrix removes one power from any sufficiently
long vacuum run. No inverse on the generalized zero eigenspace is prescribed. -/
private lemma exists_unit_pow_succ_mul (A : Mat) :
    ∃ C : Mat, IsUnit C ∧
      A ^ (nilpIndex A.mulVecLin + 1) * C = A ^ nilpIndex A.mulVecLin := by
  let f := A.mulVecLin
  obtain ⟨e, he⟩ := LinearMap.exists_linearEquiv_comp_eq_of_range_eq _ _
    (range_pow_eq_of_nilpIndex_le f (Nat.le_succ _))
  let C := Matrix.toLin'.symm e.toLinearMap
  have hc : C.mulVecLin = e.toLinearMap := Matrix.toLin'.apply_symm_apply _
  refine ⟨C, Matrix.isUnit_mulVecLin_iff.mp ?_, Matrix.toLin'.injective ?_⟩
  · rw [hc, LinearMap.isUnit_iff_ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr e.injective
  · change (A ^ _ * C).mulVecLin = (A ^ _).mulVecLin
    rw [Matrix.mulVecLin_mul, hc, Matrix.mulVecLin_pow, Matrix.mulVecLin_pow]
    exact he

private lemma pow_mul_pow_cancel {A C : Mat} {d : ℕ} (h : A ^ (d + 1) * C = A ^ d)
    (m n : ℕ) (hm : d + n ≤ m) : A ^ m * C ^ n = A ^ (m - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, m - n = j + (d + 1) := ⟨m - n - (d + 1), by omega⟩
    rw [hj, pow_add, mul_assoc, h, ← pow_add, show m - (n + 1) = j + d by omega]

/-- Repeat a word with its first letter left outside the product. -/
private lemma exists_evalWord_pow (A : MPTensor α (Fin D)) (i : α) (u : List α)
    (k : ℕ) (hk : 0 < k) :
    ∃ w : List α, w.length + 1 = (u.length + 1) * k ∧
      A i * Kraus.evalWord A w = (A i * Kraus.evalWord A u) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨u, by simp⟩
  | succ k _ ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨w ++ i :: u, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · rw [Kraus.evalWord_append, Kraus.evalWord_cons, ← mul_assoc, he, pow_succ]

/-- **Vacuum length bound.** Write `X` for the vacuum matrix and `U` for the product
of a word beginning with `i`. Suppose `tr(U X^m) ≠ 0`, whereas replacing any nonempty
suffix of the vacuum run by a word beginning with `i` gives zero amplitude (up to cyclic
rotation). For `s` the nilpotency index on the generalized zero eigenspace of `X`,
`m < s + D rank(X^s)`. The W state is the case of a one-letter word.
Project result motivated by arXiv:2011.12127, Appendix A, line 2362. -/
theorem lt_nilpIndex_add_mul_rank_of_trace_evalWord_eq_zero
    (A : MPTensor α (Fin D)) (a i : α) (u : List α) {m : ℕ}
    (hne : trace (Kraus.evalWord A (i :: u) * A a ^ m) ≠ 0)
    (hzero : ∀ w : List α, w.length < m →
      trace (A i * Kraus.evalWord A w * Kraus.evalWord A (i :: u) *
        A a ^ (m - (w.length + 1))) = 0) :
    m < nilpIndex (A a).mulVecLin + D * (A a ^ nilpIndex (A a).mulVecLin).rank := by
  let X := A a
  let s := nilpIndex X.mulVecLin
  let q := D * (X ^ s).rank
  by_contra! hm
  change s + q ≤ m at hm
  obtain ⟨C, hC, hc⟩ := exists_unit_pow_succ_mul X
  let Y := Kraus.evalWord A (i :: u) * X ^ m
  let F (w : List α) := Kraus.evalWord A w * Y * C ^ (w.length + 1)
  let T (j : α) := (LinearMap.mulLeft ℂ (A j)).comp (LinearMap.mulRight ℂ C)
  have hT (j : α) (w : List α) : F (j :: w) = T j (F w) := by
    simp only [F, T, Kraus.evalWord_cons, List.length_cons, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, pow_succ C (w.length + 1), mul_assoc]
  let g := (traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulLeft ℂ (A i))
  let P := LinearMap.range ((LinearMap.mulLeft ℂ (1 : Mat)).comp (LinearMap.mulRight ℂ (X ^ s)))
  have hq : finrank ℂ P ≤ q := by
    unfold P
    rw [finrank_range_mulLeft_comp_mulRight, Matrix.rank_one, Fintype.card_fin]
  have hP (B : Mat) (n : ℕ) (hn : s ≤ n) : B * X ^ n ∈ P := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨B * X ^ t, by simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, one_mul, mul_assoc, ← pow_add, add_comm t]⟩
  have hg : ∃ y ∈ P, g y ≠ 0 := by
    refine ⟨_, hP (Kraus.evalWord A u) m (by omega), ?_⟩
    change trace (A i * (Kraus.evalWord A u * X ^ m)) ≠ 0
    rw [← mul_assoc, ← Kraus.evalWord_cons]
    exact hne
  have hshort (w : List α) (hw : w.length < q) : F w ∈ P ∧ g (F w) = 0 := by
    have he : F w = (Kraus.evalWord A w * Kraus.evalWord A (i :: u)) *
        X ^ (m - (w.length + 1)) := by
      unfold F Y
      rw [mul_assoc, mul_assoc, pow_mul_pow_cancel hc _ _ (by change s + _ ≤ m; omega),
        mul_assoc]
    rw [he]
    refine ⟨hP _ _ (by omega), ?_⟩
    change trace (A i * _) = 0
    simpa only [mul_assoc] using hzero w (by omega)
  have hall := forall_eq_zero_of_short F T hT g P hq hg hshort
  let v := u ++ List.replicate m a
  have hv : A i * Kraus.evalWord A v = Y := by
    unfold v
    rw [Kraus.evalWord_append, Kraus.evalWord_replicate, ← mul_assoc,
      ← Kraus.evalWord_cons]
  apply hne
  refine trace_eq_zero_of_trace_pow_mul_pow (Y := Y) (hC.pow (v.length + 1)) ?_
  intro k hk
  obtain ⟨w, hw, he⟩ := exists_evalWord_pow A i v k hk
  rw [hv] at he
  have hh := hall w
  change trace (A i * (Kraus.evalWord A w * Y * C ^ (w.length + 1))) = 0 at hh
  rwa [← mul_assoc, ← mul_assoc, he, ← pow_succ, hw, pow_mul] at hh

/-- The vacuum run has length strictly less than `D²`, without a rank assumption. -/
theorem lt_sq_of_trace_evalWord_eq_zero (A : MPTensor α (Fin D)) (a i : α) (u : List α)
    {m : ℕ} (hne : trace (Kraus.evalWord A (i :: u) * A a ^ m) ≠ 0)
    (hzero : ∀ w : List α, w.length < m →
      trace (A i * Kraus.evalWord A w * Kraus.evalWord A (i :: u) *
        A a ^ (m - (w.length + 1))) = 0) :
    m < D ^ 2 := by
  refine (lt_nilpIndex_add_mul_rank_of_trace_evalWord_eq_zero A a i u hne hzero).trans_le ?_
  let f := (A a).mulVecLin
  have he := finrank_range_pow_nilpIndex_add f
  have hs := nilpIndex_le_finrank_maxGenEigenspace_zero f
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_pow, sq]
  rw [show finrank ℂ (Fin D → ℂ) = D by simp] at he
  change nilpIndex f + D * finrank ℂ (LinearMap.range (f ^ nilpIndex f)) ≤ D * D
  rcases Nat.eq_zero_or_pos D with h | h
  · simp only [h, zero_mul, add_zero] at *
    omega
  have hd := Nat.mul_le_mul_left D (show nilpIndex f +
      finrank ℂ (LinearMap.range (f ^ nilpIndex f)) ≤ D by omega)
  rw [Nat.mul_add] at hd
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h) _).trans hd

end MPTensor
