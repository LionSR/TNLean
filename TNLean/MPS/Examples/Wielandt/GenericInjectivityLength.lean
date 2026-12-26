/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Log
public import TNLean.MPS.Tensor.Defs
public import QICLean.Kraus.Injectivity
import TNLean.MPS.FundamentalTheorem.Compression.RingEmbedding

/-!
# A generic tensor is injective after blocking logarithmically many sites

If the words of length `N` span all matrices for one tensor, they do so for every tensor outside
the zeros of a polynomial. The polynomial is the determinant of combinations of words which are the
matrix units for the given tensor. So one tensor with a short injectivity length is enough.

For `D ≤ q ^ k` and `2 q` letters, take the shifts `S_i |x⟩ = |q x + i⟩` on `ℂ^D` and their
transposes. If `u` and `v` are the numbers with the digits of two words of length `k`, the word of
shifts times the transposed one is `|u⟩⟨v|`. Hence a generic tensor with `d ≥ 2 q` letters is
injective after blocking `2 k` sites, and `2 ⌈log₂ D⌉` sites are enough for `d ≥ 4`.

For two or three letters see `MPSTensor.exists_mvPolynomial_isNBlkInjective_log`.

**Scope restriction (constant of the length):** the second source states the length `2 log_d D`.
The lengths proved here are larger for most `d`; see
`docs/paper-gaps/spc11_generic_injectivity_length.tex`.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1697–1699.
* Schuch, Cirac and Pérez-García, arXiv:1001.3807, lines 570–577.
-/

public section

open Matrix MPTensor

namespace MPSTensor

variable {d D : ℕ}

/-- **Injectivity after blocking a fixed number of sites is generic** as soon as one tensor has it:
there is a nonzero polynomial in the entries such that the words of length `N` span all matrices
for every tensor at which it does not vanish. -/
theorem exists_mvPolynomial_isNBlkInjective {A₀ : MPSTensor d D} {N : ℕ}
    (hA₀ : Kraus.IsNBlkInjective A₀ N) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 → Kraus.IsNBlkInjective A N := by
  have hc (q : Fin D × Fin D) : ∃ c : (Fin N → Fin d) → ℂ,
      ∑ w, c w • Kraus.evalWord A₀ (List.ofFn w) = Matrix.single q.1 q.2 1 :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hA₀.span_eq_top ▸ Submodule.mem_top)
  choose c hc using hc
  let T : Fin d → Matrix (Fin D) (Fin D) (MvPolynomial (Fin d × Fin D × Fin D) ℂ) :=
    fun i ↦ Matrix.of fun k l ↦ MvPolynomial.X (i, k, l)
  let P : Matrix (Fin D × Fin D) (Fin D × Fin D) (MvPolynomial (Fin d × Fin D × Fin D) ℂ) :=
    Matrix.of fun q s ↦ ∑ w, MvPolynomial.C (c q w) * evalWordR T (List.ofFn w) s.1 s.2
  let b (A : MPSTensor d D) (q : Fin D × Fin D) : Matrix (Fin D) (Fin D) ℂ :=
    ∑ w, c q w • Kraus.evalWord A (List.ofFn w)
  have hP (A : MPSTensor d D) :
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P.det =
        (Matrix.of fun q s : Fin D × Fin D ↦ b A q s.1 s.2).det := by
    rw [RingHom.map_det]
    congr 1
    ext q s
    have hT : A = fun i ↦ Matrix.complexOfRing
        (MvPolynomial.eval fun q ↦ A q.1 q.2.1 q.2.2) (T i) := by
      funext i; ext k l; simp [T, Matrix.complexOfRing]
    have hw (w : Fin N → Fin d) := evalWord_complexOfRing
      (MvPolynomial.eval fun q : Fin d × Fin D × Fin D ↦ A q.1 q.2.1 q.2.2) T (List.ofFn w)
    rw [← hT] at hw
    simp [P, b, hw, Matrix.sum_apply, Matrix.complexOfRing]
  refine ⟨P.det, fun h ↦ ?_, fun A hA ↦ ?_⟩
  · have h1 := hP A₀
    have h2 : (Matrix.of fun q s : Fin D × Fin D ↦ b A₀ q s.1 s.2) = 1 := by
      ext q s
      rw [Matrix.of_apply, show b A₀ q = _ from hc q]
      simp [Matrix.single_apply, Matrix.one_apply, Prod.ext_iff]
    rw [h, map_zero, h2, Matrix.det_one] at h1
    exact zero_ne_one h1
  · rw [hP] at hA
    have hli : LinearIndependent ℂ (b A) := by
      have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hA
      exact LinearIndependent.of_comp (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm.toLinearMap h1
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
    refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨q, rfl⟩
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

/-- Adding zero matrices keeps injectivity. -/
theorem exists_isNBlkInjective_of_embedding {α : Type*} {B : α → Matrix (Fin D) (Fin D) ℂ} {N : ℕ}
    (hB : Kraus.IsNBlkInjective B N) (ι : α ↪ Fin d) :
    ∃ A : MPSTensor d D, Kraus.IsNBlkInjective A N := by
  classical
  let A : MPSTensor d D := Function.extend ι B 0
  have hA (w : List α) : Kraus.evalWord A (w.map ι) = Kraus.evalWord B w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, Kraus.evalWord_cons, Kraus.evalWord_cons, ih,
        show A (ι i) = B i from ι.injective.extend_apply B 0 i]
  refine ⟨A, eq_top_iff.mpr ?_⟩
  rw [← hB]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨ι ∘ w, by simpa only [List.map_ofFn] using hA (List.ofFn w)⟩

/-- The value of a word of digits in base `q`, the first letter being the last digit. -/
private def digitValue (q : ℕ) : List (Fin q) → ℕ
  | [] => 0
  | i :: w => q * digitValue q w + i

private theorem exists_digitValue_eq {q : ℕ} (k : ℕ) : ∀ v < q ^ k,
    ∃ w : List (Fin q), w.length = k ∧ digitValue q w = v := by
  induction k with
  | zero => exact fun v hv ↦ ⟨[], rfl, by simp at hv; simp [digitValue, hv]⟩
  | succ k ih =>
    intro v hv
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
    obtain ⟨w, hw, h⟩ := ih (v / q) (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ]))
    exact ⟨⟨v % q, Nat.mod_lt v hq⟩ :: w, by simp [hw], by simp [digitValue, h, Nat.div_add_mod]⟩

/-- The shift `|x⟩ ↦ |q x + i⟩`, with value zero if `q x + i` is not a label. -/
private def digitShift (q D : ℕ) (i : Fin q) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun y x ↦ if y.val = q * x.val + i then 1 else 0

private theorem evalWord_digitShift {q D : ℕ} (w : List (Fin q)) (y x : Fin D) :
    Kraus.evalWord (digitShift q D) w y x =
      if y.val = q ^ w.length * x.val + digitValue q w then 1 else 0 := by
  induction w generalizing y with
  | nil => simp [digitValue, Matrix.one_apply, Fin.ext_iff]
  | cons i w ih =>
    have hq : 0 < q := i.pos
    simp only [Kraus.evalWord_cons, Matrix.mul_apply, digitShift, Matrix.of_apply, ih, digitValue,
      List.length_cons, ite_mul, one_mul, zero_mul, ← ite_and]
    have he : q ^ (w.length + 1) * x.val + (q * digitValue q w + i) =
        q * (q ^ w.length * x.val + digitValue q w) + i := by ring
    simp only [he]
    split_ifs with h
    · have hlt : q ^ w.length * x.val + digitValue q w < D := by
        have := y.isLt
        nlinarith
      rw [Finset.sum_eq_single ⟨_, hlt⟩]
      · simp [h]
      · exact fun z _ hz ↦ ite_eq_right fun h' ↦ hz (Fin.ext h'.2)
      · simp
    · exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h' ↦ h (by rw [h'.1, h'.2])

/-- The shifts and their transposes. -/
private def digitTensor (q D : ℕ) : Fin q ⊕ Fin q → Matrix (Fin D) (Fin D) ℂ :=
  Sum.elim (digitShift q D) fun i ↦ (digitShift q D i)ᵀ

private theorem evalWord_map_inl {q D : ℕ} (w : List (Fin q)) :
    Kraus.evalWord (digitTensor q D) (w.map Sum.inl) = Kraus.evalWord (digitShift q D) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons, Kraus.evalWord_cons, Kraus.evalWord_cons, ih]; rfl

private theorem evalWord_map_inr {q D : ℕ} (w : List (Fin q)) :
    Kraus.evalWord (digitTensor q D) (w.reverse.map Sum.inr) =
      (Kraus.evalWord (digitShift q D) w)ᵀ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.reverse_cons, List.map_append, Kraus.evalWord_append, ih, Kraus.evalWord_cons,
      Matrix.transpose_mul]
    simp [digitTensor]

/-- Words of length `2 k` span all matrices if `D ≤ q ^ k`: a word of shifts followed by a word of
transposed shifts is a matrix unit. -/
private theorem digitTensor_isNBlkInjective {q D k : ℕ} (hD : D ≤ q ^ k) :
    Kraus.IsNBlkInjective (digitTensor q D) (k + k) := by
  refine eq_top_iff.mpr fun X _ ↦ ?_
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  obtain ⟨u, hu, hua⟩ := exists_digitValue_eq k a.val (a.isLt.trans_le hD)
  obtain ⟨v, hv, hvb⟩ := exists_digitValue_eq k b.val (b.isLt.trans_le hD)
  have hmem := Kraus.evalWord_mem_wordSpan (digitTensor q D)
    (u.map Sum.inl ++ v.reverse.map Sum.inr)
  rw [List.length_append, List.length_map, List.length_map, List.length_reverse, hu, hv,
    Kraus.evalWord_append, evalWord_map_inl, evalWord_map_inr] at hmem
  have h : Kraus.evalWord (digitShift q D) u * (Kraus.evalWord (digitShift q D) v)ᵀ =
      Matrix.single a b 1 := by
    ext y z
    have hzero (y x : Fin D) (c : ℕ) (h : y.val = q ^ k * x.val + c) : x.val = 0 := by
      by_contra hx
      have := Nat.le_mul_of_pos_right (q ^ k) (Nat.pos_of_ne_zero hx)
      omega
    simp only [Matrix.mul_apply, Matrix.transpose_apply, evalWord_digitShift, hu, hv, hua, hvb,
      Matrix.single_apply, ite_mul, one_mul, zero_mul, ← ite_and]
    rw [Finset.sum_eq_single ⟨0, a.pos⟩ (fun x _ hx ↦ ite_eq_right fun h ↦
      hx (Fin.ext (hzero y x _ h.1))) (by simp)]
    simp [Fin.ext_iff, eq_comm]
  rw [h] at hmem
  simpa using Submodule.smul_mem _ (X a b) hmem

/-- **A generic tensor is injective after blocking `2 k` sites** if `D ≤ q ^ k` and `d ≥ 2 q`.
Source: arXiv:1010.3732, lines 1697–1699, and arXiv:1001.3807, lines 570–577. -/
theorem exists_mvPolynomial_isNBlkInjective_of_le_pow {q k : ℕ} (hd : 2 * q ≤ d)
    (hD : D ≤ q ^ k) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 → Kraus.IsNBlkInjective A (2 * k) := by
  obtain ⟨A₀, hA₀⟩ := exists_isNBlkInjective_of_embedding (digitTensor_isNBlkInjective hD)
    (finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega : q + q ≤ d)))
  rw [two_mul]
  exact exists_mvPolynomial_isNBlkInjective hA₀

/-- For `d ≥ 4` letters a generic tensor is injective after blocking `2 ⌈log₂ D⌉` sites.
Source: arXiv:1010.3732, lines 1697–1699. -/
theorem exists_mvPolynomial_isNBlkInjective_clog (hd : 4 ≤ d) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 →
        Kraus.IsNBlkInjective A (2 * Nat.clog 2 D) :=
  exists_mvPolynomial_isNBlkInjective_of_le_pow (q := 2) hd (Nat.le_pow_clog one_lt_two D)

end MPSTensor
