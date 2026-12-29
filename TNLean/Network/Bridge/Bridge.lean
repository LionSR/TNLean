/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Bridge.Exchange
public import TNLean.Network.Bridge.Castling
public import Mathlib.Tactic.Linarith

/-!
# An integral bridge at all widths

We prove the minimum cut assertion of Gesmundo, Lysikov and Steffan,
arXiv:2212.09794v2, Conjectures 1.4 and 3.14. Write
`(q,p,s,t,r) = (a,b,a',b',w)` and orient the matrix from smaller to
larger dimension. The two end tensors have entries in `{0,1,-1}`
and the inverse on the input side exists even over the integers.
-/

@[expose] public section

open Matrix
open scoped Kronecker
namespace TNLean.Network.Bridge

variable {p q s t r m n a b : ℕ} {R : Type*} [CommRing R]

private theorem pad {I : Type} (e : I ↪ Fin r) (A : I → Matrix (Fin m) (Fin n) R)
    (h : ∀ l i j, A l i j = 0 ∨ A l i j = 1)
    (l : I) (f : Fin m ↪ Fin n)
    (he : ∀ i j, A l i (f j) = (1 : Matrix (Fin m) (Fin m) R) i j) :
    IsBasic (Function.extend e A 0) := by
  constructor
  · intro u i j
    by_cases hu : ∃ v, e v = u
    · obtain ⟨v, rfl⟩ := hu
      rw [e.injective.extend_apply]
      exact (h v i j).imp_right .inl
    · rw [Function.extend_apply' _ _ _ hu]
      exact .inl rfl
  · exact ⟨e l, f, by rw [e.injective.extend_apply]; exact he⟩

private theorem pad_eq {I : Type} [Fintype I] (e : I ↪ Fin r)
    (A : I → Matrix (Fin q) (Fin p) R) (B : I → Matrix (Fin s) (Fin t) R) :
    channel (Function.extend e A 0) (Function.extend e B 0) =
      ∑ l, A l ⊗ₖ (B l)ᵀ := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro u hu
    rw [Function.extend_apply' A _ _ hu]
    exact zero_kronecker _
  · intro u
    rw [e.injective.extend_apply, e.injective.extend_apply]

variable (R)

/-- At least one spare slice beyond rounding the smaller ratio up.
The left inverse here can also be taken ternary. -/
theorem spare (hq : 0 < q) (hs : 0 < s) (hc : a * s ≤ b * q)
    (hr : q + a ≤ (r - 1) * q) : HasSplitInjection R r (q + a) q s (s + b) := by
  have hw : Fintype.card (Exchange.Letter a q) ≤ Fintype.card (Fin r) := by
    unfold Exchange.Letter
    simp only [Fintype.card_option, Fintype.card_fin]
    have h : (q + a - 1) / q < r - 1 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have := Nat.zero_le ((q + a - 1) / q)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hw
  let A := Exchange.left R a q
  let B (l : Exchange.Letter a q) := (Exchange.right R a q b s l)ᵀ
  obtain ⟨D, hd, _⟩ := Exchange.leftInverse R hq hc
  refine ⟨Function.extend e A 0, Function.extend e B 0, D, ?_, ?_, ?_⟩
  · apply pad _ _ _ (some 0) ⟨Fin.castAdd a, Fin.castAdd_injective _ _⟩
    · intro i j
      simp only [A, Exchange.left, of_apply, Function.Embedding.coeFn_mk,
        Fin.val_castAdd, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt, Matrix.one_apply]
      simp [Fin.ext_iff]
    · intro l i j
      exact (Exchange.binary R l j i (⟨0, hs⟩ : Fin s) (Fin.castAdd b ⟨0, hs⟩)).1
  · apply pad _ _ _ (some 0) ⟨Fin.castAdd b, Fin.castAdd_injective _ _⟩
    · intro i j
      simp [B, Exchange.right, Matrix.one_apply, eq_comm, Fin.ext_iff]
    · intro l i j
      exact (Exchange.binary R l (Fin.castAdd a ⟨0, hq⟩) (⟨0, hq⟩ : Fin q) i j).2
  · rw [pad_eq]
    simp only [B, A, transpose_transpose, Exchange.product_sum]
    exact hd

/-- The symmetric region of the bridge at width `r`, in integral form. -/
def IsInCone (r p q : ℕ) : Prop := p ^ 2 + q ^ 2 ≤ r * p * q

private theorem smaller (hq : 0 < q) (hc : IsInCone r p q) (hb : (r - 1) * q < p) :
    ∃ m, p + m = r * q ∧ 0 < m ∧ m < q ∧ IsInCone r q m := by
  unfold IsInCone at hc
  have hh : p < r * q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right p h]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hh.le
  have hm' : m < q := by
    rw [Nat.sub_mul, Nat.one_mul] at hb
    omega
  refine ⟨m, hm.symm, by omega, hm', ?_⟩
  unfold IsInCone
  rw [hm]
  have h₁ := congrArg (· * p) hm
  nlinarith only [hc, h₁]

/-- Every pair in the two symmetric regions admits an integral
realization with an inverse on the input side. This proves the
attainment in arXiv:2212.09794v2, Conjectures 1.4 and 3.14,
without further conditions on the characteristic. -/
theorem symmetric (hq : 0 < q) (hs : 0 < s) (hp : q ≤ p) (ht : s ≤ t)
    (h₁ : IsInCone r p q) (h₂ : IsInCone r t s) (h : p * s ≤ t * q) :
    HasSplitInjection R r p q s t := by
  induction q using Nat.strong_induction_on generalizing p s t with
  | ind q ih =>
    by_cases hcut : p ≤ (r - 1) * q
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact spare R hq hs (by nlinarith) hcut
    have hr : 2 ≤ r := by
      by_contra! hle
      have hh := Nat.mul_le_mul_right (p * q) (show r ≤ 1 by omega)
      unfold IsInCone at h₁
      nlinarith [Nat.mul_le_mul_left p hp]
    have hcut' : (r - 1) * s < t := by
      apply (Nat.mul_lt_mul_right hq).mp
      have he := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hcut) hs
      nlinarith only [he, h]
    obtain ⟨m, hm, hm₁, hm₂, hm₃⟩ := smaller hq h₁ (lt_of_not_ge hcut)
    obtain ⟨n, hn, hn₁, hn₂, hn₃⟩ := smaller hs h₂ hcut'
    have hnew : q * n ≤ s * m := by
      have he := congrArg (· * s) hm
      have hf := congrArg (· * q) hn
      nlinarith only [he, hf, h]
    exact (ih m hm₂ hm₁ hn₁ hm₂.le hn₂.le hm₃ hn₃ hnew).reflect hm hn hr

end TNLean.Network.Bridge
