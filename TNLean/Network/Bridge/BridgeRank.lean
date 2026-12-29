/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Bridge.Bridge
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Quantum maximum flow on the bridge

Gesmundo, Lysikov and Steffan, arXiv:2212.09794v2, Conjectures 1.4
and 3.14. Take `a ≤ b`, `a' ≤ b'` and the two quadratic cone inequalities.
Our flattening has columns indexed by `b × a'` and rows indexed by
`a × b'`, with width `w`. This gives the slice sum of Lemmas 2.2–2.3
up to swapping the product coordinates and transposing. Of the four
cuts the term `w b b'` is at least `w a a'`, leaving the three terms
of Proposition 2.4. We work over an arbitrary field.
-/

@[expose] public section

open Matrix
namespace TNLean.Network.Bridge

variable {p q s t r : ℕ} (K : Type*) [Field K]

/-- Attainable ranks of all contractions with the given dimensions. -/
def ranks (r p q s t : ℕ) : Set ℕ :=
  {u | ∃ (A : Slices K r q p) (B : Slices K r s t), (channel A B).rank = u}

/-- The edge capacity of the least of the four possible cuts. -/
def minCut (r p q s t : ℕ) : ℕ :=
  min (min (p * s) (t * q)) (min (r * q * s) (r * p * t))

/-- Reversing the orientation exchanges the two vertices and preserves rank. -/
theorem reverse (A : Slices K r q p) (B : Slices K r s t) :
    (channel B A).rank = (channel A B).rank := by
  have he : channel B A =
      (channel A B)ᵀ.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [channel, submatrix_apply, Matrix.sum_apply, mul_comm]
  rw [he, rank_submatrix, rank_transpose]

/-- A left inverse realizes the full input dimension. -/
theorem HasSplitInjection.attains {K : Type*} [Field K] (h : HasSplitInjection K r p q s t) :
    p * s ∈ ranks K r p q s t := by
  obtain ⟨A, B, D, _, _, he⟩ := h
  refine ⟨A, B, le_antisymm ?_ ?_⟩
  · simpa using rank_le_card_width (channel A B)
  · have H := rank_mul_le_right D (channel A B)
    simpa [he] using H

/-- The cuts crossing the middle edge can be discarded in the symmetric region. -/
theorem minCut_eq (hq : 0 < q) (hp : q ≤ p) (ht : s ≤ t) (h : IsInCone r p q) :
    minCut r p q s t = min (p * s) (t * q) := by
  have he : p ≤ r * q := by
    by_contra! hle
    unfold IsInCone at h
    nlinarith [Nat.mul_le_mul_right p hle]
  have hm := Nat.mul_le_mul_right s he
  have hn := Nat.mul_le_mul (Nat.mul_le_mul_left r hp) ht
  exact min_eq_left (le_trans (min_le_left _ _) (le_min hm (hm.trans hn)))

/-- The asserted equality, with an attained maximum, simultaneously
for Conjectures 1.4, 3.14 and the width-three case 3.15 of
arXiv:2212.09794v2. The hypotheses on the two pairs are the symmetric
regions `U ∪ V ∪ W` expressed by the quadratic inequalities.
Indeed, for `1 ≤ b / a`, the first is equivalent over the reals to
`b / a ≤ (w + √(w² - 4)) / 2` when `w ≥ 2`. The inequalities force `w ≥ 2`. -/
theorem isGreatest_ranks_minCut (w a b a' b' : ℕ) (ha : 0 < a) (ha' : 0 < a')
    (hb : a ≤ b) (hb' : a' ≤ b') (h₁ : b ^ 2 + a ^ 2 ≤ w * b * a)
    (h₂ : b' ^ 2 + a' ^ 2 ≤ w * b' * a') :
    IsGreatest (ranks K w b a a' b') (minCut w b a a' b') ∧
    minCut w b a a' b' = min (a * b') (a' * b) := by
  rw [minCut_eq ha hb hb' h₁]
  refine ⟨⟨?_, ?_⟩, by rw [min_comm, Nat.mul_comm b', Nat.mul_comm b]⟩
  · rcases le_total (b * a') (b' * a) with h | h
    · rw [min_eq_left h]
      exact (symmetric K ha ha' hb hb' h₁ h₂ h).attains
    · rw [min_eq_right h]
      obtain ⟨B, A, he⟩ := (symmetric K ha' ha hb' hb h₂ h₁ h).attains
      exact ⟨A, B, (reverse K A B).symm.trans he⟩
  · rintro u ⟨A, B, rfl⟩
    apply le_min
    · simpa using rank_le_card_width (channel A B)
    · simpa [Nat.mul_comm] using rank_le_card_height (channel A B)

end TNLean.Network.Bridge
