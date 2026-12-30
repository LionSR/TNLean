/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRewards

/-!
# Counting marked sites in translated windows

One mark is counted `L` times on a periodic chain. When a window omits
one site, its weight is fixed by a single bit and its translates sample
all omissions exactly once.
-/

@[expose] public section

noncomputable section

open Finset ManyBody Fin.CommRing

namespace MPSTensor.Dicke

variable {N L : ℕ} [NeZero N]

theorem weight_comp_embedding_le {V W : Type*} [Fintype V] [Fintype W]
    (σ : V → Fin 2) (w : W ↪ V) : weight (σ ∘ w) ≤ weight σ := by
  classical
  rw [weight_eq_sum_val, weight_eq_sum_val, ← Finset.sum_add_sum_compl (univ.map w), sum_map]
  exact Nat.le_add_right _ _

theorem sum_weight_ringWindow (hL : L ≤ N) (σ : Fin N → Fin 2) :
    ∑ i, weight (σ ∘ ringWindow hL i) = L * weight σ := by
  simp only [weight_eq_sum_val, Function.comp_apply]
  rw [sum_ringWindow_offsets hL (fun x _ ↦ (σ x).val)]
  simp [mul_sum]

/-- An affine local score gives a fixed global score on every
configuration of the given weight. Only accessible counts matter. -/
theorem windowScore_affine (hL : L ≤ N) (σ : Fin N → Fin 2)
    {a : ℕ → ℝ} {u v : ℝ} (h : ∀ j ≤ weight σ, a j = u + v * j) :
    windowScore hL a σ = N * u + v * (L * (weight σ : ℝ)) := by
  have he (i : Fin N) := h _ (weight_comp_embedding_le σ (ringWindow hL i))
  simp only [windowScore, he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum, sum_weight_ringWindow, Nat.cast_mul]

/-- Charge a reward to the number of particles outside a window,
at an arbitrary common exchange rate. -/
theorem windowScore_mul_le (hL : L ≤ N) (σ : Fin N → Fin 2) {a : ℕ → ℝ} {d : ℝ}
    (h : ∀ j ≤ weight σ, a j * d ≤ (weight σ : ℝ) - j) :
    windowScore hL a σ * d ≤ ((N : ℝ) - L) * weight σ := by
  rw [windowScore, sum_mul]
  refine (sum_le_sum (s := univ) fun i _ ↦
    h _ (weight_comp_embedding_le σ (ringWindow hL i))).trans_eq ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← Nat.cast_sum, sum_weight_ringWindow, Nat.cast_mul, sub_mul]

/-- The last offset, skipped by a window of length `N-1`. -/
def lastOffset (N : ℕ) [NeZero N] : Fin N := ⟨N - 1, by have := NeZero.pos N; omega⟩

/-- The omitted site in the window starting at `i` is `i-1` cyclically. -/
theorem ringWindow_pred_outside (i x : Fin N) :
    (∀ j, ringWindow (Nat.sub_le N 1) i j ≠ x) ↔ x = i + lastOffset N := by
  constructor
  · intro h
    have hl : ¬(x - i).val < N - 1 := by
      intro ht
      exact h ⟨(x - i).val, ht⟩ (show i + (x - i) = x by abel)
    have he : x - i = lastOffset N := Fin.ext (show (x - i).val = N - 1 by omega)
    rw [← he, add_sub_cancel]
  · rintro rfl j hj
    have h := congrArg Fin.val (add_left_cancel hj)
    change j.val = N - 1 at h
    exact j.isLt.ne h

/-- Exact weight decomposition into the window and its missing bit. -/
theorem weight_ringWindow_pred (i : Fin N) (σ : Fin N → Fin 2) :
    weight (σ ∘ ringWindow (Nat.sub_le N 1) i) + (σ (i + lastOffset N)).val = weight σ := by
  have he : (univ.map (ringWindow (Nat.sub_le N 1) i))ᶜ = {i + lastOffset N} := by
    ext x
    rw [mem_singleton, ← ringWindow_pred_outside]
    simp
  rw [weight_eq_sum_val, weight_eq_sum_val,
    ← Finset.sum_add_sum_compl (univ.map (ringWindow (Nat.sub_le N 1) i))
      (fun x ↦ (σ x).val), he, sum_map, sum_singleton]
  rfl

/-- The score is independent of the configuration inside a fixed
particle sector for any reward on all but one site. -/
theorem windowScore_pred (a : ℕ → ℝ) (σ : Fin N → Fin 2) :
    windowScore (Nat.sub_le N 1) a σ =
      weight σ * a (weight σ - 1) + ((N : ℝ) - weight σ) * a (weight σ) := by
  let g (x : Fin N) : ℝ := a (weight σ) + (σ x).val * (a (weight σ - 1) - a (weight σ))
  have hg (i : Fin N) : a (weight (σ ∘ ringWindow (Nat.sub_le N 1) i)) =
      g (i + lastOffset N) := by
    have h := weight_ringWindow_pred i σ
    unfold g
    rcases show (σ (i + lastOffset N)).val = 0 ∨ (σ (i + lastOffset N)).val = 1 by
      omega with hv | hv
    · rw [hv, Nat.add_zero] at h
      simp [hv, h]
    rw [show weight (σ ∘ ringWindow (Nat.sub_le N 1) i) = weight σ - 1 by omega, hv]
    push_cast
    ring
  rw [windowScore, sum_congr rfl (fun i _ ↦ hg i)]
  refine (Equiv.sum_comp (Equiv.addRight (lastOffset N)) g).trans ?_
  have hw : ∑ x, ((σ x).val : ℝ) = weight σ := by
    rw [weight_eq_sum_val]
    push_cast
    rfl
  simp only [g, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← sum_mul, hw]
  ring

end MPSTensor.Dicke
