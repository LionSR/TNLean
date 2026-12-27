/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Contact
public import TNLean.PEPS.AreaLaw.WordRecord.Dirichlet
public import TNLean.PEPS.AreaLaw.WordRecord.Measurement
public import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

/-!
# A tail estimate for an integer cost with bounded changes

A ramp starting at `t + W` has zero difference along every transition of width
at most `W` that meets `[0,t]`. The Dirichlet form of the ramp therefore costs
only the mass above `t`. Its variance controls the product of the mass below
the first threshold and the mass beyond the ramp.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace WordRecord

variable {X Y J N U : Type*} [Fintype U] [Fintype N] [DecidableEq N]

private def ramp (t W L a : ℕ) : ℝ := (min L (a - (t + W)) : ℕ)

private theorem ramp_sub_le (t W L u v : ℕ) (h : Nat.dist u v ≤ W) :
    ramp t W L u - ramp t W L v ≤ W := by
  rw [sub_le_iff_le_add]
  unfold ramp
  norm_cast
  unfold Nat.dist at h
  omega

private theorem ramp_variation (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (g : U → ℕ) (t W L : ℕ) :
    (L : ℝ) ^ 2 * (∑ u with g u ≤ t, p u) * (∑ v with t + W + L < g v, p v) ≤
      ∑ u, ∑ v, p u * p v * (ramp t W L (g u) - ramp t W L (g v)) ^ 2 := by
  rw [sum_filter, sum_filter, mul_assoc, sum_mul_sum, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  split_ifs with hu hv
  · have h₁ : ramp t W L (g u) = 0 := by
      unfold ramp
      norm_cast
      omega
    have h₂ : ramp t W L (g v) = L := by
      unfold ramp
      norm_cast
      omega
    rw [h₁, h₂, zero_sub, neg_sq, mul_comm]
  all_goals
    simp only [zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (hp u) (hp v)) (sq_nonneg _)

private theorem ramp_contact (ψ : U → EuclideanSpace ℂ N) (g : U → ℕ)
    (hg : Function.Injective g) (A : Matrix N N ℂ) (t W L : ℕ)
    (hw : ∀ u v, W < Nat.dist (g u) (g v) → (⟪ψ u, toEuclideanLin A (ψ v)⟫_ℂ).re = 0) :
    (∑ u, ∑ v, |(⟪ψ u, toEuclideanLin A (ψ v)⟫_ℂ).re| *
      (ramp t W L (g u) - ramp t W L (g v)) ^ 2) ≤
      ‖A‖ * (2 * W + 1 : ℝ) * (W : ℝ) ^ 2 * (∑ u with t < g u, ‖ψ u‖ ^ 2) := by
  let S (u) := univ.filter fun v ↦ t < g u ∧ t < g v ∧ Nat.dist (g u) (g v) ≤ W
  have hc (u) : (S u).card ≤ 2 * W + 1 := by
    refine le_trans (b := (Icc (g u - W) (g u + W)).card)
      (card_le_card_of_injOn g ?_ hg.injOn) ?_
    · intro v hv
      have h := (mem_filter.mp hv).2.2.2
      unfold Nat.dist at h
      exact mem_Icc.mpr (by omega)
    · rw [Nat.card_Icc]
      omega
  refine (contact_le_of_neighbors ψ A (fun u v ↦ (ramp t W L (g u) - ramp t W L (g v)) ^ 2)
    S ?_ (sq_nonneg (W : ℝ)) ?_ ?_).trans ?_
  · intro u v h
    obtain ⟨hu, hv, hw⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, hv, hu, by rwa [Nat.dist_comm]⟩
  · intro u v h
    have hd := (mem_filter.mp h).2.2.2
    apply sq_le_sq' _ (ramp_sub_le t W L _ _ hd)
    rw [neg_le, neg_sub]
    exact ramp_sub_le t W L _ _ ((Nat.dist_comm _ _).le.trans hd)
  · intro u v h
    rcases lt_or_ge W (Nat.dist (g u) (g v)) with hW | hW
    · simp [hw _ _ hW]
    have h' : ¬(t < g u ∧ t < g v) :=
      fun h' ↦ h (mem_filter.mpr ⟨mem_univ _, h'.1, h'.2, hW⟩)
    have he : ramp t W L (g u) = ramp t W L (g v) := by
      unfold Nat.dist at hW
      unfold ramp
      norm_cast
      omega
    simp [he]
  · rw [mul_right_comm ‖A‖ (2 * W + 1 : ℝ), mul_assoc (‖A‖ * (W : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    by_cases h : t < g u
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc u) (sq_nonneg _)
    · simp [S, h]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]

/-- For contacts of width `W`, a ramp of height `L` relates the tail mass after a step
of length `W + L` to the current tail mass. The diagonal part of the Hamiltonian drops
out of the Dirichlet form, so the sum over contacts is needed only between distinct
costs. -/
theorem ramp_le {Ω : EuclideanSpace ℂ (X × Y)} {H : Matrix (X × Y) (X × Y) ℂ} {E Δ : ℝ}
    (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (m : X → ℕ) (A : J → Matrix (X × Y) (X × Y) ℂ) (W : ℕ)
    (hm : let ψ := component Ω (Set.rangeFactorization m)
          ∀ u v, u ≠ v → (⟪ψ u, toEuclideanLin H (ψ v)⟫_ℂ).re =
            ∑ j, (⟪ψ u, toEuclideanLin (A j) (ψ v)⟫_ℂ).re)
    (hw : let ψ := component Ω (Set.rangeFactorization m)
          ∀ j u v, W < Nat.dist u.val v.val →
            (⟪ψ u, toEuclideanLin (A j) (ψ v)⟫_ℂ).re = 0)
    (t L : ℕ) :
    Δ * (L : ℝ) ^ 2 * (∑ x with m x ≤ t, mass Ω x) * (∑ x with t + W + L < m x, mass Ω x) ≤
      (∑ j, ‖A j‖) * (2 * W + 1 : ℝ) * (W : ℝ) ^ 2 * (∑ x with t < m x, mass Ω x) := by
  let ψ := component Ω (Set.rangeFactorization m)
  let f (u : Set.range m) := ramp t W L u.val
  have hp (s : ℕ → Prop) [DecidablePred s] :
      (∑ x with s (m x), mass Ω x) = ∑ u : Set.range m with s u.val, ‖ψ u‖ ^ 2 := by
    have hh (x : X) : (Set.rangeFactorization m x).val = m x := rfl
    simpa only [ψ, sum_filter, mul_ite, mul_one, mul_zero, hh] using
      (component_expectation Ω (Set.rangeFactorization m) (fun u ↦ if s u.val then 1 else 0)).symm
  rw [hp (fun a ↦ a ≤ t), hp (fun a ↦ t + W + L < a), hp (fun a ↦ t < a),
    mul_assoc Δ, mul_assoc Δ]
  refine (mul_le_mul_of_nonneg_left (ramp_variation (fun u ↦ ‖ψ u‖ ^ 2)
    (fun u ↦ sq_nonneg _) Subtype.val t W L) hΔ.le).trans ?_
  refine (gap_mul_variation_sq_le hH hΩ hg hl (component_sum Ω (Set.rangeFactorization m))
    (component_orthogonal Ω _) f).trans ?_
  calc
    _ ≤ ∑ j, ∑ u, ∑ v, |(⟪ψ u, toEuclideanLin (A j) (ψ v)⟫_ℂ).re| * (f u - f v) ^ 2 := by
      conv_rhs =>
        rw [sum_comm]
        arg 2
        ext u
        rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
      by_cases h : u = v
      · simp [h]
      rw [hm u v h, ← sum_mul, ← neg_mul]
      exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (abs_sum_le_sum_abs _ _))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_mul, sum_mul, sum_mul]
      exact sum_le_sum fun j _ ↦ ramp_contact ψ Subtype.val Subtype.val_injective (A j)
        t W L (hw j)

end WordRecord
