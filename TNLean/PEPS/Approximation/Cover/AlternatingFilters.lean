/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.StripLayer

/-!
# A single stopping time for both directions of a swap

Alternate the two layers on two vectors. Some pair of consecutive
layers has small total loss of squared norm. At its end, both vectors
have low energy in the second layer and lie close to low-energy vectors
for the first. The same stopping time on the two vectors is essential
for recovering a unitary from one filtered operator and its adjoint.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

variable {L K : List (Matrix n n ℂ)} {u : EuclideanSpace ℂ n} {r : ℕ}

/-- One pair of layers, L before K. -/
noncomputable def sweep (L K : List (Matrix n n ℂ)) (s : ℝ≥0)
    (v : EuclideanSpace ℂ n) :=
  toEuclideanLin (layerFilter K s) (toEuclideanLin (layerFilter L s) v)

/-- Energy and distance estimates at the selected stopping time. -/
structure Filtered (L K : List (Matrix n n ℂ)) (δ : ℝ) (r : ℕ)
    (v : EuclideanSpace ℂ n) : Prop where
  subunit : ‖v‖ ≤ 1
  first : ∃ w, energy L.sum w ≤ L.length * δ ∧ ‖v - w‖ ≤ Real.sqrt (2 / r)
  second : energy K.sum v ≤ K.length * δ

theorem sweep_norm (hl : IsLayer L) (hk : IsLayer K) (s : ℝ≥0)
    (v : EuclideanSpace ℂ n) : ‖sweep L K s v‖ ≤ ‖v‖ :=
  (norm_toEuclideanLin_apply_le_of_norm_le_one (hk.filter_norm s) _).trans
    (norm_toEuclideanLin_apply_le_of_norm_le_one (hl.filter_norm s) _)

theorem iterate_norm (hl : IsLayer L) (hk : IsLayer K) (s : ℝ≥0)
    (i : ℕ) (v : EuclideanSpace ℂ n) : ‖(sweep L K s)^[i] v‖ ≤ ‖v‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (sweep_norm hl hk s _).trans ih

private theorem filtered_of_loss (hl : IsLayer L) (hk : IsLayer K) (hδ : 0 < δ)
    (hs : 1 ≤ (s : ℝ) * δ ^ 2) (hv : ‖v‖ ≤ 1)
    (h : ‖v‖ ^ 2 - ‖sweep L K s v‖ ^ 2 ≤ 2 / (r : ℝ)) :
    Filtered L K δ r (sweep L K s v) := by
  have h₁ := norm_toEuclideanLin_apply_le_of_norm_le_one (hl.filter_norm s) v
  refine ⟨(sweep_norm hl hk s v).trans hv, ?_, hk.output_energy hδ hs (h₁.trans hv)⟩
  refine ⟨_, hl.output_energy hδ hs hv, Real.le_sqrt_of_sq_le ?_⟩
  exact (defect_sq_le_loss (hk.filter_nonneg s) (hk.filter_norm s) _).trans
    ((sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) le_rfl).trans h)

private theorem exists_small_loss {f : ℕ → ℝ} (hr : 0 < r)
    (h₀ : f 0 ≤ 2) (h₁ : 0 ≤ f r) : ∃ i < r, f i - f (i + 1) ≤ 2 / (r : ℝ) := by
  have h : ∑ i ∈ Finset.range r, (f i - f (i + 1)) ≤
      ∑ _i ∈ Finset.range r, (2 / (r : ℝ)) := by
    rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
    linarith
  simpa only [Finset.mem_range] using
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hr.ne') h

/-- Both directions use the very same composition of filters. -/
theorem exists_filtered_pair (hl : IsLayer L) (hk : IsLayer K) (hδ : 0 < δ)
    (hs : 1 ≤ (s : ℝ) * δ ^ 2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hr : 0 < r) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      Filtered L K δ r ((sweep L K s)^[j] u) ∧
      Filtered L K δ r ((sweep L K s)^[j] v) := by
  let f := fun i : ℕ ↦ ‖(sweep L K s)^[i] u‖ ^ 2 + ‖(sweep L K s)^[i] v‖ ^ 2
  have h0 : f 0 ≤ 2 := by
    simp only [f, Function.iterate_zero_apply]
    nlinarith [norm_nonneg v, norm_nonneg u]
  obtain ⟨i, hi, he⟩ := exists_small_loss (f := f) hr h0 (by unfold f; positivity)
  refine ⟨i + 1, Nat.succ_pos _, hi, ?_⟩
  simp only [f, Function.iterate_succ_apply'] at he ⊢
  have hb (w : EuclideanSpace ℂ n) : ‖sweep L K s w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (sweep_norm hl hk s w) _
  exact ⟨filtered_of_loss hl hk hδ hs ((iterate_norm hl hk s i u).trans hu)
    (by linarith [hb ((sweep L K s)^[i] v)]),
    filtered_of_loss hl hk hδ hs ((iterate_norm hl hk s i v).trans hv)
      (by linarith [hb ((sweep L K s)^[i] u)])⟩

end TNLean.PEPS.TorusCover
